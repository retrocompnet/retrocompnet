// Package auth implements gRPC node authenticators and pure-Go TLS/mTLS
// helpers for the Retrocomp Network (RCN) Central Coordination Server.
package auth

import (
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/pem"
	"errors"
	"fmt"
	"math/big"
	"net"
	"net/netip"
	"net/url"
	"os"
	"strconv"
	"strings"
	"sync"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/peer"
	"google.golang.org/grpc/status"

	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	"retrocomp.network/pkg/keytable"
)

// SPIFFETrustDomain is the SPIFFE trust domain used in node client certificates.
const SPIFFETrustDomain = "retrocomp.network"

const (
	spiffeNodePrefix  = "/node/"
	spiffeCoordPrefix = "/coord/"
	cnNodePrefix      = "node-"
)

// ErrNoClientCertificate indicates that the peer presented no TLS client
// certificate, allowing ChainedAuthenticator to fall through to a fallback
// authenticator. Any other error from MTLSAuthenticator represents an explicit
// certificate rejection and MUST NOT fall through.
var ErrNoClientCertificate = errors.New("auth: no client certificate presented")

type unauthenticatedSentinelError struct {
	msg      string
	sentinel error
}

func (e *unauthenticatedSentinelError) Error() string {
	return e.msg
}

func (e *unauthenticatedSentinelError) Unwrap() error {
	return e.sentinel
}

func (e *unauthenticatedSentinelError) GRPCStatus() *status.Status {
	return status.New(codes.Unauthenticated, e.msg)
}

var (
	_ server.NodeAuthenticator = (*WireGuardIPAuthenticator)(nil)
	_ server.NodeAuthenticator = (*MTLSAuthenticator)(nil)
	_ server.NodeAuthenticator = (*ChainedAuthenticator)(nil)
)

// WireGuardIPAuthenticator authenticates calling Endpoints by verifying that
// their gRPC peer address is an IPv4 address in the WireGuard management subnet
// (10.253.0.0/16) assigned to a currently active PeerRecord in the store.
// This enforces the precondition of formal/DistributedNetwork.v theorem
// mgmt_ip_authenticates_node.
type WireGuardIPAuthenticator struct {
	store store.Store
}

// NewWireGuardIPAuthenticator returns a WireGuardIPAuthenticator backed by st.
func NewWireGuardIPAuthenticator(st store.Store) (*WireGuardIPAuthenticator, error) {
	if st == nil {
		return nil, errors.New("auth: store is required")
	}
	return &WireGuardIPAuthenticator{store: st}, nil
}

// AuthenticateNode extracts the peer IPv4 address from ctx, confirms it lies in
// 10.253.0.0/16, and resolves the unique active enrolled node owning that
// management IP.
func (a *WireGuardIPAuthenticator) AuthenticateNode(ctx context.Context) (uint64, error) {
	p, ok := peer.FromContext(ctx)
	if !ok || p == nil || p.Addr == nil {
		return 0, status.Error(codes.Unauthenticated, "missing peer address")
	}

	addr, ok := peerIPAddr(p.Addr)
	if !ok {
		return 0, status.Errorf(codes.Unauthenticated, "peer address %q is not a valid IP", p.Addr.String())
	}
	addr = addr.Unmap()
	if !addr.Is4() {
		return 0, status.Errorf(codes.Unauthenticated, "peer address %s is not IPv4", addr)
	}

	octets := addr.As4()
	mgmtIP := keytable.IPv4(octets[0], octets[1], octets[2], octets[3])
	if !keytable.IsMgmtIP(mgmtIP) {
		return 0, status.Errorf(codes.Unauthenticated, "peer IP %s is outside management subnet", addr)
	}

	peers, err := a.store.ListPeers()
	if err != nil {
		return 0, status.Errorf(codes.Internal, "list active peers: %v", err)
	}

	var matchedNodeID uint64
	for _, rec := range peers {
		if rec == nil || rec.MgmtIp == nil {
			continue
		}
		if rec.MgmtIp.Address != mgmtIP {
			continue
		}
		if rec.NodeId == 0 || matchedNodeID != 0 {
			return 0, status.Errorf(codes.Unauthenticated, "ambiguous management IP %s", addr)
		}
		matchedNodeID = rec.NodeId
	}
	if matchedNodeID == 0 {
		return 0, status.Errorf(codes.Unauthenticated, "no active node owns management IP %s", addr)
	}
	return matchedNodeID, nil
}

// MTLSAuthenticator authenticates calling Endpoints from a verified TLS client
// certificate chain, extracting the node ID from a SPIFFE URI SAN
// (spiffe://retrocomp.network/node/<node_id>) or CommonName (node-<node_id>)
// and confirming the node is currently active and non-revoked in the store.
type MTLSAuthenticator struct {
	store store.Store
}

// NewMTLSAuthenticator returns an MTLSAuthenticator backed by st.
func NewMTLSAuthenticator(st store.Store) (*MTLSAuthenticator, error) {
	if st == nil {
		return nil, errors.New("auth: store is required")
	}
	return &MTLSAuthenticator{store: st}, nil
}

// AuthenticateNode extracts and verifies the calling node's identity from the
// peer's verified mTLS client certificate chain.
func (a *MTLSAuthenticator) AuthenticateNode(ctx context.Context) (uint64, error) {
	p, ok := peer.FromContext(ctx)
	if !ok || p == nil || p.AuthInfo == nil {
		return 0, &unauthenticatedSentinelError{
			msg:      "missing peer TLS credentials",
			sentinel: ErrNoClientCertificate,
		}
	}
	tlsInfo, ok := p.AuthInfo.(credentials.TLSInfo)
	if !ok {
		return 0, &unauthenticatedSentinelError{
			msg:      "peer credentials are not TLS",
			sentinel: ErrNoClientCertificate,
		}
	}
	if len(tlsInfo.State.PeerCertificates) == 0 && len(tlsInfo.State.VerifiedChains) == 0 {
		return 0, &unauthenticatedSentinelError{
			msg:      "missing client certificate",
			sentinel: ErrNoClientCertificate,
		}
	}
	if len(tlsInfo.State.VerifiedChains) == 0 || len(tlsInfo.State.VerifiedChains[0]) == 0 {
		return 0, status.Error(codes.Unauthenticated, "client certificate chain is not verified")
	}

	leaf := tlsInfo.State.VerifiedChains[0][0]
	nodeID, err := nodeIDFromCert(leaf)
	if err != nil {
		return 0, status.Errorf(codes.Unauthenticated, "extract node identity from certificate: %v", err)
	}

	peers, err := a.store.ListPeers()
	if err != nil {
		return 0, status.Errorf(codes.Internal, "list active peers: %v", err)
	}
	for _, rec := range peers {
		if rec != nil && rec.NodeId == nodeID {
			return nodeID, nil
		}
	}
	return 0, status.Errorf(codes.Unauthenticated, "node %d is not active", nodeID)
}

// ChainedAuthenticator tries multiple NodeAuthenticators in order and returns
// the first authenticated node ID, failing closed with codes.Unauthenticated if
// none succeed.
type ChainedAuthenticator struct {
	authenticators []server.NodeAuthenticator
}

// NewChainedAuthenticator constructs a ChainedAuthenticator from one or more
// non-nil authenticators.
func NewChainedAuthenticator(authenticators ...server.NodeAuthenticator) (*ChainedAuthenticator, error) {
	if len(authenticators) == 0 {
		return nil, errors.New("auth: at least one authenticator is required")
	}
	copied := make([]server.NodeAuthenticator, len(authenticators))
	for i, authn := range authenticators {
		if authn == nil {
			return nil, fmt.Errorf("auth: authenticator at index %d is nil", i)
		}
		copied[i] = authn
	}
	return &ChainedAuthenticator{authenticators: copied}, nil
}

// AuthenticateNode attempts each configured authenticator in order, falling
// through to the next authenticator ONLY when the previous authenticator
// returned ErrNoClientCertificate. Explicit authentication rejections fail
// closed immediately without falling through.
func (a *ChainedAuthenticator) AuthenticateNode(ctx context.Context) (uint64, error) {
	var lastErr error
	for i, authn := range a.authenticators {
		nodeID, err := authn.AuthenticateNode(ctx)
		if err == nil && nodeID != 0 {
			return nodeID, nil
		}
		if err == nil {
			err = errors.New("authenticator returned zero node ID")
		}
		lastErr = err
		if i < len(a.authenticators)-1 && !errors.Is(err, ErrNoClientCertificate) {
			if _, ok := status.FromError(err); ok {
				return 0, err
			}
			return 0, status.Errorf(codes.Unauthenticated, "node authentication failed: %v", err)
		}
	}
	return 0, status.Errorf(codes.Unauthenticated, "node authentication failed: %v", lastErr)
}

// NodeSPIFFEURI returns the canonical SPIFFE URI for nodeID.
func NodeSPIFFEURI(nodeID uint64) *url.URL {
	return &url.URL{
		Scheme: "spiffe",
		Host:   SPIFFETrustDomain,
		Path:   spiffeNodePrefix + strconv.FormatUint(nodeID, 10),
	}
}

var keyPairReloadInterval = time.Second

// reloadingKeyPair caches a validated TLS certificate/key pair loaded from disk
// and reloads it on subsequent handshakes whenever either backing file changes
// (including atomic same-second inode/symlink swaps). Transient stat, read,
// mismatch, or expired-certificate errors during rotation fall back to the last
// known-good certificate.
type reloadingKeyPair struct {
	certFile      string
	keyFile       string
	checkInterval time.Duration

	mu        sync.RWMutex
	cert      *tls.Certificate
	certInfo  os.FileInfo
	keyInfo   os.FileInfo
	lastCheck time.Time
}

func newReloadingKeyPair(certFile, keyFile string) (*reloadingKeyPair, error) {
	certInfo, err := os.Stat(certFile)
	if err != nil {
		return nil, err
	}
	keyInfo, err := os.Stat(keyFile)
	if err != nil {
		return nil, err
	}
	cert, err := loadValidatedKeyPair(certFile, keyFile)
	if err != nil {
		return nil, err
	}
	return &reloadingKeyPair{
		certFile:      certFile,
		keyFile:       keyFile,
		checkInterval: keyPairReloadInterval,
		cert:          cert,
		certInfo:      certInfo,
		keyInfo:       keyInfo,
		lastCheck:     time.Now(),
	}, nil
}

func loadValidatedKeyPair(certFile, keyFile string) (*tls.Certificate, error) {
	cert, err := tls.LoadX509KeyPair(certFile, keyFile)
	if err != nil {
		return nil, err
	}
	if len(cert.Certificate) == 0 {
		return nil, errors.New("certificate chain is empty")
	}
	if cert.Leaf == nil {
		leaf, err := x509.ParseCertificate(cert.Certificate[0])
		if err != nil {
			return nil, fmt.Errorf("parse leaf certificate: %w", err)
		}
		cert.Leaf = leaf
	}
	if time.Now().After(cert.Leaf.NotAfter) {
		return nil, fmt.Errorf("leaf certificate %q expired at %s", certFile, cert.Leaf.NotAfter.UTC().Format(time.RFC3339))
	}
	return &cert, nil
}

func fileInfoUnchanged(a, b os.FileInfo) bool {
	return a != nil && b != nil &&
		os.SameFile(a, b) &&
		a.ModTime().Equal(b.ModTime()) &&
		a.Size() == b.Size()
}

func (kp *reloadingKeyPair) getCertificate() (*tls.Certificate, error) {
	kp.mu.RLock()
	if time.Since(kp.lastCheck) < kp.checkInterval {
		cert := kp.cert
		kp.mu.RUnlock()
		return cert, nil
	}
	kp.mu.RUnlock()

	kp.mu.Lock()
	defer kp.mu.Unlock()

	if time.Since(kp.lastCheck) < kp.checkInterval {
		return kp.cert, nil
	}
	kp.lastCheck = time.Now()

	certInfo, certErr := os.Stat(kp.certFile)
	keyInfo, keyErr := os.Stat(kp.keyFile)
	if certErr != nil || keyErr != nil {
		// Keep serving the last known-good certificate across transient
		// rotation states (for example, a file momentarily absent).
		return kp.cert, nil
	}
	if fileInfoUnchanged(certInfo, kp.certInfo) && fileInfoUnchanged(keyInfo, kp.keyInfo) {
		return kp.cert, nil
	}

	cert, err := loadValidatedKeyPair(kp.certFile, kp.keyFile)
	if err != nil {
		// Keep serving the previous valid key pair and leave certInfo/keyInfo
		// unchanged so the next check interval retries loading immediately.
		return kp.cert, nil
	}
	kp.cert = cert
	kp.certInfo = certInfo
	kp.keyInfo = keyInfo
	return kp.cert, nil
}

// GetCertificate satisfies crypto/tls.Config.GetCertificate.
func (kp *reloadingKeyPair) GetCertificate(_ *tls.ClientHelloInfo) (*tls.Certificate, error) {
	return kp.getCertificate()
}

// GetClientCertificate satisfies crypto/tls.Config.GetClientCertificate.
func (kp *reloadingKeyPair) GetClientCertificate(_ *tls.CertificateRequestInfo) (*tls.Certificate, error) {
	return kp.getCertificate()
}

// NewServerTLSConfig loads a server TLS configuration from PEM-encoded
// certificate and private key files. When clientCAFile is non-empty, client
// certificates signed by that CA bundle are required and verified (mTLS).
// The certificate and private key files are transparently reloaded on new
// handshakes when they change on disk.
func NewServerTLSConfig(certFile, keyFile, clientCAFile string) (*tls.Config, error) {
	if certFile == "" || keyFile == "" {
		return nil, errors.New("auth: server certFile and keyFile are required")
	}
	kp, err := newReloadingKeyPair(certFile, keyFile)
	if err != nil {
		return nil, fmt.Errorf("load server TLS key pair: %w", err)
	}

	cfg := &tls.Config{
		MinVersion:     tls.VersionTLS13,
		GetCertificate: kp.GetCertificate,
	}

	if clientCAFile != "" {
		pool, err := loadCertPool(clientCAFile)
		if err != nil {
			return nil, fmt.Errorf("load client CA bundle %q: %w", clientCAFile, err)
		}
		cfg.ClientCAs = pool
		cfg.ClientAuth = tls.RequireAndVerifyClientCert
	}
	return cfg, nil
}

// NewClientTLSConfig builds a TLS 1.3 client configuration trusting
// serverCAFile (when non-empty) and optionally presenting a client certificate
// loaded from certFile and keyFile. When configured, the client certificate
// and private key files are transparently reloaded on new handshakes when they
// change on disk.
func NewClientTLSConfig(certFile, keyFile, serverCAFile, serverName string) (*tls.Config, error) {
	if (certFile == "") != (keyFile == "") {
		return nil, errors.New("auth: client certFile and keyFile must both be set or both be empty")
	}

	cfg := &tls.Config{
		MinVersion: tls.VersionTLS13,
		ServerName: serverName,
	}

	if serverCAFile != "" {
		pool, err := loadCertPool(serverCAFile)
		if err != nil {
			return nil, fmt.Errorf("load server CA bundle %q: %w", serverCAFile, err)
		}
		cfg.RootCAs = pool
	}

	if certFile != "" {
		kp, err := newReloadingKeyPair(certFile, keyFile)
		if err != nil {
			return nil, fmt.Errorf("load client TLS key pair: %w", err)
		}
		cfg.GetClientCertificate = kp.GetClientCertificate
	}
	return cfg, nil
}

// CA holds an in-memory ECDSA P-384 Certificate Authority used to issue server
// and node mTLS certificates with pure Go stdlib crypto.
type CA struct {
	Cert    *x509.Certificate
	CertPEM []byte
	Key     *ecdsa.PrivateKey
}

// GenerateCA creates a self-signed ECDSA P-384 Certificate Authority valid for
// validFor starting slightly before the current UTC time.
func GenerateCA(commonName string, validFor time.Duration) (*CA, error) {
	if commonName == "" {
		return nil, errors.New("auth: CA common name is required")
	}
	if validFor <= 0 {
		return nil, fmt.Errorf("auth: validFor must be positive, got %v", validFor)
	}

	key, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	if err != nil {
		return nil, fmt.Errorf("generate CA P-384 key: %w", err)
	}
	serial, err := randomSerialNumber()
	if err != nil {
		return nil, err
	}

	now := time.Now().UTC()
	tmpl := &x509.Certificate{
		SerialNumber: serial,
		Subject: pkix.Name{
			CommonName: commonName,
		},
		NotBefore:             now.Add(-time.Minute),
		NotAfter:              now.Add(validFor),
		KeyUsage:              x509.KeyUsageCertSign | x509.KeyUsageCRLSign,
		BasicConstraintsValid: true,
		IsCA:                  true,
		MaxPathLenZero:        true,
	}

	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &key.PublicKey, key)
	if err != nil {
		return nil, fmt.Errorf("create CA certificate: %w", err)
	}
	parsed, err := x509.ParseCertificate(der)
	if err != nil {
		return nil, fmt.Errorf("parse CA certificate: %w", err)
	}
	certPEM := pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der})
	return &CA{
		Cert:    parsed,
		CertPEM: certPEM,
		Key:     key,
	}, nil
}

// IssueServerCert issues an ECDSA P-384 TLS server certificate signed by c for
// the given DNS names and IP addresses.
func (c *CA) IssueServerCert(dnsNames []string, ips []net.IP, validFor time.Duration) (certPEM, keyPEM []byte, err error) {
	if len(dnsNames) == 0 && len(ips) == 0 {
		return nil, nil, errors.New("auth: at least one DNS name or IP is required for server cert")
	}
	if validFor <= 0 {
		return nil, nil, fmt.Errorf("auth: validFor must be positive, got %v", validFor)
	}

	cn := "coord.retrocomp.network"
	if len(dnsNames) > 0 {
		cn = dnsNames[0]
	}
	now := time.Now().UTC()
	serial, err := randomSerialNumber()
	if err != nil {
		return nil, nil, err
	}
	tmpl := &x509.Certificate{
		SerialNumber:          serial,
		Subject:               pkix.Name{CommonName: cn},
		NotBefore:             now.Add(-time.Minute),
		NotAfter:              now.Add(validFor),
		KeyUsage:              x509.KeyUsageDigitalSignature,
		ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
		BasicConstraintsValid: true,
		DNSNames:              append([]string(nil), dnsNames...),
		IPAddresses:           append([]net.IP(nil), ips...),
	}
	return c.signLeaf(tmpl)
}

// IssueNodeCert issues an ECDSA P-384 mTLS client certificate signed by c with
// SPIFFE URI SAN spiffe://retrocomp.network/node/<nodeID> and CommonName
// node-<nodeID>.
func (c *CA) IssueNodeCert(nodeID uint64, validFor time.Duration) (certPEM, keyPEM []byte, err error) {
	if nodeID == 0 {
		return nil, nil, errors.New("auth: nodeID must be non-zero")
	}
	if validFor <= 0 {
		return nil, nil, fmt.Errorf("auth: validFor must be positive, got %v", validFor)
	}

	now := time.Now().UTC()
	serial, err := randomSerialNumber()
	if err != nil {
		return nil, nil, err
	}
	tmpl := &x509.Certificate{
		SerialNumber:          serial,
		Subject:               pkix.Name{CommonName: fmt.Sprintf("%s%d", cnNodePrefix, nodeID)},
		NotBefore:             now.Add(-time.Minute),
		NotAfter:              now.Add(validFor),
		KeyUsage:              x509.KeyUsageDigitalSignature,
		ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageClientAuth},
		BasicConstraintsValid: true,
		URIs:                  []*url.URL{NodeSPIFFEURI(nodeID)},
	}
	return c.signLeaf(tmpl)
}

func (c *CA) signLeaf(tmpl *x509.Certificate) (certPEM, keyPEM []byte, err error) {
	key, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	if err != nil {
		return nil, nil, fmt.Errorf("generate P-384 leaf key: %w", err)
	}
	defer func() {
		if key != nil && key.D != nil {
			clear(key.D.Bits())
		}
	}()
	der, err := x509.CreateCertificate(rand.Reader, tmpl, c.Cert, &key.PublicKey, c.Key)
	if err != nil {
		return nil, nil, fmt.Errorf("sign leaf certificate: %w", err)
	}
	keyDER, err := x509.MarshalECPrivateKey(key)
	if err != nil {
		return nil, nil, fmt.Errorf("marshal leaf private key: %w", err)
	}
	defer clear(keyDER)
	certPEM = pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der})
	keyPEM = pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: keyDER})
	return certPEM, keyPEM, nil
}

func loadCertPool(caFile string) (*x509.CertPool, error) {
	pemBytes, err := os.ReadFile(caFile)
	if err != nil {
		return nil, err
	}
	pool := x509.NewCertPool()
	if !pool.AppendCertsFromPEM(pemBytes) {
		return nil, errors.New("no valid PEM certificates found")
	}
	return pool, nil
}

func randomSerialNumber() (*big.Int, error) {
	limit := new(big.Int).Lsh(big.NewInt(1), 128)
	n, err := rand.Int(rand.Reader, limit)
	if err != nil {
		return nil, fmt.Errorf("generate certificate serial: %w", err)
	}
	if n.Sign() == 0 {
		n.SetInt64(1)
	}
	return n, nil
}

func peerIPAddr(addr net.Addr) (netip.Addr, bool) {
	switch a := addr.(type) {
	case *net.TCPAddr:
		return netip.AddrFromSlice(a.IP)
	case *net.UDPAddr:
		return netip.AddrFromSlice(a.IP)
	case *net.IPAddr:
		return netip.AddrFromSlice(a.IP)
	}

	raw := addr.String()
	if ap, err := netip.ParseAddrPort(raw); err == nil {
		return ap.Addr(), true
	}
	if ip, err := netip.ParseAddr(raw); err == nil {
		return ip, true
	}
	host, _, err := net.SplitHostPort(raw)
	if err != nil {
		return netip.Addr{}, false
	}
	ip, err := netip.ParseAddr(host)
	if err != nil {
		return netip.Addr{}, false
	}
	return ip, true
}

func nodeIDFromCert(cert *x509.Certificate) (uint64, error) {
	if cert == nil {
		return 0, errors.New("certificate is nil")
	}

	var spiffeID uint64
	var spiffeMatches int
	var hasAnySPIFFE bool
	for _, u := range cert.URIs {
		if u == nil || !strings.EqualFold(u.Scheme, "spiffe") {
			continue
		}
		hasAnySPIFFE = true
		if u.Scheme != "spiffe" {
			return 0, fmt.Errorf("non-canonical SPIFFE URI scheme in %q", u.String())
		}
		if u.User != nil || u.RawQuery != "" || u.ForceQuery || u.Fragment != "" || u.Opaque != "" || u.RawPath != "" {
			return 0, fmt.Errorf("non-canonical SPIFFE URI %q", u.String())
		}
		if u.Host != SPIFFETrustDomain {
			return 0, fmt.Errorf("SPIFFE URI %q has foreign trust domain %q", u.String(), u.Host)
		}
		if strings.HasPrefix(u.Path, spiffeCoordPrefix) {
			return 0, fmt.Errorf("coordinator SPIFFE URI %q is not authorized as a node identity", u.String())
		}
		if !strings.HasPrefix(u.Path, spiffeNodePrefix) {
			return 0, fmt.Errorf("unsupported SPIFFE URI path %q", u.String())
		}
		id, err := parseStrictNodeID(strings.TrimPrefix(u.Path, spiffeNodePrefix))
		if err != nil {
			return 0, fmt.Errorf("invalid SPIFFE URI %q: %w", u.String(), err)
		}
		spiffeMatches++
		if spiffeMatches > 1 {
			return 0, errors.New("certificate contains multiple SPIFFE node URIs")
		}
		spiffeID = id
	}

	var cnID uint64
	var hasCNNode bool
	if strings.HasPrefix(cert.Subject.CommonName, cnNodePrefix) {
		id, err := parseStrictNodeID(strings.TrimPrefix(cert.Subject.CommonName, cnNodePrefix))
		if err != nil {
			return 0, fmt.Errorf("invalid CommonName %q: %w", cert.Subject.CommonName, err)
		}
		cnID = id
		hasCNNode = true
	}

	if hasAnySPIFFE {
		if spiffeMatches != 1 {
			return 0, errors.New("certificate has SPIFFE URI SAN without a valid node identity")
		}
		if hasCNNode && spiffeID != cnID {
			return 0, fmt.Errorf("SPIFFE node ID %d disagrees with CommonName node ID %d", spiffeID, cnID)
		}
		return spiffeID, nil
	}

	if hasCNNode {
		return cnID, nil
	}
	return 0, errors.New("certificate has neither a valid SPIFFE node URI nor a node-<id> CommonName")
}

func parseStrictNodeID(s string) (uint64, error) {
	if s == "" {
		return 0, errors.New("empty node ID")
	}
	id, err := strconv.ParseUint(s, 10, 64)
	if err != nil || id == 0 {
		return 0, errors.New("node ID must be a positive decimal uint64")
	}
	// Reject non-canonical encodings like leading zeros ("007").
	if strconv.FormatUint(id, 10) != s {
		return 0, errors.New("node ID must be canonical decimal")
	}
	return id, nil
}

package raft

import (
	"bytes"
	"context"
	"crypto/tls"
	"crypto/x509"
	"errors"
	"fmt"
	"io"
	"math"
	"net"
	"net/http"
	"net/url"
	"strconv"
	"strings"
	"time"

	"go.etcd.io/raft/v3/raftpb"
	"google.golang.org/protobuf/proto"
)

const (
	// StepPath is the HTTP endpoint path for protobuf-encoded etcd Raft peer
	// messages.
	StepPath = "/raft/v1/step"

	maxStepBodyBytes   = 4 << 20 // 4 MiB
	defaultHTTPTimeout = 2 * time.Second

	spiffeTrustDomain    = "retrocomp.network"
	spiffeCoordPrefix    = "/coord/"
	spiffeCoordPodPrefix = "coord-"
	spiffeNodePrefix     = "/node/"
)

// HTTPTransportConfig configures an HTTPTransport for peer-to-peer Raft
// messaging.
type HTTPTransportConfig struct {
	// PeerAddrs maps each cluster member NodeID to its base HTTP/HTTPS URL
	// (for example, "https://127.0.0.1:9444").
	PeerAddrs map[NodeID]string
	// ClientTLS configures TLS 1.3 / mTLS for outbound requests. When nil, the
	// standard HTTP client TLS defaults apply.
	ClientTLS *tls.Config
	// Timeout bounds outbound HTTP requests when the caller's context does not
	// set an earlier deadline. Defaults to 2s when zero.
	Timeout time.Duration
	// PeerCertVerifier optionally verifies an inbound TLS client leaf
	// certificate against msg.GetFrom(). When nil, VerifyCoordPeerCert is used
	// to require URI SAN spiffe://retrocomp.network/coord/<from> or
	// spiffe://retrocomp.network/coord/coord-<from-1>.
	PeerCertVerifier func(cert *x509.Certificate, from NodeID) error
	// RequirePeerCert enforces that inbound requests on Handler carry a
	// verified TLS peer certificate (403 Forbidden otherwise). Also enforced
	// automatically whenever PeerCertVerifier is non-nil or ClientTLS carries
	// a client certificate.
	RequirePeerCert bool
	// VerifyServerCert optionally verifies the remote peer's verified TLS
	// server leaf certificate against the target NodeID on outbound HTTPS
	// connections.
	VerifyServerCert func(cert *x509.Certificate, target NodeID) error
}

// HTTPTransport implements Transport over standard-library net/http with
// protobuf-encoded raftpb.Message payloads and optional TLS 1.3 / mTLS. It is
// safe for concurrent use.
type HTTPTransport struct {
	peerAddrs        map[NodeID]string
	transport        *http.Transport
	client           *http.Client
	peerTransports   map[NodeID]*http.Transport
	peerClients      map[NodeID]*http.Client
	peerCertVerifier func(*x509.Certificate, NodeID) error
	requirePeerCert  bool
}

var _ Transport = (*HTTPTransport)(nil)

// NewHTTPTransport validates cfg and returns a ready-to-use HTTPTransport.
// Callers should call Close when the transport is no longer needed to release
// idle peer connections.
func NewHTTPTransport(cfg HTTPTransportConfig) (*HTTPTransport, error) {
	if cfg.Timeout < 0 {
		return nil, fmt.Errorf("raft: HTTP transport timeout must be non-negative, got %v", cfg.Timeout)
	}
	timeout := cfg.Timeout
	if timeout == 0 {
		timeout = defaultHTTPTimeout
	}

	addrs := make(map[NodeID]string, len(cfg.PeerAddrs))
	for id, rawURL := range cfg.PeerAddrs {
		if id == 0 {
			return nil, errors.New("raft: HTTP transport peer ID must be non-zero")
		}
		trimmed := strings.TrimRight(strings.TrimSpace(rawURL), "/")
		parsed, err := url.Parse(trimmed)
		if err != nil || (parsed.Scheme != "http" && parsed.Scheme != "https") || parsed.Host == "" {
			return nil, fmt.Errorf("raft: invalid peer URL %q for node %d", rawURL, id)
		}
		if cfg.VerifyServerCert != nil && parsed.Scheme != "https" {
			return nil, fmt.Errorf("raft: peer %d URL %q must use https:// when VerifyServerCert is set", id, rawURL)
		}
		addrs[id] = trimmed
	}

	var tlsCfg *tls.Config
	if cfg.ClientTLS != nil {
		tlsCfg = cfg.ClientTLS.Clone()
	}

	noRedirect := func(*http.Request, []*http.Request) error {
		return http.ErrUseLastResponse
	}
	makeTransport := func(cfgTLS *tls.Config) *http.Transport {
		return &http.Transport{
			DialContext: (&net.Dialer{
				Timeout:   timeout,
				KeepAlive: 30 * time.Second,
			}).DialContext,
			TLSClientConfig:       cfgTLS,
			ForceAttemptHTTP2:     true,
			MaxIdleConns:          64,
			MaxIdleConnsPerHost:   16,
			IdleConnTimeout:       30 * time.Second,
			TLSHandshakeTimeout:   timeout,
			ExpectContinueTimeout: time.Second,
		}
	}

	tr := makeTransport(tlsCfg)

	var peerTransports map[NodeID]*http.Transport
	var peerClients map[NodeID]*http.Client
	if cfg.VerifyServerCert != nil {
		baseTLS := tlsCfg
		if baseTLS == nil {
			baseTLS = &tls.Config{MinVersion: tls.VersionTLS13}
		}
		peerTransports = make(map[NodeID]*http.Transport, len(addrs))
		peerClients = make(map[NodeID]*http.Client, len(addrs))
		verifyServerCert := cfg.VerifyServerCert
		for id := range addrs {
			peerTLS := baseTLS.Clone()
			prevVerifyConn := peerTLS.VerifyConnection
			targetID := id
			peerTLS.VerifyConnection = func(cs tls.ConnectionState) error {
				if prevVerifyConn != nil {
					if err := prevVerifyConn(cs); err != nil {
						return err
					}
				}
				if len(cs.VerifiedChains) == 0 || len(cs.VerifiedChains[0]) == 0 {
					return errors.New("raft: peer server presented no verified certificate chain")
				}
				return verifyServerCert(cs.VerifiedChains[0][0], targetID)
			}
			ptr := makeTransport(peerTLS)
			peerTransports[id] = ptr
			peerClients[id] = &http.Client{
				Transport:     ptr,
				Timeout:       timeout,
				CheckRedirect: noRedirect,
			}
		}
	}

	requirePeerCert := cfg.RequirePeerCert || cfg.PeerCertVerifier != nil || (tlsCfg != nil && (len(tlsCfg.Certificates) > 0 || tlsCfg.GetClientCertificate != nil))

	return &HTTPTransport{
		peerAddrs: addrs,
		transport: tr,
		client: &http.Client{
			Transport:     tr,
			Timeout:       timeout,
			CheckRedirect: noRedirect,
		},
		peerTransports:   peerTransports,
		peerClients:      peerClients,
		peerCertVerifier: cfg.PeerCertVerifier,
		requirePeerCert:  requirePeerCert,
	}, nil
}

// Close releases any idle connections held by the transport.
func (t *HTTPTransport) Close() {
	if t == nil {
		return
	}
	if t.transport != nil {
		t.transport.CloseIdleConnections()
	}
	for _, ptr := range t.peerTransports {
		if ptr != nil {
			ptr.CloseIdleConnections()
		}
	}
}

// Handler returns an http.Handler serving inbound protobuf-encoded etcd Raft
// messages for node on StepPath.
func (t *HTTPTransport) Handler(node *Node) http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc(StepPath, func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if node == nil {
			http.Error(w, "raft node unavailable", http.StatusServiceUnavailable)
			return
		}
		hasVerifiedPeerCert := r.TLS != nil && len(r.TLS.VerifiedChains) > 0 && len(r.TLS.VerifiedChains[0]) > 0
		needPeerCertCheck := t.requirePeerCert || (r.TLS != nil && (len(r.TLS.PeerCertificates) > 0 || len(r.TLS.VerifiedChains) > 0))
		var verifiedCoordID NodeID
		if needPeerCertCheck {
			if !hasVerifiedPeerCert {
				http.Error(w, "verified client certificate required", http.StatusForbidden)
				return
			}
			// Verify coordinator SPIFFE identity before reading the request body
			// so endpoint, decommissioned, or unauthorized certs cannot force
			// up to 4 MiB buffering.
			if t.peerCertVerifier == nil {
				id, err := coordIDFromCert(r.TLS.VerifiedChains[0][0])
				if err != nil {
					http.Error(w, fmt.Sprintf("peer certificate unauthorized: %v", err), http.StatusForbidden)
					return
				}
				if id == node.cfg.ID {
					http.Error(w, fmt.Sprintf("peer certificate unauthorized: self coordinator ID %d is not a remote peer", id), http.StatusForbidden)
					return
				}
				if _, ok := t.peerAddrs[id]; !ok {
					http.Error(w, fmt.Sprintf("peer certificate unauthorized: coordinator ID %d is not a configured cluster peer", id), http.StatusForbidden)
					return
				}
				verifiedCoordID = id
			}
		}

		raw, err := io.ReadAll(io.LimitReader(r.Body, maxStepBodyBytes+1))
		if err != nil {
			http.Error(w, fmt.Sprintf("read request body: %v", err), http.StatusBadRequest)
			return
		}
		if int64(len(raw)) > maxStepBodyBytes {
			http.Error(w, fmt.Sprintf("request body exceeds %d bytes", maxStepBodyBytes), http.StatusRequestEntityTooLarge)
			return
		}

		var msg raftpb.Message
		if err := proto.Unmarshal(raw, &msg); err != nil {
			http.Error(w, fmt.Sprintf("decode protobuf message: %v", err), http.StatusBadRequest)
			return
		}

		from := NodeID(msg.GetFrom())
		if from == 0 || from == node.cfg.ID {
			http.Error(w, fmt.Sprintf("message sender %d is not a valid remote cluster peer", from), http.StatusForbidden)
			return
		}
		if _, ok := t.peerAddrs[from]; !ok {
			http.Error(w, fmt.Sprintf("message sender %d is not a configured cluster peer", from), http.StatusForbidden)
			return
		}

		if needPeerCertCheck {
			if t.peerCertVerifier != nil {
				if err := t.peerCertVerifier(r.TLS.VerifiedChains[0][0], from); err != nil {
					http.Error(w, fmt.Sprintf("peer certificate unauthorized: %v", err), http.StatusForbidden)
					return
				}
			} else if from != verifiedCoordID {
				http.Error(w, fmt.Sprintf("peer certificate unauthorized: certificate coordinator ID %d does not match message sender %d", verifiedCoordID, msg.GetFrom()), http.StatusForbidden)
				return
			}
		}

		if msg.GetType() == raftpb.MsgProp {
			http.Error(w, "forwarded proposals are disabled", http.StatusForbidden)
			return
		}
		if msg.GetTo() != uint64(node.cfg.ID) {
			http.Error(w, fmt.Sprintf("message target %d does not match node ID %d", msg.GetTo(), node.cfg.ID), http.StatusBadRequest)
			return
		}

		if err := node.Step(r.Context(), &msg); err != nil {
			if errors.Is(err, ErrNodeStopped) {
				http.Error(w, err.Error(), http.StatusServiceUnavailable)
				return
			}
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		w.WriteHeader(http.StatusNoContent)
	})
	return mux
}

// Send marshals msg as protobuf and POSTs it to StepPath on peer msg.GetTo().
func (t *HTTPTransport) Send(ctx context.Context, msg *raftpb.Message) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if msg == nil {
		return errors.New("raft: cannot send nil message")
	}
	target := NodeID(msg.GetTo())
	baseURL, ok := t.peerAddrs[target]
	if !ok {
		return fmt.Errorf("%w: unknown peer %d", ErrPeerUnreachable, target)
	}

	payload, err := proto.Marshal(msg)
	if err != nil {
		return fmt.Errorf("raft: marshal message %v: %w", msg.GetType(), err)
	}

	req, err := http.NewRequestWithContext(ctx, http.MethodPost, baseURL+StepPath, bytes.NewReader(payload))
	if err != nil {
		return fmt.Errorf("raft: build HTTP request %s: %w", StepPath, err)
	}
	req.Header.Set("Content-Type", "application/x-protobuf")

	client := t.client
	if pc, ok := t.peerClients[target]; ok {
		client = pc
	}
	resp, err := client.Do(req)
	if err != nil {
		return fmt.Errorf("raft: send %v to peer %d: %w", msg.GetType(), target, err)
	}
	defer func() {
		// Drain any small trailing bytes so HTTP keep-alive connections can be reused.
		_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 64<<10))
		_ = resp.Body.Close() // Read-only response body cleanup.
	}()

	if resp.StatusCode < http.StatusOK || resp.StatusCode >= http.StatusMultipleChoices {
		errSnippet, _ := io.ReadAll(io.LimitReader(resp.Body, 1024)) // Best-effort error detail.
		return fmt.Errorf("raft: peer %d %s returned HTTP %d: %s", target, StepPath, resp.StatusCode, strings.TrimSpace(string(errSnippet)))
	}
	return nil
}

// VerifyCoordPeerCert validates that cert carries exactly one canonical
// coordinator SPIFFE URI SAN (spiffe://retrocomp.network/coord/<from> or
// spiffe://retrocomp.network/coord/coord-<from-1>) matching from and does not
// carry an endpoint /node/, foreign-trust-domain, or non-canonical SPIFFE URI.
func VerifyCoordPeerCert(cert *x509.Certificate, from NodeID) error {
	if from == 0 {
		return errors.New("raft: message sender ID must be non-zero")
	}
	matchedID, err := coordIDFromCert(cert)
	if err != nil {
		return err
	}
	if matchedID != from {
		return fmt.Errorf("raft: certificate coordinator ID %d does not match message sender %d", matchedID, from)
	}
	return nil
}

func parseCoordSPIFFEID(rawID string) (uint64, bool) {
	if rawOrd, ok := strings.CutPrefix(rawID, spiffeCoordPodPrefix); ok {
		ord, err := strconv.ParseUint(rawOrd, 10, 64)
		if err != nil || ord == math.MaxUint64 || strconv.FormatUint(ord, 10) != rawOrd {
			return 0, false
		}
		return ord + 1, true
	}
	id, err := strconv.ParseUint(rawID, 10, 64)
	if err != nil || id == 0 || strconv.FormatUint(id, 10) != rawID {
		return 0, false
	}
	return id, true
}

func coordIDFromCert(cert *x509.Certificate) (NodeID, error) {
	if cert == nil {
		return 0, errors.New("raft: peer certificate is nil")
	}

	var matchedID uint64
	var coordMatches int
	for _, u := range cert.URIs {
		if u == nil || !strings.EqualFold(u.Scheme, "spiffe") {
			continue
		}
		if u.Scheme != "spiffe" {
			return 0, fmt.Errorf("raft: non-canonical SPIFFE URI scheme in %q", u.String())
		}
		if u.User != nil || u.RawQuery != "" || u.ForceQuery || u.Fragment != "" || u.Opaque != "" || u.RawPath != "" {
			return 0, fmt.Errorf("raft: non-canonical SPIFFE URI %q", u.String())
		}
		if u.Host != spiffeTrustDomain {
			return 0, fmt.Errorf("raft: SPIFFE URI %q has foreign trust domain %q", u.String(), u.Host)
		}
		if strings.HasPrefix(u.Path, spiffeNodePrefix) {
			return 0, fmt.Errorf("raft: endpoint certificate %q is not authorized for Raft peer RPCs", u.String())
		}
		if !strings.HasPrefix(u.Path, spiffeCoordPrefix) {
			return 0, fmt.Errorf("raft: unsupported SPIFFE URI path %q", u.String())
		}
		rawID := strings.TrimPrefix(u.Path, spiffeCoordPrefix)
		id, ok := parseCoordSPIFFEID(rawID)
		if !ok {
			return 0, fmt.Errorf("raft: invalid coordinator SPIFFE URI %q", u.String())
		}
		coordMatches++
		if coordMatches > 1 {
			return 0, errors.New("raft: certificate contains multiple coordinator SPIFFE URIs")
		}
		matchedID = id
	}
	if coordMatches != 1 {
		return 0, errors.New("raft: certificate missing coordinator SPIFFE URI spiffe://retrocomp.network/coord/<id> or spiffe://retrocomp.network/coord/coord-<ordinal>")
	}
	return NodeID(matchedID), nil
}

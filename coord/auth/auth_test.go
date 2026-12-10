package auth_test

import (
	"bufio"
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
	"net/url"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/peer"
	"google.golang.org/grpc/status"

	"retrocomp.network/coord/auth"
	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

type nonIPAddr string

func (a nonIPAddr) Network() string { return "custom" }
func (a nonIPAddr) String() string  { return string(a) }

type dummyAuthInfo struct{}

func (dummyAuthInfo) AuthType() string { return "dummy" }

func testWGKey(seed byte) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	for i := range k {
		k[i] = seed + byte(i)
	}
	return k
}

func newTestStore(t *testing.T) (*store.MemoryStore, *keytable.Verifier) {
	t.Helper()
	signer, err := keytable.GenerateSignerV1("coord-auth-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	st, err := store.NewMemoryStore(signer, 24*time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("MemoryStore.Close() error: %v", closeErr)
		}
	})
	return st, verifier
}

func writeFile(t *testing.T, dir, name string, data []byte) string {
	t.Helper()
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, data, 0o600); err != nil {
		t.Fatalf("os.WriteFile(%q) error: %v", p, err)
	}
	return p
}

func makeCustomCert(t *testing.T, cn string, uris []*url.URL) *x509.Certificate {
	t.Helper()
	key, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	if err != nil {
		t.Fatalf("ecdsa.GenerateKey() error: %v", err)
	}
	now := time.Now().UTC()
	tmpl := &x509.Certificate{
		SerialNumber: big.NewInt(1),
		Subject:      pkix.Name{CommonName: cn},
		NotBefore:    now.Add(-time.Minute),
		NotAfter:     now.Add(time.Hour),
		URIs:         uris,
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &key.PublicKey, key)
	if err != nil {
		t.Fatalf("x509.CreateCertificate() error: %v", err)
	}
	cert, err := x509.ParseCertificate(der)
	if err != nil {
		t.Fatalf("x509.ParseCertificate() error: %v", err)
	}
	return cert
}

func TestWireGuardIPAuthenticator(t *testing.T) {
	t.Parallel()

	if _, err := auth.NewWireGuardIPAuthenticator(nil); err == nil {
		t.Fatal("NewWireGuardIPAuthenticator(nil) = nil error, want error")
	}

	st, _ := newTestStore(t)
	if _, err := st.EnrollNode(42, testWGKey(1), keytable.IPv4(10, 253, 0, 42), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(42) error: %v", err)
	}
	if _, err := st.EnrollNode(99, testWGKey(2), keytable.IPv4(10, 253, 0, 99), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(99) error: %v", err)
	}
	if _, err := st.RevokeNode(99); err != nil {
		t.Fatalf("RevokeNode(99) error: %v", err)
	}

	authn, err := auth.NewWireGuardIPAuthenticator(st)
	if err != nil {
		t.Fatalf("NewWireGuardIPAuthenticator() error: %v", err)
	}

	tests := []struct {
		name     string
		ctx      context.Context
		wantID   uint64
		wantCode codes.Code
	}{
		{
			name: "valid_mgmt_ipv4",
			ctx: peer.NewContext(t.Context(), &peer.Peer{
				Addr: &net.TCPAddr{IP: net.IPv4(10, 253, 0, 42), Port: 54321},
			}),
			wantID:   42,
			wantCode: codes.OK,
		},
		{
			name: "valid_ipv4_mapped_ipv6",
			ctx: peer.NewContext(t.Context(), &peer.Peer{
				Addr: &net.TCPAddr{IP: net.ParseIP("::ffff:10.253.0.42"), Port: 54321},
			}),
			wantID:   42,
			wantCode: codes.OK,
		},
		{
			name: "client_subnet_rejected",
			ctx: peer.NewContext(t.Context(), &peer.Peer{
				Addr: &net.TCPAddr{IP: net.IPv4(10, 128, 0, 1), Port: 54321},
			}),
			wantCode: codes.Unauthenticated,
		},
		{
			name: "service_subnet_rejected",
			ctx: peer.NewContext(t.Context(), &peer.Peer{
				Addr: &net.TCPAddr{IP: net.IPv4(10, 254, 254, 254), Port: 54321},
			}),
			wantCode: codes.Unauthenticated,
		},
		{
			name: "loopback_rejected",
			ctx: peer.NewContext(t.Context(), &peer.Peer{
				Addr: &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 54321},
			}),
			wantCode: codes.Unauthenticated,
		},
		{
			name: "unknown_mgmt_ip_rejected",
			ctx: peer.NewContext(t.Context(), &peer.Peer{
				Addr: &net.TCPAddr{IP: net.IPv4(10, 253, 7, 7), Port: 54321},
			}),
			wantCode: codes.Unauthenticated,
		},
		{
			name: "revoked_node_rejected",
			ctx: peer.NewContext(t.Context(), &peer.Peer{
				Addr: &net.TCPAddr{IP: net.IPv4(10, 253, 0, 99), Port: 54321},
			}),
			wantCode: codes.Unauthenticated,
		},
		{
			name: "ipv6_rejected",
			ctx: peer.NewContext(t.Context(), &peer.Peer{
				Addr: &net.TCPAddr{IP: net.ParseIP("2001:db8::1"), Port: 54321},
			}),
			wantCode: codes.Unauthenticated,
		},
		{
			name: "non_ip_addr_rejected",
			ctx: peer.NewContext(t.Context(), &peer.Peer{
				Addr: nonIPAddr("bufconn"),
			}),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "missing_peer_rejected",
			ctx:      t.Context(),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "nil_peer_addr_rejected",
			ctx:      peer.NewContext(t.Context(), &peer.Peer{}),
			wantCode: codes.Unauthenticated,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			gotID, gotErr := authn.AuthenticateNode(tt.ctx)
			if gotCode := status.Code(gotErr); gotCode != tt.wantCode {
				t.Fatalf("AuthenticateNode(%s) code = %v (err=%v), want %v", tt.name, gotCode, gotErr, tt.wantCode)
			}
			if tt.wantCode == codes.OK && gotID != tt.wantID {
				t.Fatalf("AuthenticateNode(%s) = %d, want %d", tt.name, gotID, tt.wantID)
			}
		})
	}
}

func TestMTLSAuthenticatorUnit(t *testing.T) {
	t.Parallel()

	if _, err := auth.NewMTLSAuthenticator(nil); err == nil {
		t.Fatal("NewMTLSAuthenticator(nil) = nil error, want error")
	}

	st, _ := newTestStore(t)
	if _, err := st.EnrollNode(7, testWGKey(10), keytable.IPv4(10, 253, 1, 7), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(7) error: %v", err)
	}
	if _, err := st.EnrollNode(8, testWGKey(11), keytable.IPv4(10, 253, 1, 8), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(8) error: %v", err)
	}
	if _, err := st.RevokeNode(8); err != nil {
		t.Fatalf("RevokeNode(8) error: %v", err)
	}

	authn, err := auth.NewMTLSAuthenticator(st)
	if err != nil {
		t.Fatalf("NewMTLSAuthenticator() error: %v", err)
	}

	ctxWithCert := func(cert *x509.Certificate) context.Context {
		return peer.NewContext(t.Context(), &peer.Peer{
			AuthInfo: credentials.TLSInfo{
				State: tls.ConnectionState{
					VerifiedChains: [][]*x509.Certificate{{cert}},
				},
			},
		})
	}

	wrongDomain, err := url.Parse("spiffe://evil.example/node/7")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}
	coordSPIFFE, err := url.Parse("spiffe://retrocomp.network/coord/7")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}
	querySPIFFE, err := url.Parse("spiffe://retrocomp.network/node/7?x=1")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}
	forceQuerySPIFFE, err := url.Parse("spiffe://retrocomp.network/node/7?")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}
	fragmentSPIFFE, err := url.Parse("spiffe://retrocomp.network/node/7#frag")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}
	userInfoSPIFFE, err := url.Parse("spiffe://user@retrocomp.network/node/7")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}
	rawPathSPIFFE, err := url.Parse("spiffe://retrocomp.network/node/%37")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}
	opaqueSPIFFE, err := url.Parse("spiffe:retrocomp.network/node/7")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}
	zeroSPIFFE, err := url.Parse("spiffe://retrocomp.network/node/0")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}
	leadingZeroSPIFFE, err := url.Parse("spiffe://retrocomp.network/node/07")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}

	tests := []struct {
		name     string
		ctx      context.Context
		wantID   uint64
		wantCode codes.Code
	}{
		{
			name:     "valid_spiffe_and_cn",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", []*url.URL{auth.NodeSPIFFEURI(7)})),
			wantID:   7,
			wantCode: codes.OK,
		},
		{
			name:     "valid_spiffe_only",
			ctx:      ctxWithCert(makeCustomCert(t, "endpoint", []*url.URL{auth.NodeSPIFFEURI(7)})),
			wantID:   7,
			wantCode: codes.OK,
		},
		{
			name:     "valid_cn_only",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", nil)),
			wantID:   7,
			wantCode: codes.OK,
		},
		{
			name:     "conflicting_spiffe_and_cn",
			ctx:      ctxWithCert(makeCustomCert(t, "node-8", []*url.URL{auth.NodeSPIFFEURI(7)})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "multiple_spiffe_uris",
			ctx:      ctxWithCert(makeCustomCert(t, "", []*url.URL{auth.NodeSPIFFEURI(7), auth.NodeSPIFFEURI(7)})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "wrong_trust_domain",
			ctx:      ctxWithCert(makeCustomCert(t, "other", []*url.URL{wrongDomain})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "wrong_trust_domain_no_cn_fallback",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", []*url.URL{wrongDomain})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "coord_spiffe_rejected_no_cn_fallback",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", []*url.URL{coordSPIFFE})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "valid_node_plus_coord_spiffe_rejected",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", []*url.URL{auth.NodeSPIFFEURI(7), coordSPIFFE})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "non_canonical_query_spiffe",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", []*url.URL{querySPIFFE})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "non_canonical_force_query_spiffe",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", []*url.URL{forceQuerySPIFFE})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "non_canonical_fragment_spiffe",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", []*url.URL{fragmentSPIFFE})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "non_canonical_userinfo_spiffe",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", []*url.URL{userInfoSPIFFE})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "non_canonical_rawpath_spiffe",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", []*url.URL{rawPathSPIFFE})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "non_canonical_opaque_spiffe",
			ctx:      ctxWithCert(makeCustomCert(t, "node-7", []*url.URL{opaqueSPIFFE})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "zero_node_id_spiffe",
			ctx:      ctxWithCert(makeCustomCert(t, "", []*url.URL{zeroSPIFFE})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "non_canonical_spiffe_id",
			ctx:      ctxWithCert(makeCustomCert(t, "", []*url.URL{leadingZeroSPIFFE})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "non_canonical_cn_id",
			ctx:      ctxWithCert(makeCustomCert(t, "node-07", nil)),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "revoked_node_cert",
			ctx:      ctxWithCert(makeCustomCert(t, "node-8", []*url.URL{auth.NodeSPIFFEURI(8)})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "unknown_node_cert",
			ctx:      ctxWithCert(makeCustomCert(t, "node-999", []*url.URL{auth.NodeSPIFFEURI(999)})),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "missing_peer",
			ctx:      t.Context(),
			wantCode: codes.Unauthenticated,
		},
		{
			name:     "non_tls_auth_info",
			ctx:      peer.NewContext(t.Context(), &peer.Peer{AuthInfo: dummyAuthInfo{}}),
			wantCode: codes.Unauthenticated,
		},
		{
			name: "empty_verified_chains",
			ctx: peer.NewContext(t.Context(), &peer.Peer{
				AuthInfo: credentials.TLSInfo{State: tls.ConnectionState{}},
			}),
			wantCode: codes.Unauthenticated,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			gotID, gotErr := authn.AuthenticateNode(tt.ctx)
			if gotCode := status.Code(gotErr); gotCode != tt.wantCode {
				t.Fatalf("AuthenticateNode(%s) code = %v (err=%v), want %v", tt.name, gotCode, gotErr, tt.wantCode)
			}
			if tt.wantCode == codes.OK && gotID != tt.wantID {
				t.Fatalf("AuthenticateNode(%s) = %d, want %d", tt.name, gotID, tt.wantID)
			}
		})
	}
}

func TestChainedAuthenticator(t *testing.T) {
	t.Parallel()

	if _, err := auth.NewChainedAuthenticator(); err == nil {
		t.Fatal("NewChainedAuthenticator() = nil error, want error")
	}
	if _, err := auth.NewChainedAuthenticator(nil); err == nil {
		t.Fatal("NewChainedAuthenticator(nil) = nil error, want error")
	}

	st, _ := newTestStore(t)
	if _, err := st.EnrollNode(11, testWGKey(20), keytable.IPv4(10, 253, 2, 11), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(11) error: %v", err)
	}
	if _, err := st.EnrollNode(12, testWGKey(21), keytable.IPv4(10, 253, 2, 12), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(12) error: %v", err)
	}

	mtlsAuth, err := auth.NewMTLSAuthenticator(st)
	if err != nil {
		t.Fatalf("NewMTLSAuthenticator() error: %v", err)
	}
	wgAuth, err := auth.NewWireGuardIPAuthenticator(st)
	if err != nil {
		t.Fatalf("NewWireGuardIPAuthenticator() error: %v", err)
	}
	chained, err := auth.NewChainedAuthenticator(mtlsAuth, wgAuth)
	if err != nil {
		t.Fatalf("NewChainedAuthenticator() error: %v", err)
	}

	// mTLS takes precedence when both are present.
	bothCtx := peer.NewContext(t.Context(), &peer.Peer{
		Addr: &net.TCPAddr{IP: net.IPv4(10, 253, 2, 12), Port: 1234},
		AuthInfo: credentials.TLSInfo{
			State: tls.ConnectionState{
				VerifiedChains: [][]*x509.Certificate{{makeCustomCert(t, "node-11", []*url.URL{auth.NodeSPIFFEURI(11)})}},
			},
		},
	})
	gotID, err := chained.AuthenticateNode(bothCtx)
	if err != nil || gotID != 11 {
		t.Fatalf("AuthenticateNode(both) = (%d, %v), want (11, nil)", gotID, err)
	}

	// Falls back to WG management IP when no TLS cert is present.
	wgOnlyCtx := peer.NewContext(t.Context(), &peer.Peer{
		Addr: &net.TCPAddr{IP: net.IPv4(10, 253, 2, 12), Port: 1234},
	})
	gotID, err = chained.AuthenticateNode(wgOnlyCtx)
	if err != nil || gotID != 12 {
		t.Fatalf("AuthenticateNode(wgOnly) = (%d, %v), want (12, nil)", gotID, err)
	}

	// Falls back to WG management IP on TLS handshake without any client cert
	// (VerifyClientCertIfGiven where PeerCertificates is empty).
	tlsNoCertCtx := peer.NewContext(t.Context(), &peer.Peer{
		Addr: &net.TCPAddr{IP: net.IPv4(10, 253, 2, 12), Port: 1234},
		AuthInfo: credentials.TLSInfo{
			State: tls.ConnectionState{Version: tls.VersionTLS13, HandshakeComplete: true},
		},
	})
	if _, noCertErr := mtlsAuth.AuthenticateNode(tlsNoCertCtx); !errors.Is(noCertErr, auth.ErrNoClientCertificate) {
		t.Fatalf("MTLSAuthenticator(no client cert) err = %v, want errors.Is(_, ErrNoClientCertificate)", noCertErr)
	}
	gotID, err = chained.AuthenticateNode(tlsNoCertCtx)
	if err != nil || gotID != 12 {
		t.Fatalf("AuthenticateNode(tlsNoCert) = (%d, %v), want (12, nil)", gotID, err)
	}

	// MUST NOT fall back to WG management IP when a client cert was presented
	// and explicitly rejected (revoked node, invalid SPIFFE, or unverified chain).
	if _, err := st.EnrollNode(13, testWGKey(22), keytable.IPv4(10, 253, 2, 13), nil, "eu-west"); err != nil {
		t.Fatalf("EnrollNode(13) error: %v", err)
	}
	if _, err := st.RevokeNode(13); err != nil {
		t.Fatalf("RevokeNode(13) error: %v", err)
	}
	revokedCert := makeCustomCert(t, "node-13", []*url.URL{auth.NodeSPIFFEURI(13)})
	revokedOnActiveWGIPCtx := peer.NewContext(t.Context(), &peer.Peer{
		Addr: &net.TCPAddr{IP: net.IPv4(10, 253, 2, 12), Port: 1234},
		AuthInfo: credentials.TLSInfo{
			State: tls.ConnectionState{
				PeerCertificates: []*x509.Certificate{revokedCert},
				VerifiedChains:   [][]*x509.Certificate{{revokedCert}},
			},
		},
	})
	if _, revErr := mtlsAuth.AuthenticateNode(revokedOnActiveWGIPCtx); errors.Is(revErr, auth.ErrNoClientCertificate) {
		t.Fatalf("MTLSAuthenticator(revoked cert) mistakenly wrapped ErrNoClientCertificate: %v", revErr)
	}
	if got, err := chained.AuthenticateNode(revokedOnActiveWGIPCtx); status.Code(err) != codes.Unauthenticated {
		t.Fatalf("AuthenticateNode(revoked cert on active WG IP) = (%d, %v), want Unauthenticated (no fallback)", got, err)
	}

	coordURI, err := url.Parse("spiffe://retrocomp.network/coord/12")
	if err != nil {
		t.Fatalf("url.Parse() error: %v", err)
	}
	coordCert := makeCustomCert(t, "node-12", []*url.URL{coordURI})
	coordCertOnActiveWGIPCtx := peer.NewContext(t.Context(), &peer.Peer{
		Addr: &net.TCPAddr{IP: net.IPv4(10, 253, 2, 12), Port: 1234},
		AuthInfo: credentials.TLSInfo{
			State: tls.ConnectionState{
				PeerCertificates: []*x509.Certificate{coordCert},
				VerifiedChains:   [][]*x509.Certificate{{coordCert}},
			},
		},
	})
	if got, err := chained.AuthenticateNode(coordCertOnActiveWGIPCtx); status.Code(err) != codes.Unauthenticated {
		t.Fatalf("AuthenticateNode(coord cert on active WG IP) = (%d, %v), want Unauthenticated (no fallback)", got, err)
	}

	unverifiedCert := makeCustomCert(t, "node-12", []*url.URL{auth.NodeSPIFFEURI(12)})
	unverifiedOnActiveWGIPCtx := peer.NewContext(t.Context(), &peer.Peer{
		Addr: &net.TCPAddr{IP: net.IPv4(10, 253, 2, 12), Port: 1234},
		AuthInfo: credentials.TLSInfo{
			State: tls.ConnectionState{
				PeerCertificates: []*x509.Certificate{unverifiedCert},
			},
		},
	})
	if got, err := chained.AuthenticateNode(unverifiedOnActiveWGIPCtx); status.Code(err) != codes.Unauthenticated {
		t.Fatalf("AuthenticateNode(unverified cert on active WG IP) = (%d, %v), want Unauthenticated (no fallback)", got, err)
	}

	// Fails closed when neither succeeds.
	if _, err := chained.AuthenticateNode(t.Context()); status.Code(err) != codes.Unauthenticated {
		t.Fatalf("AuthenticateNode(none) code = %v, want Unauthenticated", status.Code(err))
	}
}

func TestMTLSGRPCIntegration(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	trustedCA, err := auth.GenerateCA("rcn-test-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA(trusted) error: %v", err)
	}
	untrustedCA, err := auth.GenerateCA("rogue-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA(rogue) error: %v", err)
	}

	srvCertPEM, srvKeyPEM, err := trustedCA.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert() error: %v", err)
	}
	node1CertPEM, node1KeyPEM, err := trustedCA.IssueNodeCert(1, time.Hour)
	if err != nil {
		t.Fatalf("IssueNodeCert(1) error: %v", err)
	}
	node2CertPEM, node2KeyPEM, err := trustedCA.IssueNodeCert(2, time.Hour)
	if err != nil {
		t.Fatalf("IssueNodeCert(2) error: %v", err)
	}
	rogueCertPEM, rogueKeyPEM, err := untrustedCA.IssueNodeCert(1, time.Hour)
	if err != nil {
		t.Fatalf("IssueNodeCert(rogue) error: %v", err)
	}

	caFile := writeFile(t, dir, "ca.pem", trustedCA.CertPEM)
	srvCertFile := writeFile(t, dir, "server.crt", srvCertPEM)
	srvKeyFile := writeFile(t, dir, "server.key", srvKeyPEM)
	node1CertFile := writeFile(t, dir, "node1.crt", node1CertPEM)
	node1KeyFile := writeFile(t, dir, "node1.key", node1KeyPEM)
	node2CertFile := writeFile(t, dir, "node2.crt", node2CertPEM)
	node2KeyFile := writeFile(t, dir, "node2.key", node2KeyPEM)
	rogueCertFile := writeFile(t, dir, "rogue.crt", rogueCertPEM)
	rogueKeyFile := writeFile(t, dir, "rogue.key", rogueKeyPEM)

	st, verifier := newTestStore(t)
	if _, err := st.EnrollNode(1, testWGKey(30), keytable.IPv4(10, 253, 3, 1), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.EnrollNode(2, testWGKey(31), keytable.IPv4(10, 253, 3, 2), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}
	if _, err := st.RevokeNode(2); err != nil {
		t.Fatalf("RevokeNode(2) error: %v", err)
	}

	mtlsAuth, err := auth.NewMTLSAuthenticator(st)
	if err != nil {
		t.Fatalf("NewMTLSAuthenticator() error: %v", err)
	}
	coordSrv, err := server.New(st, mtlsAuth)
	if err != nil {
		t.Fatalf("server.New() error: %v", err)
	}

	startMTLSServer := func(t *testing.T, clientAuth tls.ClientAuthType) string {
		t.Helper()
		serverTLS, err := auth.NewServerTLSConfig(srvCertFile, srvKeyFile, caFile)
		if err != nil {
			t.Fatalf("NewServerTLSConfig() error: %v", err)
		}
		serverTLS.ClientAuth = clientAuth

		lis, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("net.Listen() error: %v", err)
		}
		grpcServer := grpc.NewServer(grpc.Creds(credentials.NewTLS(serverTLS)))
		coordSrv.Register(grpcServer)

		done := make(chan struct{})
		go func() {
			defer close(done)
			if serveErr := grpcServer.Serve(lis); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
				t.Errorf("grpcServer.Serve() error: %v", serveErr)
			}
		}()
		t.Cleanup(func() {
			grpcServer.GracefulStop()
			if closeErr := lis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				t.Errorf("lis.Close() error: %v", closeErr)
			}
			<-done
		})
		return lis.Addr().String()
	}

	dial := func(t *testing.T, target, certFile, keyFile string) rcnpb.CoordinationClient {
		t.Helper()
		clientTLS, err := auth.NewClientTLSConfig(certFile, keyFile, caFile, "localhost")
		if err != nil {
			t.Fatalf("NewClientTLSConfig() error: %v", err)
		}
		conn, err := grpc.NewClient(target, grpc.WithTransportCredentials(credentials.NewTLS(clientTLS)))
		if err != nil {
			t.Fatalf("grpc.NewClient() error: %v", err)
		}
		t.Cleanup(func() {
			if closeErr := conn.Close(); closeErr != nil {
				t.Errorf("conn.Close() error: %v", closeErr)
			}
		})
		return rcnpb.NewCoordinationClient(conn)
	}

	strictAddr := startMTLSServer(t, tls.RequireAndVerifyClientCert)
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	// 1. Valid active node 1 succeeds on UpdateUnderlay and RotateKey.
	node1Client := dial(t, strictAddr, node1CertFile, node1KeyFile)
	if _, err := node1Client.UpdateUnderlay(ctx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 51820}},
	}); err != nil {
		t.Fatalf("UpdateUnderlay(active node 1) error: %v", err)
	}

	newKey := testWGKey(77)
	rotResp, err := node1Client.RotateKey(ctx, &rcnpb.RotateKeyRequest{
		NewWgPublicKey: newKey[:],
	})
	if err != nil {
		t.Fatalf("RotateKey(active node 1) error: %v", err)
	}
	kt, err := verifier.VerifySignedKeyTable(rotResp.GetLatestTable(), time.Now().UTC(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable() error: %v", err)
	}
	idx, err := keytable.BuildIndex(kt)
	if err != nil {
		t.Fatalf("BuildIndex() error: %v", err)
	}
	if peerRec, ok := idx.ByKey(newKey); !ok || peerRec.NodeId != 1 {
		t.Fatalf("ByKey(newKey) = (%v, %v), want node 1", peerRec, ok)
	}

	// 2. Revoked node 2's cert completes TLS handshake but is rejected by MTLSAuthenticator.
	node2Client := dial(t, strictAddr, node2CertFile, node2KeyFile)
	if _, err := node2Client.UpdateUnderlay(ctx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.2", Port: 51820}},
	}); status.Code(err) != codes.Unauthenticated {
		t.Fatalf("UpdateUnderlay(revoked node 2) code = %v (err=%v), want Unauthenticated", status.Code(err), err)
	}
	revokedKey := testWGKey(88)
	if _, err := node2Client.RotateKey(ctx, &rcnpb.RotateKeyRequest{
		NewWgPublicKey: revokedKey[:],
	}); status.Code(err) != codes.Unauthenticated {
		t.Fatalf("RotateKey(revoked node 2) code = %v (err=%v), want Unauthenticated", status.Code(err), err)
	}

	// 3. Untrusted client cert (signed by rogue CA) is rejected at TLS handshake.
	rogueClient := dial(t, strictAddr, rogueCertFile, rogueKeyFile)
	if _, err := rogueClient.UpdateUnderlay(ctx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.3", Port: 51820}},
	}); err == nil {
		t.Fatal("UpdateUnderlay(rogue cert) succeeded, want TLS error")
	}

	// 4. Missing client cert is rejected at TLS handshake under RequireAndVerifyClientCert.
	noCertClient := dial(t, strictAddr, "", "")
	if _, err := noCertClient.UpdateUnderlay(ctx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.4", Port: 51820}},
	}); err == nil {
		t.Fatal("UpdateUnderlay(no client cert, strict mTLS) succeeded, want TLS error")
	}

	// 5. Missing client cert under VerifyClientCertIfGiven is rejected with codes.Unauthenticated.
	optionalAddr := startMTLSServer(t, tls.VerifyClientCertIfGiven)
	optionalNoCertClient := dial(t, optionalAddr, "", "")
	if _, err := optionalNoCertClient.GetKeyTable(ctx, &rcnpb.SyncRequest{}); err != nil {
		t.Fatalf("GetKeyTable(no client cert, VerifyClientCertIfGiven) error: %v", err)
	}
	if _, err := optionalNoCertClient.UpdateUnderlay(ctx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.5", Port: 51820}},
	}); status.Code(err) != codes.Unauthenticated {
		t.Fatalf("UpdateUnderlay(no client cert, VerifyClientCertIfGiven) code = %v (err=%v), want Unauthenticated", status.Code(err), err)
	}
}

func parseLeafSerial(t *testing.T, certPEM []byte) string {
	t.Helper()
	block, _ := pem.Decode(certPEM)
	if block == nil {
		t.Fatal("pem.Decode(certPEM) = nil, want CERTIFICATE block")
	}
	cert, err := x509.ParseCertificate(block.Bytes)
	if err != nil {
		t.Fatalf("x509.ParseCertificate() error: %v", err)
	}
	return cert.SerialNumber.String()
}

func writeAtomicFile(dst string, data []byte, preserveMtime time.Time) error {
	f, err := os.CreateTemp(filepath.Dir(dst), ".rot-*")
	if err != nil {
		return err
	}
	tmpPath := f.Name()
	cleanupTemp := func() {
		// Best-effort temp file removal on error path; original error is returned.
		_ = os.Remove(tmpPath)
	}
	if _, err := f.Write(data); err != nil {
		// Best-effort close on write failure; write error takes precedence.
		_ = f.Close()
		cleanupTemp()
		return err
	}
	if err := f.Close(); err != nil {
		cleanupTemp()
		return err
	}
	if !preserveMtime.IsZero() {
		if err := os.Chtimes(tmpPath, preserveMtime, preserveMtime); err != nil {
			cleanupTemp()
			return err
		}
	}
	if err := os.Rename(tmpPath, dst); err != nil {
		cleanupTemp()
		return err
	}
	return nil
}

func atomicReplaceFile(t *testing.T, dst string, data []byte, preserveMtime time.Time) {
	t.Helper()
	if err := writeAtomicFile(dst, data, preserveMtime); err != nil {
		t.Fatalf("writeAtomicFile(%q) error: %v", dst, err)
	}
}

func startSerialEchoTLSServer(t *testing.T, serverTLS *tls.Config) string {
	t.Helper()
	lis, err := tls.Listen("tcp", "127.0.0.1:0", serverTLS)
	if err != nil {
		t.Fatalf("tls.Listen() error: %v", err)
	}

	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		for {
			conn, acceptErr := lis.Accept()
			if acceptErr != nil {
				if errors.Is(acceptErr, net.ErrClosed) {
					return
				}
				return
			}
			wg.Add(1)
			go func(c net.Conn) {
				defer wg.Done()
				defer func() {
					// Best-effort close of server-side test connection after handshake echo.
					_ = c.Close()
				}()
				tlsConn, ok := c.(*tls.Conn)
				if !ok {
					return
				}
				if err := tlsConn.SetDeadline(time.Now().Add(5 * time.Second)); err != nil {
					return
				}
				if err := tlsConn.Handshake(); err != nil {
					return
				}
				state := tlsConn.ConnectionState()
				if len(state.PeerCertificates) == 0 {
					return
				}
				if _, err := fmt.Fprintf(tlsConn, "%s\n", state.PeerCertificates[0].SerialNumber.String()); err != nil {
					return
				}
			}(conn)
		}
	}()

	t.Cleanup(func() {
		if closeErr := lis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("lis.Close() error: %v", closeErr)
		}
		wg.Wait()
	})
	return lis.Addr().String()
}

func handshakeSerials(addr string, clientTLS *tls.Config) (serverSerial, clientSerial string, err error) {
	conn, err := tls.DialWithDialer(&net.Dialer{Timeout: 5 * time.Second}, "tcp", addr, clientTLS)
	if err != nil {
		return "", "", err
	}
	defer func() {
		// Read-only test client connection teardown; handshake result already captured.
		_ = conn.Close()
	}()

	if err := conn.SetDeadline(time.Now().Add(5 * time.Second)); err != nil {
		return "", "", fmt.Errorf("set deadline: %w", err)
	}
	state := conn.ConnectionState()
	if state.Version != tls.VersionTLS13 {
		return "", "", fmt.Errorf("TLS version = %#x, want TLS 1.3 (%#x)", state.Version, tls.VersionTLS13)
	}
	if len(state.PeerCertificates) == 0 {
		return "", "", errors.New("server presented no peer certificates")
	}
	serverSerial = state.PeerCertificates[0].SerialNumber.String()

	line, err := bufio.NewReader(conn).ReadString('\n')
	if err != nil {
		return "", "", fmt.Errorf("read client serial echo: %w", err)
	}
	return serverSerial, strings.TrimSpace(line), nil
}

func TestTLSConfigStartupFailClosed(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	ca, err := auth.GenerateCA("rcn-failclosed-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA() error: %v", err)
	}
	caFile := writeFile(t, dir, "ca.pem", ca.CertPEM)

	cert1PEM, key1PEM, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert(1) error: %v", err)
	}
	_, key2PEM, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert(2) error: %v", err)
	}

	cert1File := writeFile(t, dir, "cert1.pem", cert1PEM)
	key1File := writeFile(t, dir, "key1.pem", key1PEM)
	key2File := writeFile(t, dir, "key2.pem", key2PEM)
	corruptFile := writeFile(t, dir, "corrupt.pem", []byte("not valid pem"))
	missingFile := filepath.Join(dir, "does-not-exist.pem")

	tests := []struct {
		name     string
		certFile string
		keyFile  string
	}{
		{name: "missing_cert", certFile: missingFile, keyFile: key1File},
		{name: "missing_key", certFile: cert1File, keyFile: missingFile},
		{name: "corrupt_cert", certFile: corruptFile, keyFile: key1File},
		{name: "corrupt_key", certFile: cert1File, keyFile: corruptFile},
		{name: "mismatched_keypair", certFile: cert1File, keyFile: key2File},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			if _, err := auth.NewServerTLSConfig(tt.certFile, tt.keyFile, caFile); err == nil {
				t.Errorf("NewServerTLSConfig(%q, %q) = nil error, want startup failure", tt.certFile, tt.keyFile)
			}
			if _, err := auth.NewClientTLSConfig(tt.certFile, tt.keyFile, caFile, "localhost"); err == nil {
				t.Errorf("NewClientTLSConfig(%q, %q) = nil error, want startup failure", tt.certFile, tt.keyFile)
			}
		})
	}
}

func TestTLSConfigHotReloadAndResilience(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	ca, err := auth.GenerateCA("rcn-hotreload-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA() error: %v", err)
	}
	caFile := writeFile(t, dir, "ca.pem", ca.CertPEM)

	srv1Cert, srv1Key, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert(S1) error: %v", err)
	}
	srv2Cert, srv2Key, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert(S2) error: %v", err)
	}
	srv3Cert, srv3Key, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert(S3) error: %v", err)
	}

	cli1Cert, cli1Key, err := ca.IssueNodeCert(101, time.Hour)
	if err != nil {
		t.Fatalf("IssueNodeCert(C1) error: %v", err)
	}
	cli2Cert, cli2Key, err := ca.IssueNodeCert(101, time.Hour)
	if err != nil {
		t.Fatalf("IssueNodeCert(C2) error: %v", err)
	}

	wantS1 := parseLeafSerial(t, srv1Cert)
	wantS2 := parseLeafSerial(t, srv2Cert)
	wantS3 := parseLeafSerial(t, srv3Cert)
	wantC1 := parseLeafSerial(t, cli1Cert)
	wantC2 := parseLeafSerial(t, cli2Cert)

	srvCertFile := writeFile(t, dir, "server.crt", srv1Cert)
	srvKeyFile := writeFile(t, dir, "server.key", srv1Key)
	cliCertFile := writeFile(t, dir, "client.crt", cli1Cert)
	cliKeyFile := writeFile(t, dir, "client.key", cli1Key)

	srvCertStat, err := os.Stat(srvCertFile)
	if err != nil {
		t.Fatalf("os.Stat(srvCertFile) error: %v", err)
	}
	srvKeyStat, err := os.Stat(srvKeyFile)
	if err != nil {
		t.Fatalf("os.Stat(srvKeyFile) error: %v", err)
	}
	cliCertStat, err := os.Stat(cliCertFile)
	if err != nil {
		t.Fatalf("os.Stat(cliCertFile) error: %v", err)
	}
	cliKeyStat, err := os.Stat(cliKeyFile)
	if err != nil {
		t.Fatalf("os.Stat(cliKeyFile) error: %v", err)
	}

	serverTLS, err := auth.NewServerTLSConfig(srvCertFile, srvKeyFile, caFile)
	if err != nil {
		t.Fatalf("NewServerTLSConfig() error: %v", err)
	}
	if len(serverTLS.Certificates) != 0 || serverTLS.GetCertificate == nil {
		t.Fatalf("serverTLS static Certificates len=%d, GetCertificate=%v; want nil Certificates and non-nil GetCertificate", len(serverTLS.Certificates), serverTLS.GetCertificate != nil)
	}

	clientTLS, err := auth.NewClientTLSConfig(cliCertFile, cliKeyFile, caFile, "localhost")
	if err != nil {
		t.Fatalf("NewClientTLSConfig() error: %v", err)
	}
	if len(clientTLS.Certificates) != 0 || clientTLS.GetClientCertificate == nil {
		t.Fatalf("clientTLS static Certificates len=%d, GetClientCertificate=%v; want nil Certificates and non-nil GetClientCertificate", len(clientTLS.Certificates), clientTLS.GetClientCertificate != nil)
	}

	addr := startSerialEchoTLSServer(t, serverTLS)

	// Handshake #1: initial S1 and C1.
	gotSrv, gotCli, err := handshakeSerials(addr, clientTLS)
	if err != nil {
		t.Fatalf("handshake #1 error: %v", err)
	}
	if gotSrv != wantS1 || gotCli != wantC1 {
		t.Fatalf("handshake #1 serials = (server=%s, client=%s), want (server=%s, client=%s)", gotSrv, gotCli, wantS1, wantC1)
	}

	// Atomically rotate BOTH server and client certs preserving the exact original
	// mtime (same-second inode swap) to prove os.SameFile detects atomic rotations.
	atomicReplaceFile(t, srvCertFile, srv2Cert, srvCertStat.ModTime())
	atomicReplaceFile(t, srvKeyFile, srv2Key, srvKeyStat.ModTime())
	atomicReplaceFile(t, cliCertFile, cli2Cert, cliCertStat.ModTime())
	atomicReplaceFile(t, cliKeyFile, cli2Key, cliKeyStat.ModTime())

	// Wait past the 1s reload check interval and verify Handshake #2 sees S2 and C2.
	waitForSerials := func(desc, wantSrv, wantCli string) {
		t.Helper()
		deadline := time.Now().Add(4 * time.Second)
		var lastSrv, lastCli string
		for time.Now().Before(deadline) {
			s, c, hsErr := handshakeSerials(addr, clientTLS)
			if hsErr != nil {
				t.Fatalf("%s handshake error: %v", desc, hsErr)
			}
			lastSrv, lastCli = s, c
			if s == wantSrv && c == wantCli {
				return
			}
			time.Sleep(100 * time.Millisecond)
		}
		t.Fatalf("%s serials = (server=%s, client=%s), want (server=%s, client=%s)", desc, lastSrv, lastCli, wantSrv, wantCli)
	}
	waitForSerials("handshake #2 after atomic swap", wantS2, wantC2)

	// Mid-write resilience #1: overwrite server tls.key with corrupt PEM.
	if err := os.WriteFile(srvKeyFile, []byte("corrupt-pem-mid-write"), 0o600); err != nil {
		t.Fatalf("os.WriteFile(corrupt key) error: %v", err)
	}
	time.Sleep(1150 * time.Millisecond)
	gotSrv, gotCli, err = handshakeSerials(addr, clientTLS)
	if err != nil {
		t.Fatalf("handshake during corrupt key error: %v", err)
	}
	if gotSrv != wantS2 || gotCli != wantC2 {
		t.Fatalf("handshake during corrupt key serials = (server=%s, client=%s), want last known-good (server=%s, client=%s)", gotSrv, gotCli, wantS2, wantC2)
	}

	// Mid-write resilience #2: server tls.key replaced with mismatched S3 key while cert is still S2.
	atomicReplaceFile(t, srvKeyFile, srv3Key, time.Time{})
	time.Sleep(1150 * time.Millisecond)
	gotSrv, gotCli, err = handshakeSerials(addr, clientTLS)
	if err != nil {
		t.Fatalf("handshake during mismatched key error: %v", err)
	}
	if gotSrv != wantS2 || gotCli != wantC2 {
		t.Fatalf("handshake during mismatched key serials = (server=%s, client=%s), want last known-good (server=%s, client=%s)", gotSrv, gotCli, wantS2, wantC2)
	}

	// Mid-write resilience #3: server tls.key transiently absent (os.Stat ENOENT).
	if err := os.Remove(srvKeyFile); err != nil {
		t.Fatalf("os.Remove(srvKeyFile) error: %v", err)
	}
	time.Sleep(1150 * time.Millisecond)
	gotSrv, gotCli, err = handshakeSerials(addr, clientTLS)
	if err != nil {
		t.Fatalf("handshake during missing key error: %v", err)
	}
	if gotSrv != wantS2 || gotCli != wantC2 {
		t.Fatalf("handshake during missing key serials = (server=%s, client=%s), want last known-good (server=%s, client=%s)", gotSrv, gotCli, wantS2, wantC2)
	}

	// Recovery: write valid matching S3 cert + key -> handshake switches to S3.
	atomicReplaceFile(t, srvCertFile, srv3Cert, time.Time{})
	atomicReplaceFile(t, srvKeyFile, srv3Key, time.Time{})
	waitForSerials("handshake #3 after S3 recovery", wantS3, wantC2)
}

func TestTLSConfigConcurrentHotReloadRace(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	ca, err := auth.GenerateCA("rcn-race-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA() error: %v", err)
	}
	caFile := writeFile(t, dir, "ca.pem", ca.CertPEM)

	type certPair struct {
		certPEM []byte
		keyPEM  []byte
		serial  string
	}
	const numGenerations = 6
	srvPairs := make([]certPair, numGenerations)
	cliPairs := make([]certPair, numGenerations)
	validSrvSerials := make(map[string]bool, numGenerations)
	validCliSerials := make(map[string]bool, numGenerations)

	for i := range numGenerations {
		sc, sk, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
		if err != nil {
			t.Fatalf("IssueServerCert(%d) error: %v", i, err)
		}
		cc, ck, err := ca.IssueNodeCert(202, time.Hour)
		if err != nil {
			t.Fatalf("IssueNodeCert(%d) error: %v", i, err)
		}
		sSerial := parseLeafSerial(t, sc)
		cSerial := parseLeafSerial(t, cc)
		srvPairs[i] = certPair{certPEM: sc, keyPEM: sk, serial: sSerial}
		cliPairs[i] = certPair{certPEM: cc, keyPEM: ck, serial: cSerial}
		validSrvSerials[sSerial] = true
		validCliSerials[cSerial] = true
	}

	srvCertFile := writeFile(t, dir, "server.crt", srvPairs[0].certPEM)
	srvKeyFile := writeFile(t, dir, "server.key", srvPairs[0].keyPEM)
	cliCertFile := writeFile(t, dir, "client.crt", cliPairs[0].certPEM)
	cliKeyFile := writeFile(t, dir, "client.key", cliPairs[0].keyPEM)

	serverTLS, err := auth.NewServerTLSConfig(srvCertFile, srvKeyFile, caFile)
	if err != nil {
		t.Fatalf("NewServerTLSConfig() error: %v", err)
	}
	clientTLS, err := auth.NewClientTLSConfig(cliCertFile, cliKeyFile, caFile, "localhost")
	if err != nil {
		t.Fatalf("NewClientTLSConfig() error: %v", err)
	}
	addr := startSerialEchoTLSServer(t, serverTLS)

	ctx, cancel := context.WithTimeout(t.Context(), 2500*time.Millisecond)
	defer cancel()

	var (
		mu         sync.Mutex
		seenSrv    = make(map[string]bool)
		seenCli    = make(map[string]bool)
		handshakes int
	)

	var wg sync.WaitGroup
	// Rapidly rotate both server and client certificates while concurrent handshakes run.
	wg.Add(1)
	go func() {
		defer wg.Done()
		ticker := time.NewTicker(150 * time.Millisecond)
		defer ticker.Stop()
		gen := 1
		for {
			select {
			case <-ctx.Done():
				return
			case <-ticker.C:
				idx := gen % numGenerations
				gen++
				// Non-atomic two-file swap intentionally exercises mid-rotation
				// mismatch resilience under concurrent handshakes.
				if err := writeAtomicFile(srvCertFile, srvPairs[idx].certPEM, time.Time{}); err != nil {
					t.Errorf("rotate server cert: %v", err)
					return
				}
				if err := writeAtomicFile(srvKeyFile, srvPairs[idx].keyPEM, time.Time{}); err != nil {
					t.Errorf("rotate server key: %v", err)
					return
				}
				if err := writeAtomicFile(cliCertFile, cliPairs[idx].certPEM, time.Time{}); err != nil {
					t.Errorf("rotate client cert: %v", err)
					return
				}
				if err := writeAtomicFile(cliKeyFile, cliPairs[idx].keyPEM, time.Time{}); err != nil {
					t.Errorf("rotate client key: %v", err)
					return
				}
			}
		}
	}()

	const numWorkers = 8
	for range numWorkers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for ctx.Err() == nil {
				sSerial, cSerial, hsErr := handshakeSerials(addr, clientTLS)
				if hsErr != nil {
					t.Errorf("concurrent handshake error: %v", hsErr)
					return
				}
				if !validSrvSerials[sSerial] {
					t.Errorf("unexpected server serial %q", sSerial)
					return
				}
				if !validCliSerials[cSerial] {
					t.Errorf("unexpected client serial %q", cSerial)
					return
				}
				mu.Lock()
				seenSrv[sSerial] = true
				seenCli[cSerial] = true
				handshakes++
				mu.Unlock()
			}
		}()
	}

	wg.Wait()

	if handshakes == 0 {
		t.Fatal("completed 0 concurrent handshakes")
	}
	if len(seenSrv) < 2 {
		t.Errorf("observed %d distinct server serials during concurrent rotation, want >= 2", len(seenSrv))
	}
	if len(seenCli) < 2 {
		t.Errorf("observed %d distinct client serials during concurrent rotation, want >= 2", len(seenCli))
	}
}

func issueCertWithWindow(t *testing.T, ca *auth.CA, tmpl *x509.Certificate) (certPEM, keyPEM []byte) {
	t.Helper()
	key, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	if err != nil {
		t.Fatalf("ecdsa.GenerateKey() error: %v", err)
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, ca.Cert, &key.PublicKey, ca.Key)
	if err != nil {
		t.Fatalf("x509.CreateCertificate() error: %v", err)
	}
	keyDER, err := x509.MarshalECPrivateKey(key)
	if err != nil {
		t.Fatalf("x509.MarshalECPrivateKey() error: %v", err)
	}
	certPEM = pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der})
	keyPEM = pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: keyDER})
	return certPEM, keyPEM
}

func TestTLSConfigRejectsExpiredCert(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	ca, err := auth.GenerateCA("rcn-expired-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA() error: %v", err)
	}
	caFile := writeFile(t, dir, "ca.pem", ca.CertPEM)

	now := time.Now().UTC()
	expiredSrvCert, expiredSrvKey := issueCertWithWindow(t, ca, &x509.Certificate{
		SerialNumber:          big.NewInt(1001),
		Subject:               pkix.Name{CommonName: "localhost"},
		NotBefore:             now.Add(-2 * time.Hour),
		NotAfter:              now.Add(-time.Hour),
		KeyUsage:              x509.KeyUsageDigitalSignature,
		ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
		BasicConstraintsValid: true,
		DNSNames:              []string{"localhost"},
		IPAddresses:           []net.IP{net.IPv4(127, 0, 0, 1)},
	})
	expiredCliCert, expiredCliKey := issueCertWithWindow(t, ca, &x509.Certificate{
		SerialNumber:          big.NewInt(1002),
		Subject:               pkix.Name{CommonName: "node-101"},
		NotBefore:             now.Add(-2 * time.Hour),
		NotAfter:              now.Add(-time.Hour),
		KeyUsage:              x509.KeyUsageDigitalSignature,
		ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageClientAuth},
		BasicConstraintsValid: true,
		URIs:                  []*url.URL{auth.NodeSPIFFEURI(101)},
	})

	expiredSrvCertFile := writeFile(t, dir, "expired-server.crt", expiredSrvCert)
	expiredSrvKeyFile := writeFile(t, dir, "expired-server.key", expiredSrvKey)
	expiredCliCertFile := writeFile(t, dir, "expired-client.crt", expiredCliCert)
	expiredCliKeyFile := writeFile(t, dir, "expired-client.key", expiredCliKey)

	// Confirm the expired cert/key fixtures are valid matching PEM key pairs so
	// rejection is specifically due to certificate expiration.
	if _, err := tls.LoadX509KeyPair(expiredSrvCertFile, expiredSrvKeyFile); err != nil {
		t.Fatalf("tls.LoadX509KeyPair(expired server) error: %v", err)
	}
	if _, err := tls.LoadX509KeyPair(expiredCliCertFile, expiredCliKeyFile); err != nil {
		t.Fatalf("tls.LoadX509KeyPair(expired client) error: %v", err)
	}

	// (a) Startup fails closed on an already-expired leaf certificate.
	if _, err := auth.NewServerTLSConfig(expiredSrvCertFile, expiredSrvKeyFile, caFile); err == nil || !strings.Contains(err.Error(), "expired") {
		t.Fatalf("NewServerTLSConfig(expired) error = %v, want error containing %q", err, "expired")
	}
	if _, err := auth.NewClientTLSConfig(expiredCliCertFile, expiredCliKeyFile, caFile, "localhost"); err == nil || !strings.Contains(err.Error(), "expired") {
		t.Fatalf("NewClientTLSConfig(expired) error = %v, want error containing %q", err, "expired")
	}

	// Freshly issued certs with minor forward NotBefore clock skew are still accepted.
	skewCert, skewKey := issueCertWithWindow(t, ca, &x509.Certificate{
		SerialNumber:          big.NewInt(1003),
		Subject:               pkix.Name{CommonName: "localhost"},
		NotBefore:             now.Add(5 * time.Second),
		NotAfter:              now.Add(time.Hour),
		KeyUsage:              x509.KeyUsageDigitalSignature,
		ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
		BasicConstraintsValid: true,
		DNSNames:              []string{"localhost"},
		IPAddresses:           []net.IP{net.IPv4(127, 0, 0, 1)},
	})
	skewCertFile := writeFile(t, dir, "skew.crt", skewCert)
	skewKeyFile := writeFile(t, dir, "skew.key", skewKey)
	if _, err := auth.NewServerTLSConfig(skewCertFile, skewKeyFile, caFile); err != nil {
		t.Fatalf("NewServerTLSConfig(minor NotBefore skew) error = %v, want nil", err)
	}

	// (b) Rotating disk files to an already-expired matching cert+key keeps serving
	// the previous valid cached cert for both server and client.
	srv1Cert, srv1Key, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert(S1) error: %v", err)
	}
	srv2Cert, srv2Key, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert(S2) error: %v", err)
	}
	cli1Cert, cli1Key, err := ca.IssueNodeCert(101, time.Hour)
	if err != nil {
		t.Fatalf("IssueNodeCert(C1) error: %v", err)
	}
	cli2Cert, cli2Key, err := ca.IssueNodeCert(101, time.Hour)
	if err != nil {
		t.Fatalf("IssueNodeCert(C2) error: %v", err)
	}

	wantS1 := parseLeafSerial(t, srv1Cert)
	wantS2 := parseLeafSerial(t, srv2Cert)
	wantC1 := parseLeafSerial(t, cli1Cert)
	wantC2 := parseLeafSerial(t, cli2Cert)

	srvCertFile := writeFile(t, dir, "server.crt", srv1Cert)
	srvKeyFile := writeFile(t, dir, "server.key", srv1Key)
	cliCertFile := writeFile(t, dir, "client.crt", cli1Cert)
	cliKeyFile := writeFile(t, dir, "client.key", cli1Key)

	serverTLS, err := auth.NewServerTLSConfig(srvCertFile, srvKeyFile, caFile)
	if err != nil {
		t.Fatalf("NewServerTLSConfig(S1) error: %v", err)
	}
	clientTLS, err := auth.NewClientTLSConfig(cliCertFile, cliKeyFile, caFile, "localhost")
	if err != nil {
		t.Fatalf("NewClientTLSConfig(C1) error: %v", err)
	}
	addr := startSerialEchoTLSServer(t, serverTLS)

	gotSrv, gotCli, err := handshakeSerials(addr, clientTLS)
	if err != nil {
		t.Fatalf("initial handshake error: %v", err)
	}
	if gotSrv != wantS1 || gotCli != wantC1 {
		t.Fatalf("initial handshake serials = (server=%s, client=%s), want (server=%s, client=%s)", gotSrv, gotCli, wantS1, wantC1)
	}

	// Replace both server and client disk files with valid matching but already-expired pairs.
	atomicReplaceFile(t, srvCertFile, expiredSrvCert, time.Time{})
	atomicReplaceFile(t, srvKeyFile, expiredSrvKey, time.Time{})
	atomicReplaceFile(t, cliCertFile, expiredCliCert, time.Time{})
	atomicReplaceFile(t, cliKeyFile, expiredCliKey, time.Time{})

	time.Sleep(1150 * time.Millisecond)

	gotSrv, gotCli, err = handshakeSerials(addr, clientTLS)
	if err != nil {
		t.Fatalf("handshake after rotating to expired cert error: %v", err)
	}
	if gotSrv != wantS1 || gotCli != wantC1 {
		t.Fatalf("handshake after expired rotation serials = (server=%s, client=%s), want cached (server=%s, client=%s)", gotSrv, gotCli, wantS1, wantC1)
	}

	// Subsequent rotation to fresh valid matching certs succeeds.
	atomicReplaceFile(t, srvCertFile, srv2Cert, time.Time{})
	atomicReplaceFile(t, srvKeyFile, srv2Key, time.Time{})
	atomicReplaceFile(t, cliCertFile, cli2Cert, time.Time{})
	atomicReplaceFile(t, cliKeyFile, cli2Key, time.Time{})

	deadline := time.Now().Add(4 * time.Second)
	for time.Now().Before(deadline) {
		gotSrv, gotCli, err = handshakeSerials(addr, clientTLS)
		if err != nil {
			t.Fatalf("recovery handshake error: %v", err)
		}
		if gotSrv == wantS2 && gotCli == wantC2 {
			return
		}
		time.Sleep(100 * time.Millisecond)
	}
	t.Fatalf("recovery handshake serials = (server=%s, client=%s), want (server=%s, client=%s)", gotSrv, gotCli, wantS2, wantC2)
}

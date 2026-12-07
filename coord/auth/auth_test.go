package auth_test

import (
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"errors"
	"math/big"
	"net"
	"net/url"
	"os"
	"path/filepath"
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

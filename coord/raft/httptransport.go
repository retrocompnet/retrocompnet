package raft

import (
	"bytes"
	"context"
	"crypto/tls"
	"crypto/x509"
	"errors"
	"fmt"
	"io"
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

	spiffeTrustDomain = "retrocomp.network"
	spiffeCoordPrefix = "/coord/"
	spiffeNodePrefix  = "/node/"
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
	// to require URI SAN spiffe://retrocomp.network/coord/<from>.
	PeerCertVerifier func(cert *x509.Certificate, from NodeID) error
	// RequirePeerCert enforces that inbound requests on Handler carry a
	// verified TLS peer certificate (403 Forbidden otherwise). Also enforced
	// automatically whenever PeerCertVerifier is non-nil or ClientTLS carries
	// a client certificate.
	RequirePeerCert bool
}

// HTTPTransport implements Transport over standard-library net/http with
// protobuf-encoded raftpb.Message payloads and optional TLS 1.3 / mTLS. It is
// safe for concurrent use.
type HTTPTransport struct {
	peerAddrs        map[NodeID]string
	transport        *http.Transport
	client           *http.Client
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
		addrs[id] = trimmed
	}

	var tlsCfg *tls.Config
	if cfg.ClientTLS != nil {
		tlsCfg = cfg.ClientTLS.Clone()
	}

	tr := &http.Transport{
		DialContext: (&net.Dialer{
			Timeout:   timeout,
			KeepAlive: 30 * time.Second,
		}).DialContext,
		TLSClientConfig:       tlsCfg,
		ForceAttemptHTTP2:     true,
		MaxIdleConns:          64,
		MaxIdleConnsPerHost:   16,
		IdleConnTimeout:       30 * time.Second,
		TLSHandshakeTimeout:   timeout,
		ExpectContinueTimeout: time.Second,
	}

	requirePeerCert := cfg.RequirePeerCert || cfg.PeerCertVerifier != nil || (tlsCfg != nil && len(tlsCfg.Certificates) > 0)

	return &HTTPTransport{
		peerAddrs: addrs,
		transport: tr,
		client: &http.Client{
			Transport: tr,
			Timeout:   timeout,
		},
		peerCertVerifier: cfg.PeerCertVerifier,
		requirePeerCert:  requirePeerCert,
	}, nil
}

// Close releases any idle connections held by the transport.
func (t *HTTPTransport) Close() {
	if t != nil && t.transport != nil {
		t.transport.CloseIdleConnections()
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
		if t.requirePeerCert && !hasVerifiedPeerCert {
			http.Error(w, "verified client certificate required", http.StatusForbidden)
			return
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

		if r.TLS != nil && (t.requirePeerCert || len(r.TLS.PeerCertificates) > 0 || len(r.TLS.VerifiedChains) > 0) {
			if !hasVerifiedPeerCert {
				http.Error(w, "verified client certificate required", http.StatusForbidden)
				return
			}
			verifier := t.peerCertVerifier
			if verifier == nil {
				verifier = VerifyCoordPeerCert
			}
			if err := verifier(r.TLS.VerifiedChains[0][0], NodeID(msg.GetFrom())); err != nil {
				http.Error(w, fmt.Sprintf("peer certificate unauthorized: %v", err), http.StatusForbidden)
				return
			}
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

	resp, err := t.client.Do(req)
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

// VerifyCoordPeerCert validates that cert carries exactly one coordinator
// SPIFFE URI SAN (spiffe://retrocomp.network/coord/<from>) matching from and
// does not carry an endpoint /node/ SPIFFE URI.
func VerifyCoordPeerCert(cert *x509.Certificate, from NodeID) error {
	if cert == nil {
		return errors.New("raft: peer certificate is nil")
	}
	if from == 0 {
		return errors.New("raft: message sender ID must be non-zero")
	}

	var matchedID uint64
	var coordMatches int
	for _, u := range cert.URIs {
		if u == nil || u.Scheme != "spiffe" || u.Host != spiffeTrustDomain {
			continue
		}
		if strings.HasPrefix(u.Path, spiffeNodePrefix) {
			return fmt.Errorf("raft: endpoint certificate %q is not authorized for Raft peer RPCs", u.String())
		}
		if !strings.HasPrefix(u.Path, spiffeCoordPrefix) {
			continue
		}
		rawID := strings.TrimPrefix(u.Path, spiffeCoordPrefix)
		id, err := strconv.ParseUint(rawID, 10, 64)
		if err != nil || id == 0 || strconv.FormatUint(id, 10) != rawID {
			return fmt.Errorf("raft: invalid coordinator SPIFFE URI %q", u.String())
		}
		coordMatches++
		if coordMatches > 1 {
			return errors.New("raft: certificate contains multiple coordinator SPIFFE URIs")
		}
		matchedID = id
	}
	if coordMatches != 1 {
		return errors.New("raft: certificate missing coordinator SPIFFE URI spiffe://retrocomp.network/coord/<id>")
	}
	if matchedID != uint64(from) {
		return fmt.Errorf("raft: certificate coordinator ID %d does not match message sender %d", matchedID, from)
	}
	return nil
}

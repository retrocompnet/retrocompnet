package raft

import (
	"bytes"
	"context"
	"crypto/tls"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/url"
	"strings"
	"time"
)

const (
	// RequestVotePath is the HTTP endpoint path for Raft RequestVote RPCs.
	RequestVotePath = "/raft/v1/request-vote"
	// AppendEntriesPath is the HTTP endpoint path for Raft AppendEntries RPCs.
	AppendEntriesPath = "/raft/v1/append-entries"

	maxRequestVoteBodyBytes   = 1 << 20 // 1 MiB
	maxAppendEntriesBodyBytes = 4 << 20 // 4 MiB
	maxReplyBodyBytes         = 1 << 20 // 1 MiB
	defaultHTTPTimeout        = 2 * time.Second
)

// HTTPTransportConfig configures an HTTPTransport for peer-to-peer Raft RPCs.
type HTTPTransportConfig struct {
	// PeerAddrs maps each cluster member NodeID to its base HTTP/HTTPS URL
	// (for example, "https://127.0.0.1:9444").
	PeerAddrs map[NodeID]string
	// ClientTLS configures TLS 1.3 / mTLS for outbound RPCs. When nil, the
	// standard HTTP client TLS defaults apply.
	ClientTLS *tls.Config
	// Timeout bounds outbound HTTP requests when the caller's context does not
	// set an earlier deadline. Defaults to 2s when zero.
	Timeout time.Duration
}

// HTTPTransport implements Transport over standard-library net/http with
// optional TLS 1.3 / mTLS. It is safe for concurrent use.
type HTTPTransport struct {
	peerAddrs map[NodeID]string
	transport *http.Transport
	client    *http.Client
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

	return &HTTPTransport{
		peerAddrs: addrs,
		transport: tr,
		client: &http.Client{
			Transport: tr,
			Timeout:   timeout,
		},
	}, nil
}

// Close releases any idle connections held by the transport.
func (t *HTTPTransport) Close() {
	if t != nil && t.transport != nil {
		t.transport.CloseIdleConnections()
	}
}

// Handler returns an http.Handler serving Raft RequestVote and AppendEntries
// RPCs for node on RequestVotePath and AppendEntriesPath.
func (t *HTTPTransport) Handler(node *Node) http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc(RequestVotePath, func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if node == nil {
			http.Error(w, "raft node unavailable", http.StatusServiceUnavailable)
			return
		}
		var args RequestVoteArgs
		if status, err := decodeBoundedJSON(r.Body, maxRequestVoteBodyBytes, &args); err != nil {
			http.Error(w, err.Error(), status)
			return
		}
		reply := node.HandleRequestVote(args)
		writeJSONResponse(w, reply)
	})

	mux.HandleFunc(AppendEntriesPath, func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if node == nil {
			http.Error(w, "raft node unavailable", http.StatusServiceUnavailable)
			return
		}
		var args AppendEntriesArgs
		if status, err := decodeBoundedJSON(r.Body, maxAppendEntriesBodyBytes, &args); err != nil {
			http.Error(w, err.Error(), status)
			return
		}
		reply := node.HandleAppendEntries(args)
		writeJSONResponse(w, reply)
	})
	return mux
}

// SendRequestVote sends a JSON-encoded RequestVote RPC to target over HTTP/TLS.
func (t *HTTPTransport) SendRequestVote(ctx context.Context, target NodeID, args RequestVoteArgs) (RequestVoteReply, error) {
	var reply RequestVoteReply
	if err := t.postJSON(ctx, target, RequestVotePath, args, &reply); err != nil {
		return RequestVoteReply{}, err
	}
	return reply, nil
}

// SendAppendEntries sends a JSON-encoded AppendEntries RPC to target over HTTP/TLS.
func (t *HTTPTransport) SendAppendEntries(ctx context.Context, target NodeID, args AppendEntriesArgs) (AppendEntriesReply, error) {
	var reply AppendEntriesReply
	if err := t.postJSON(ctx, target, AppendEntriesPath, args, &reply); err != nil {
		return AppendEntriesReply{}, err
	}
	return reply, nil
}

func (t *HTTPTransport) postJSON(ctx context.Context, target NodeID, endpoint string, reqBody, respBody any) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	baseURL, ok := t.peerAddrs[target]
	if !ok {
		return fmt.Errorf("%w: unknown peer %d", ErrPeerUnreachable, target)
	}

	payload, err := json.Marshal(reqBody)
	if err != nil {
		return fmt.Errorf("raft: marshal RPC %s: %w", endpoint, err)
	}

	req, err := http.NewRequestWithContext(ctx, http.MethodPost, baseURL+endpoint, bytes.NewReader(payload))
	if err != nil {
		return fmt.Errorf("raft: build HTTP request %s: %w", endpoint, err)
	}
	req.Header.Set("Content-Type", "application/json")

	resp, err := t.client.Do(req)
	if err != nil {
		return fmt.Errorf("raft: send RPC %s to peer %d: %w", endpoint, target, err)
	}
	defer func() {
		// Drain any small trailing bytes so HTTP keep-alive connections can be reused.
		_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 64<<10))
		_ = resp.Body.Close() // Read-only response body cleanup.
	}()

	if resp.StatusCode != http.StatusOK {
		errSnippet, _ := io.ReadAll(io.LimitReader(resp.Body, 1024)) // Best-effort error detail.
		return fmt.Errorf("raft: peer %d RPC %s returned HTTP %d: %s", target, endpoint, resp.StatusCode, strings.TrimSpace(string(errSnippet)))
	}

	raw, err := io.ReadAll(io.LimitReader(resp.Body, maxReplyBodyBytes+1))
	if err != nil {
		return fmt.Errorf("raft: read RPC %s reply from peer %d: %w", endpoint, target, err)
	}
	if len(raw) > maxReplyBodyBytes {
		return fmt.Errorf("raft: RPC %s reply from peer %d exceeded %d bytes", endpoint, target, maxReplyBodyBytes)
	}
	if err := json.Unmarshal(raw, respBody); err != nil {
		return fmt.Errorf("raft: decode RPC %s reply from peer %d: %w", endpoint, target, err)
	}
	return nil
}

func decodeBoundedJSON(r io.Reader, limit int64, dst any) (int, error) {
	raw, err := io.ReadAll(io.LimitReader(r, limit+1))
	if err != nil {
		return http.StatusBadRequest, fmt.Errorf("read request body: %w", err)
	}
	if int64(len(raw)) > limit {
		return http.StatusRequestEntityTooLarge, fmt.Errorf("request body exceeds %d bytes", limit)
	}
	if err := json.Unmarshal(raw, dst); err != nil {
		return http.StatusBadRequest, fmt.Errorf("decode JSON body: %w", err)
	}
	return http.StatusOK, nil
}

func writeJSONResponse(w http.ResponseWriter, v any) {
	raw, err := json.Marshal(v)
	if err != nil {
		http.Error(w, "encode response", http.StatusInternalServerError)
		return
	}
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(http.StatusOK)
	// Ignore write errors if the peer disconnected after sending its request.
	_, _ = w.Write(raw)
}

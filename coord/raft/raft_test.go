package raft_test

import (
	"bytes"
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	cryptorand "crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"math/big"
	"math/rand/v2"
	"net"
	"net/http"
	"net/http/httptest"
	"net/url"
	"os"
	"path/filepath"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"go.etcd.io/raft/v3/raftpb"
	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/auth"
	"retrocomp.network/coord/raft"
	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

const (
	testTickInterval = 10 * time.Millisecond
	testRPCTimeout   = 100 * time.Millisecond
	testWaitTimeout  = 5 * time.Second
)

// safetyMonitor records every applied entry and observed leader across a test
// cluster and reports any violation of Raft election safety or state-machine
// safety.
type safetyMonitor struct {
	mu          sync.Mutex
	termLeaders map[uint64]raft.NodeID
	globalLog   map[uint64][]byte
	nodeApplied map[raft.NodeID][]raft.LogEntry
	violations  []string
}

func newSafetyMonitor(peers []raft.NodeID) *safetyMonitor {
	nodeApplied := make(map[raft.NodeID][]raft.LogEntry, len(peers))
	for _, id := range peers {
		nodeApplied[id] = nil
	}
	return &safetyMonitor{
		termLeaders: make(map[uint64]raft.NodeID),
		globalLog:   make(map[uint64][]byte),
		nodeApplied: nodeApplied,
	}
}

func (m *safetyMonitor) applyFunc(id raft.NodeID) raft.ApplyFunc {
	return func(entry raft.LogEntry) error {
		m.mu.Lock()
		defer m.mu.Unlock()

		applied := m.nodeApplied[id]
		if len(applied) > 0 {
			prevIdx := applied[len(applied)-1].Index
			if entry.Index <= prevIdx {
				m.violations = append(m.violations, fmt.Sprintf(
					"node %d applied index %d out of order after %d", id, entry.Index, prevIdx,
				))
			}
		}
		if prev, ok := m.globalLog[entry.Index]; ok {
			if !bytes.Equal(prev, entry.Command) {
				m.violations = append(m.violations, fmt.Sprintf(
					"raft_state_machine_safety violated at index %d: node %d applied %q, previously applied %q",
					entry.Index, id, entry.Command, prev,
				))
			}
		} else {
			m.globalLog[entry.Index] = bytes.Clone(entry.Command)
		}
		m.nodeApplied[id] = append(applied, raft.LogEntry{
			Index:   entry.Index,
			Term:    entry.Term,
			Command: bytes.Clone(entry.Command),
		})
		return nil
	}
}

func (m *safetyMonitor) recordStatus(st raft.Status) {
	if st.Role != raft.RoleLeader {
		return
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	if prev, ok := m.termLeaders[st.Term]; ok && prev != st.ID {
		m.violations = append(m.violations, fmt.Sprintf(
			"raft_election_safety violated in term %d: leaders %d and %d",
			st.Term, prev, st.ID,
		))
	} else {
		m.termLeaders[st.Term] = st.ID
	}
}

func (m *safetyMonitor) appliedSnapshot(id raft.NodeID) []raft.LogEntry {
	m.mu.Lock()
	defer m.mu.Unlock()
	src := m.nodeApplied[id]
	out := make([]raft.LogEntry, len(src))
	for i, e := range src {
		out[i] = raft.LogEntry{
			Index:   e.Index,
			Term:    e.Term,
			Command: bytes.Clone(e.Command),
		}
	}
	return out
}

func (m *safetyMonitor) checkViolations() []string {
	m.mu.Lock()
	defer m.mu.Unlock()
	if len(m.violations) == 0 {
		return nil
	}
	out := make([]string, len(m.violations))
	copy(out, m.violations)
	return out
}

type nodeRunner struct {
	node   *raft.Node
	cancel context.CancelFunc
	done   chan error
}

type testCluster struct {
	peers   []raft.NodeID
	net     *raft.Network
	monitor *safetyMonitor
	runners map[raft.NodeID]*nodeRunner
}

func newTestCluster(t *testing.T, count int, netSeed uint64) *testCluster {
	t.Helper()
	peers := make([]raft.NodeID, count)
	for i := range count {
		peers[i] = raft.NodeID(i + 1)
	}
	var net *raft.Network
	if netSeed != 0 {
		net = raft.NewNetworkWithSeed(netSeed)
	} else {
		net = raft.NewNetwork()
	}
	mon := newSafetyMonitor(peers)
	runners := make(map[raft.NodeID]*nodeRunner, count)
	for _, id := range peers {
		node, err := raft.New(raft.Config{
			ID:           id,
			Peers:        peers,
			Transport:    net,
			Apply:        mon.applyFunc(id),
			TickInterval: testTickInterval,
			RPCTimeout:   testRPCTimeout,
		})
		if err != nil {
			t.Fatalf("raft.New(id=%d): %v", id, err)
		}
		net.Register(node)
		runners[id] = &nodeRunner{node: node}
	}

	c := &testCluster{
		peers:   peers,
		net:     net,
		monitor: mon,
		runners: runners,
	}
	c.startAll(t)
	t.Cleanup(c.stopAll)
	return c
}

func (c *testCluster) startNode(t *testing.T, id raft.NodeID) {
	t.Helper()
	r := c.runners[id]
	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan error, 1)
	r.cancel = cancel
	r.done = done
	go func() {
		done <- r.node.Run(ctx)
	}()
}

func (c *testCluster) stopNode(id raft.NodeID) {
	r := c.runners[id]
	if r.cancel == nil {
		return
	}
	r.cancel()
	<-r.done
	r.cancel = nil
	r.done = nil
}

func (c *testCluster) startAll(t *testing.T) {
	t.Helper()
	for _, id := range c.peers {
		c.startNode(t, id)
	}
}

func (c *testCluster) stopAll() {
	for _, id := range c.peers {
		c.stopNode(id)
	}
}

func (c *testCluster) checkAllStatuses() {
	for _, id := range c.peers {
		c.monitor.recordStatus(c.runners[id].node.Status())
	}
}

func (c *testCluster) waitForLeaderIn(t *testing.T, subset []raft.NodeID, minTerm uint64, timeout time.Duration) (raft.NodeID, uint64) {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		c.checkAllStatuses()
		var leaders []raft.Status
		for _, id := range subset {
			st := c.runners[id].node.Status()
			if st.Role == raft.RoleLeader && st.Term >= minTerm {
				leaders = append(leaders, st)
			}
		}
		if len(leaders) == 1 {
			return leaders[0].ID, leaders[0].Term
		}
		if len(leaders) > 1 {
			seen := make(map[uint64]raft.NodeID, len(leaders))
			for _, st := range leaders {
				if prev, ok := seen[st.Term]; ok && prev != st.ID {
					t.Fatalf("multiple leaders in term %d: %d and %d", st.Term, prev, st.ID)
				}
				seen[st.Term] = st.ID
			}
		}
		time.Sleep(10 * time.Millisecond)
	}
	t.Fatalf("timed out after %v waiting for leader among %v (minTerm=%d)", timeout, subset, minTerm)
	return 0, 0
}

func (c *testCluster) waitForApplied(t *testing.T, subset []raft.NodeID, wantApplied uint64, timeout time.Duration) {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		c.checkAllStatuses()
		allCaughtUp := true
		for _, id := range subset {
			if c.runners[id].node.Status().LastApplied < wantApplied {
				allCaughtUp = false
				break
			}
		}
		if allCaughtUp {
			return
		}
		time.Sleep(10 * time.Millisecond)
	}
	for _, id := range subset {
		t.Logf("node %d status: %+v", id, c.runners[id].node.Status())
	}
	t.Fatalf("timed out after %v waiting for nodes %v to apply index %d", timeout, subset, wantApplied)
}

func (c *testCluster) proposeWithRetry(t *testing.T, subset []raft.NodeID, cmd []byte, timeout time.Duration) raft.LogEntry {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		leaderID, _ := c.waitForLeaderIn(t, subset, 1, time.Until(deadline))
		propCtx, cancel := context.WithTimeout(context.Background(), min(500*time.Millisecond, time.Until(deadline)))
		entry, err := c.runners[leaderID].node.Propose(propCtx, cmd)
		cancel()
		if err == nil {
			return entry
		}
		if errors.Is(err, raft.ErrNotLeader) || errors.Is(err, context.DeadlineExceeded) {
			time.Sleep(15 * time.Millisecond)
			continue
		}
		t.Fatalf("Propose(%q) on leader %d: unexpected error %v", cmd, leaderID, err)
	}
	t.Fatalf("timed out after %v proposing %q on %v", timeout, cmd, subset)
	return raft.LogEntry{}
}

func assertEntriesEqual(t *testing.T, desc string, got, want []raft.LogEntry) {
	t.Helper()
	if len(got) != len(want) {
		t.Errorf("%s: len = %d, want %d", desc, len(got), len(want))
		return
	}
	for i := range want {
		if got[i].Index != want[i].Index || got[i].Term != want[i].Term || !bytes.Equal(got[i].Command, want[i].Command) {
			t.Errorf("%s[%d] = {Index:%d Term:%d Command:%q}, want {Index:%d Term:%d Command:%q}",
				desc, i,
				got[i].Index, got[i].Term, got[i].Command,
				want[i].Index, want[i].Term, want[i].Command,
			)
		}
	}
}

func TestRaftThreeNodeElectionAndReplication(t *testing.T) {
	cluster := newTestCluster(t, 3, 0)

	leaderID, term := cluster.waitForLeaderIn(t, cluster.peers, 1, testWaitTimeout)
	if term == 0 {
		t.Fatalf("elected leader %d has term 0, want >= 1", leaderID)
	}

	const numCommands = 25
	want := make([]raft.LogEntry, 0, numCommands)
	var prevIdx uint64
	for i := 1; i <= numCommands; i++ {
		cmd := []byte(fmt.Sprintf("cmd-%d", i))
		entry := cluster.proposeWithRetry(t, cluster.peers, cmd, testWaitTimeout)
		if entry.Index <= prevIdx {
			t.Fatalf("Propose(%q) returned Index=%d, want > %d", cmd, entry.Index, prevIdx)
		}
		if !bytes.Equal(entry.Command, cmd) {
			t.Fatalf("Propose(%q) returned Command=%q, want %q", cmd, entry.Command, cmd)
		}
		prevIdx = entry.Index
		want = append(want, entry)
	}

	cluster.waitForApplied(t, cluster.peers, prevIdx, testWaitTimeout)

	for _, id := range cluster.peers {
		applied := cluster.monitor.appliedSnapshot(id)
		assertEntriesEqual(t, fmt.Sprintf("node %d applied", id), applied, want)
		snap := cluster.runners[id].node.LogSnapshot()
		assertEntriesEqual(t, fmt.Sprintf("node %d log snapshot", id), snap, want)
	}

	if v := cluster.monitor.checkViolations(); len(v) > 0 {
		t.Fatalf("safety violations: %v", v)
	}
}

func TestRaftLeaderCrashAndFailover(t *testing.T) {
	cluster := newTestCluster(t, 3, 0)

	oldLeaderID, oldTerm := cluster.waitForLeaderIn(t, cluster.peers, 1, testWaitTimeout)

	want := make([]raft.LogEntry, 0, 20)
	var prevIdx uint64
	for i := 1; i <= 10; i++ {
		cmd := []byte(fmt.Sprintf("before-crash-%d", i))
		entry := cluster.proposeWithRetry(t, cluster.peers, cmd, testWaitTimeout)
		if entry.Index <= prevIdx {
			t.Fatalf("Propose(%q) Index=%d, want > %d", cmd, entry.Index, prevIdx)
		}
		prevIdx = entry.Index
		want = append(want, entry)
	}
	cluster.waitForApplied(t, cluster.peers, prevIdx, testWaitTimeout)

	// Kill the current leader and detach it from the network.
	cluster.net.Unregister(oldLeaderID)
	cluster.stopNode(oldLeaderID)

	survivors := make([]raft.NodeID, 0, 2)
	for _, id := range cluster.peers {
		if id != oldLeaderID {
			survivors = append(survivors, id)
		}
	}

	newLeaderID, newTerm := cluster.waitForLeaderIn(t, survivors, oldTerm+1, testWaitTimeout)
	if newLeaderID == oldLeaderID {
		t.Fatalf("killed leader %d was re-elected", oldLeaderID)
	}
	if newTerm <= oldTerm {
		t.Fatalf("new leader term = %d, want > %d", newTerm, oldTerm)
	}

	for i := 11; i <= 20; i++ {
		cmd := []byte(fmt.Sprintf("after-failover-%d", i))
		entry := cluster.proposeWithRetry(t, survivors, cmd, testWaitTimeout)
		if entry.Index <= prevIdx {
			t.Fatalf("Propose(%q) Index=%d, want > %d", cmd, entry.Index, prevIdx)
		}
		prevIdx = entry.Index
		want = append(want, entry)
	}
	cluster.waitForApplied(t, survivors, prevIdx, testWaitTimeout)

	// Restart and rejoin the old leader; it must catch up identically with zero
	// divergence and without re-applying earlier entries.
	cluster.net.Register(cluster.runners[oldLeaderID].node)
	cluster.startNode(t, oldLeaderID)

	cluster.waitForApplied(t, cluster.peers, prevIdx, testWaitTimeout)

	for _, id := range cluster.peers {
		applied := cluster.monitor.appliedSnapshot(id)
		assertEntriesEqual(t, fmt.Sprintf("node %d applied", id), applied, want)
		snap := cluster.runners[id].node.LogSnapshot()
		assertEntriesEqual(t, fmt.Sprintf("node %d log snapshot", id), snap, want)
	}

	if v := cluster.monitor.checkViolations(); len(v) > 0 {
		t.Fatalf("safety violations: %v", v)
	}
}

func TestRaftNetworkPartitionSafety(t *testing.T) {
	cluster := newTestCluster(t, 5, 0)

	initialLeaderID, initialTerm := cluster.waitForLeaderIn(t, cluster.peers, 1, testWaitTimeout)

	// Commit a baseline entry across all 5 nodes before partitioning.
	baseEntry := cluster.proposeWithRetry(t, cluster.peers, []byte("baseline-1"), testWaitTimeout)
	cluster.waitForApplied(t, cluster.peers, baseEntry.Index, testWaitTimeout)

	// Partition into minority (2 nodes, containing the current leader) and
	// majority (3 nodes).
	minority := make([]raft.NodeID, 0, 2)
	majority := make([]raft.NodeID, 0, 3)
	minority = append(minority, initialLeaderID)
	for _, id := range cluster.peers {
		if id == initialLeaderID {
			continue
		}
		if len(minority) < 2 {
			minority = append(minority, id)
		} else {
			majority = append(majority, id)
		}
	}

	cluster.net.Partition(minority, majority)

	// Proposing to the minority leader MUST NOT commit. With CheckQuorum=true,
	// the minority leader also automatically steps down to follower.
	minorityCommitBefore := cluster.runners[initialLeaderID].node.Status().CommitIndex
	propCtx, cancel := context.WithTimeout(context.Background(), 250*time.Millisecond)
	_, err := cluster.runners[initialLeaderID].node.Propose(propCtx, []byte("minority-uncommitted"))
	cancel()
	if err == nil {
		t.Fatalf("minority leader %d committed a proposal while partitioned from majority", initialLeaderID)
	}
	if !errors.Is(err, context.DeadlineExceeded) && !errors.Is(err, raft.ErrNotLeader) {
		t.Fatalf("minority Propose error = %v, want DeadlineExceeded or ErrNotLeader", err)
	}
	for _, id := range minority {
		if got := cluster.runners[id].node.Status().CommitIndex; got != minorityCommitBefore {
			t.Fatalf("minority node %d CommitIndex = %d, want unchanged %d", id, got, minorityCommitBefore)
		}
	}

	// Majority partition must elect a new leader and commit new entries.
	majLeaderID, majTerm := cluster.waitForLeaderIn(t, majority, initialTerm+1, testWaitTimeout)
	if majTerm <= initialTerm {
		t.Fatalf("majority leader %d term = %d, want > %d", majLeaderID, majTerm, initialTerm)
	}

	want := []raft.LogEntry{baseEntry}
	prevIdx := baseEntry.Index
	for i := 2; i <= 6; i++ {
		cmd := []byte(fmt.Sprintf("majority-cmd-%d", i))
		entry := cluster.proposeWithRetry(t, majority, cmd, testWaitTimeout)
		if entry.Index <= prevIdx {
			t.Fatalf("majority Propose(%q) Index = %d, want > %d", cmd, entry.Index, prevIdx)
		}
		prevIdx = entry.Index
		want = append(want, entry)
	}
	cluster.waitForApplied(t, majority, prevIdx, testWaitTimeout)

	// Heal partition and verify all 5 nodes converge to identical committed logs
	// and applied sequences (any uncommitted minority entry is truncated).
	cluster.net.HealAll()

	// Commit one post-heal entry to verify the healed 5-node cluster is healthy.
	postHeal := cluster.proposeWithRetry(t, cluster.peers, []byte("post-heal-7"), testWaitTimeout)
	if postHeal.Index <= prevIdx {
		t.Fatalf("post-heal entry Index = %d, want > %d", postHeal.Index, prevIdx)
	}
	want = append(want, postHeal)

	cluster.waitForApplied(t, cluster.peers, postHeal.Index, testWaitTimeout)

	for _, id := range cluster.peers {
		applied := cluster.monitor.appliedSnapshot(id)
		assertEntriesEqual(t, fmt.Sprintf("node %d applied", id), applied, want)
		snap := cluster.runners[id].node.LogSnapshot()
		assertEntriesEqual(t, fmt.Sprintf("node %d log snapshot", id), snap, want)
	}

	if v := cluster.monitor.checkViolations(); len(v) > 0 {
		t.Fatalf("safety violations: %v", v)
	}
}

func genSeed(t *testing.T) uint64 {
	t.Helper()
	var seed uint64
	if raw := os.Getenv("RCN_GEN_SEED"); raw != "" {
		parsed, err := strconv.ParseUint(raw, 0, 64)
		if err != nil {
			t.Fatalf("parse RCN_GEN_SEED=%q: %v", raw, err)
		}
		seed = parsed
	} else {
		seed = uint64(time.Now().UnixNano())
	}
	t.Logf("generative seed=%d (reproduce with RCN_GEN_SEED=%d)", seed, seed)
	return seed
}

func TestGenerativeRaftClusterSafety(t *testing.T) {
	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0xa5a5a5a55a5a5a5a))

	cluster := newTestCluster(t, 3, seed)
	cluster.waitForLeaderIn(t, cluster.peers, 1, testWaitTimeout)

	var isolatedID raft.NodeID
	var committedCount int
	const totalSteps = 40

	for step := range totalSteps {
		action := rng.IntN(100)
		switch {
		case action < 55:
			// Propose a command on a leader (or random node to exercise ErrNotLeader).
			var target raft.NodeID
			if rng.IntN(5) == 0 {
				target = cluster.peers[rng.IntN(len(cluster.peers))]
			} else {
				for _, id := range cluster.peers {
					if id == isolatedID {
						continue
					}
					if cluster.runners[id].node.Status().Role == raft.RoleLeader {
						target = id
						break
					}
				}
				if target == 0 {
					target = cluster.peers[rng.IntN(len(cluster.peers))]
				}
			}
			cmd := []byte(fmt.Sprintf("gen-step-%d-%d", step, rng.Uint64()))
			ctx, cancel := context.WithTimeout(context.Background(), 200*time.Millisecond)
			_, err := cluster.runners[target].node.Propose(ctx, cmd)
			cancel()
			if err == nil {
				committedCount++
			}
		case action < 80:
			// Isolate the current leader (or a random node) so the remaining 2
			// nodes still form a quorum and elect a new leader.
			if isolatedID != 0 {
				cluster.net.Heal(isolatedID)
				isolatedID = 0
			}
			var victim raft.NodeID
			for _, id := range cluster.peers {
				if cluster.runners[id].node.Status().Role == raft.RoleLeader {
					victim = id
					break
				}
			}
			if victim == 0 {
				victim = cluster.peers[rng.IntN(len(cluster.peers))]
			}
			cluster.net.Isolate(victim)
			isolatedID = victim
			// Allow time for failover election among remaining 2 peers.
			time.Sleep(150 * time.Millisecond)
		default:
			// Heal everything and briefly test mild packet loss recovery.
			cluster.net.HealAll()
			isolatedID = 0
			if rng.IntN(2) == 0 {
				cluster.net.DropRate(0.1)
				time.Sleep(40 * time.Millisecond)
				cluster.net.DropRate(0)
			} else {
				time.Sleep(60 * time.Millisecond)
			}
		}

		// Check election safety and state-machine safety after every step.
		cluster.checkAllStatuses()
		if v := cluster.monitor.checkViolations(); len(v) > 0 {
			t.Fatalf("step %d safety violations: %v", step, v)
		}
	}

	// Heal all partitions, clear drop rate, commit a barrier entry, and assert
	// all 3 nodes converge to identical committed logs and applied histories.
	cluster.net.DropRate(0)
	cluster.net.HealAll()

	barrier := cluster.proposeWithRetry(t, cluster.peers, []byte("gen-final-barrier"), testWaitTimeout)
	cluster.waitForApplied(t, cluster.peers, barrier.Index, testWaitTimeout)

	refApplied := cluster.monitor.appliedSnapshot(cluster.peers[0])
	refLog := cluster.runners[cluster.peers[0]].node.LogSnapshot()
	if len(refApplied) == 0 || refApplied[len(refApplied)-1].Index != barrier.Index {
		t.Fatalf("node 1 last applied = %+v, want barrier index %d", refApplied, barrier.Index)
	}
	for _, id := range cluster.peers[1:] {
		assertEntriesEqual(t, fmt.Sprintf("node %d applied", id), cluster.monitor.appliedSnapshot(id), refApplied)
		assertEntriesEqual(t, fmt.Sprintf("node %d log snapshot", id), cluster.runners[id].node.LogSnapshot(), refLog)
	}

	cluster.checkAllStatuses()
	if v := cluster.monitor.checkViolations(); len(v) > 0 {
		t.Fatalf("final safety violations: %v", v)
	}
	t.Logf("generative run completed: steps=%d directCommits=%d finalIndex=%d applied=%d",
		totalSteps, committedCount, barrier.Index, len(refApplied))
}

func TestConfigValidation(t *testing.T) {
	net := raft.NewNetwork()
	tests := []struct {
		name    string
		cfg     raft.Config
		wantErr bool
	}{
		{
			name: "zero_id",
			cfg: raft.Config{
				ID:        0,
				Peers:     []raft.NodeID{1, 2, 3},
				Transport: net,
			},
			wantErr: true,
		},
		{
			name: "empty_peers",
			cfg: raft.Config{
				ID:        1,
				Transport: net,
			},
			wantErr: true,
		},
		{
			name: "nil_transport",
			cfg: raft.Config{
				ID:    1,
				Peers: []raft.NodeID{1},
			},
			wantErr: true,
		},
		{
			name: "zero_peer_id",
			cfg: raft.Config{
				ID:        1,
				Peers:     []raft.NodeID{1, 0},
				Transport: net,
			},
			wantErr: true,
		},
		{
			name: "duplicate_peers",
			cfg: raft.Config{
				ID:        1,
				Peers:     []raft.NodeID{1, 2, 2},
				Transport: net,
			},
			wantErr: true,
		},
		{
			name: "self_not_in_peers",
			cfg: raft.Config{
				ID:        1,
				Peers:     []raft.NodeID{2, 3},
				Transport: net,
			},
			wantErr: true,
		},
		{
			name: "negative_tick_interval",
			cfg: raft.Config{
				ID:           1,
				Peers:        []raft.NodeID{1},
				Transport:    net,
				TickInterval: -time.Millisecond,
			},
			wantErr: true,
		},
		{
			name: "negative_election_tick",
			cfg: raft.Config{
				ID:           1,
				Peers:        []raft.NodeID{1},
				Transport:    net,
				ElectionTick: -1,
			},
			wantErr: true,
		},
		{
			name: "election_tick_not_greater_than_heartbeat",
			cfg: raft.Config{
				ID:            1,
				Peers:         []raft.NodeID{1},
				Transport:     net,
				ElectionTick:  2,
				HeartbeatTick: 2,
			},
			wantErr: true,
		},
		{
			name: "negative_heartbeat_tick",
			cfg: raft.Config{
				ID:            1,
				Peers:         []raft.NodeID{1},
				Transport:     net,
				HeartbeatTick: -1,
			},
			wantErr: true,
		},
		{
			name: "negative_rpc_timeout",
			cfg: raft.Config{
				ID:         1,
				Peers:      []raft.NodeID{1},
				Transport:  net,
				RPCTimeout: -time.Millisecond,
			},
			wantErr: true,
		},
		{
			name: "valid_defaults",
			cfg: raft.Config{
				ID:        1,
				Peers:     []raft.NodeID{1, 2, 3},
				Transport: net,
			},
			wantErr: false,
		},
		{
			name: "valid_custom_ticks",
			cfg: raft.Config{
				ID:            1,
				Peers:         []raft.NodeID{1, 2, 3},
				Transport:     net,
				TickInterval:  20 * time.Millisecond,
				ElectionTick:  10,
				HeartbeatTick: 1,
			},
			wantErr: false,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			node, err := raft.New(tt.cfg)
			if (err != nil) != tt.wantErr {
				t.Fatalf("raft.New() err = %v, wantErr %v", err, tt.wantErr)
			}
			if !tt.wantErr && node == nil {
				t.Fatal("raft.New() returned nil node on success")
			}
		})
	}
}

func TestSingleNodeCluster(t *testing.T) {
	net := raft.NewNetwork()
	var appliedMu sync.Mutex
	var applied []string
	node, err := raft.New(raft.Config{
		ID:           1,
		Peers:        []raft.NodeID{1},
		Transport:    net,
		TickInterval: 10 * time.Millisecond,
		Apply: func(e raft.LogEntry) error {
			appliedMu.Lock()
			applied = append(applied, string(e.Command))
			appliedMu.Unlock()
			return nil
		},
	})
	if err != nil {
		t.Fatalf("raft.New(): %v", err)
	}
	net.Register(node)

	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan error, 1)
	go func() { done <- node.Run(ctx) }()
	defer func() {
		cancel()
		<-done
	}()

	// Wait for single node to elect itself.
	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		if node.Status().Role == raft.RoleLeader {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if got := node.Status().Role; got != raft.RoleLeader {
		t.Fatalf("single node role = %v, want %v", got, raft.RoleLeader)
	}

	entry, err := node.Propose(context.Background(), []byte("solo"))
	if err != nil {
		t.Fatalf("Propose(solo): %v", err)
	}
	if entry.Index == 0 || string(entry.Command) != "solo" {
		t.Errorf("Propose(solo) = %+v, want Index>0 Command=solo", entry)
	}
	appliedMu.Lock()
	defer appliedMu.Unlock()
	if len(applied) != 1 || applied[0] != "solo" {
		t.Errorf("applied = %v, want [solo]", applied)
	}
}

func TestProposeNonLeaderAndApplyError(t *testing.T) {
	t.Run("non_leader_hint", func(t *testing.T) {
		cluster := newTestCluster(t, 3, 0)
		leaderID, _ := cluster.waitForLeaderIn(t, cluster.peers, 1, testWaitTimeout)

		// Commit an entry so all followers definitely learn leaderID.
		entry := cluster.proposeWithRetry(t, cluster.peers, []byte("ping"), testWaitTimeout)
		cluster.waitForApplied(t, cluster.peers, entry.Index, testWaitTimeout)

		var followerID raft.NodeID
		for _, id := range cluster.peers {
			if id != leaderID {
				followerID = id
				break
			}
		}

		_, err := cluster.runners[followerID].node.Propose(context.Background(), []byte("x"))
		if !errors.Is(err, raft.ErrNotLeader) {
			t.Fatalf("follower Propose err = %v, want ErrNotLeader", err)
		}
		var nle *raft.NotLeaderError
		if !errors.As(err, &nle) {
			t.Fatalf("follower Propose err type = %T, want *raft.NotLeaderError", err)
		}
		if nle.LeaderID != leaderID {
			t.Errorf("NotLeaderError.LeaderID = %d, want %d", nle.LeaderID, leaderID)
		}
		if nle.Error() == "" {
			t.Error("NotLeaderError.Error() is empty")
		}
	})

	t.Run("apply_error_propagates", func(t *testing.T) {
		wantErr := errors.New("state machine rejected command")
		net := raft.NewNetwork()
		node, err := raft.New(raft.Config{
			ID:           1,
			Peers:        []raft.NodeID{1},
			Transport:    net,
			Apply:        func(raft.LogEntry) error { return wantErr },
			TickInterval: 10 * time.Millisecond,
		})
		if err != nil {
			t.Fatalf("raft.New(): %v", err)
		}
		ctx, cancel := context.WithCancel(context.Background())
		done := make(chan error, 1)
		go func() { done <- node.Run(ctx) }()
		defer func() {
			cancel()
			<-done
		}()

		deadline := time.Now().Add(2 * time.Second)
		for time.Now().Before(deadline) && node.Status().Role != raft.RoleLeader {
			time.Sleep(10 * time.Millisecond)
		}
		if node.Status().Role != raft.RoleLeader {
			t.Fatal("single node did not become leader")
		}

		_, err = node.Propose(context.Background(), []byte("bad"))
		if !errors.Is(err, wantErr) {
			t.Errorf("Propose(bad) err = %v, want %v", err, wantErr)
		}
	})

	t.Run("already_running_and_role_string", func(t *testing.T) {
		if got := raft.RoleFollower.String(); got != "follower" {
			t.Errorf("RoleFollower.String() = %q, want %q", got, "follower")
		}
		if got := raft.RoleCandidate.String(); got != "candidate" {
			t.Errorf("RoleCandidate.String() = %q, want %q", got, "candidate")
		}
		if got := raft.RoleLeader.String(); got != "leader" {
			t.Errorf("RoleLeader.String() = %q, want %q", got, "leader")
		}
		if got := raft.Role(99).String(); got != "Role(99)" {
			t.Errorf("Role(99).String() = %q, want %q", got, "Role(99)")
		}

		cluster := newTestCluster(t, 1, 0)
		cluster.waitForLeaderIn(t, cluster.peers, 1, testWaitTimeout)
		ctx, cancel := context.WithTimeout(context.Background(), time.Second)
		defer cancel()
		err := cluster.runners[1].node.Run(ctx)
		if !errors.Is(err, raft.ErrAlreadyRunning) {
			t.Errorf("second Run() err = %v, want ErrAlreadyRunning", err)
		}
	})
}

func TestNetworkPartitionAndDropRate(t *testing.T) {
	net := raft.NewNetworkWithSeed(42)
	peers := []raft.NodeID{1, 2}
	n1, err := raft.New(raft.Config{ID: 1, Peers: peers, Transport: net, TickInterval: 10 * time.Second})
	if err != nil {
		t.Fatalf("raft.New(1): %v", err)
	}
	n2, err := raft.New(raft.Config{ID: 2, Peers: peers, Transport: net, TickInterval: 10 * time.Second})
	if err != nil {
		t.Fatalf("raft.New(2): %v", err)
	}
	net.Register(n1)
	net.Register(n2)

	ctx, cancel := context.WithCancel(context.Background())
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		_ = n1.Run(ctx)
	}()
	go func() {
		defer wg.Done()
		_ = n2.Run(ctx)
	}()
	defer func() {
		cancel()
		wg.Wait()
	}()

	heartbeat := &raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(1)),
		To:   new(uint64(2)),
		Term: new(uint64(1)),
	}

	// Wait until n2 is accepting Step calls.
	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		if err := net.Send(context.Background(), heartbeat); !errors.Is(err, raft.ErrNodeStopped) {
			break
		}
		time.Sleep(5 * time.Millisecond)
	}

	// Cancelled context fails before delivery.
	cancelledCtx, cancelReq := context.WithCancel(context.Background())
	cancelReq()
	if err := net.Send(cancelledCtx, heartbeat); !errors.Is(err, context.Canceled) {
		t.Errorf("Send(cancelled) err = %v, want context.Canceled", err)
	}

	// DropRate(1.0) drops all packets; clamping handles out-of-range values.
	net.DropRate(2.0)
	if err := net.Send(context.Background(), heartbeat); !errors.Is(err, raft.ErrPacketDropped) {
		t.Errorf("Send(drop=1) err = %v, want ErrPacketDropped", err)
	}
	net.DropRate(-1.0)
	if err := net.Send(context.Background(), heartbeat); err != nil {
		t.Errorf("Send(drop=0) err = %v, want nil", err)
	}

	// Partition blocks bidirectional traffic; Heal restores it.
	net.Partition([]raft.NodeID{1}, []raft.NodeID{2})
	if err := net.Send(context.Background(), heartbeat); !errors.Is(err, raft.ErrPeerUnreachable) {
		t.Errorf("Send(partitioned) err = %v, want ErrPeerUnreachable", err)
	}
	net.Heal(1)
	if err := net.Send(context.Background(), heartbeat); err != nil {
		t.Errorf("Send(healed) err = %v, want nil", err)
	}

	// Isolate and Unregister block delivery.
	net.Isolate(2)
	if err := net.Send(context.Background(), heartbeat); !errors.Is(err, raft.ErrPeerUnreachable) {
		t.Errorf("Send(isolated) err = %v, want ErrPeerUnreachable", err)
	}
	net.HealAll()
	net.Unregister(2)
	if err := net.Send(context.Background(), heartbeat); !errors.Is(err, raft.ErrPeerUnreachable) {
		t.Errorf("Send(unregistered) err = %v, want ErrPeerUnreachable", err)
	}
}

type failingAppliedStorage struct {
	raft.AppliedIndexStorage
	failOnIndex uint64
	err         error
}

func (f *failingAppliedStorage) SaveLastApplied(index uint64) error {
	if index >= f.failOnIndex {
		return f.err
	}
	return f.AppliedIndexStorage.SaveLastApplied(index)
}

func TestRaftStoreCrashRecoveryNoDoubleApply(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	dbPath := filepath.Join(dir, "coord.db")
	walPath := filepath.Join(dir, "raft.db")

	signer, err := keytable.GenerateSignerV1("crash-recovery-test")
	if err != nil {
		t.Fatalf("GenerateSignerV1(): %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier(): %v", err)
	}

	baseNow := time.Unix(1_750_000_000, 0).UTC()
	applyClock := raft.NewApplyClock(func() time.Time { return baseNow })

	wal1, err := raft.NewSQLiteWAL(walPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL(1): %v", err)
	}
	sqlStore1, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, applyClock.Now)
	if err != nil {
		_ = wal1.Close()
		t.Fatalf("NewSQLiteStore(1): %v", err)
	}
	net1 := raft.NewNetwork()
	rs1, err := raft.NewRaftStore(raft.RaftStoreConfig{
		NodeConfig: raft.Config{
			ID:           1,
			Peers:        []raft.NodeID{1},
			Transport:    net1,
			Storage:      wal1,
			TickInterval: testTickInterval,
		},
		Backing:    sqlStore1,
		ApplyClock: applyClock,
	})
	if err != nil {
		_ = sqlStore1.Close()
		_ = wal1.Close()
		t.Fatalf("NewRaftStore(1): %v", err)
	}
	net1.Register(rs1.Node())

	ctx1, cancel1 := context.WithCancel(context.Background())
	done1 := make(chan error, 1)
	go func() { done1 <- rs1.Run(ctx1) }()

	deadline := time.Now().Add(testWaitTimeout)
	for time.Now().Before(deadline) && rs1.Node().Status().Role != raft.RoleLeader {
		time.Sleep(10 * time.Millisecond)
	}
	if rs1.Node().Status().Role != raft.RoleLeader {
		cancel1()
		<-done1
		t.Fatal("initial single-node RaftStore did not become leader")
	}

	var key1 [32]byte
	key1[0] = 0x41
	if _, err := rs1.EnrollNode(1, key1, keytable.IPv4(10, 253, 1, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1): %v", err)
	}
	alloc1, _, err := rs1.AllocateNextClientIP(1, 16)
	if err != nil {
		t.Fatalf("AllocateNextClientIP(1): %v", err)
	}
	if alloc1.Address != keytable.IPv4(10, 128, 0, 1) {
		t.Fatalf("first alloc = %s, want 10.128.0.1", keytable.FormatIPv4(alloc1.Address))
	}
	committedIdx := rs1.Node().Status().CommitIndex

	cancel1()
	<-done1
	if err := rs1.Close(); err != nil {
		t.Fatalf("rs1.Close(): %v", err)
	}

	// Simulate a crash between SQLiteStore commit (coord.db) and
	// SQLiteWAL.SaveLastApplied (raft.db) by rewinding raft.db last_applied to 0.
	if err := wal1.SaveLastApplied(0); err != nil {
		t.Fatalf("wal1.SaveLastApplied(0): %v", err)
	}
	if err := wal1.Close(); err != nil {
		t.Fatalf("wal1.Close(): %v", err)
	}

	// Restart from the same coord.db and rewound raft.db.
	wal2, err := raft.NewSQLiteWAL(walPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL(2): %v", err)
	}
	t.Cleanup(func() { _ = wal2.Close() })
	sqlStore2, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, applyClock.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(2): %v", err)
	}
	net2 := raft.NewNetwork()
	rs2, err := raft.NewRaftStore(raft.RaftStoreConfig{
		NodeConfig: raft.Config{
			ID:           1,
			Peers:        []raft.NodeID{1},
			Transport:    net2,
			Storage:      wal2,
			TickInterval: testTickInterval,
		},
		Backing:    sqlStore2,
		ApplyClock: applyClock,
	})
	if err != nil {
		_ = sqlStore2.Close()
		t.Fatalf("NewRaftStore(2): %v", err)
	}
	t.Cleanup(func() { _ = rs2.Close() })
	net2.Register(rs2.Node())

	ctx2, cancel2 := context.WithCancel(context.Background())
	done2 := make(chan error, 1)
	go func() { done2 <- rs2.Run(ctx2) }()
	defer func() {
		cancel2()
		<-done2
	}()

	deadline = time.Now().Add(testWaitTimeout)
	for time.Now().Before(deadline) {
		st := rs2.Node().Status()
		if st.Role == raft.RoleLeader && st.LastApplied >= committedIdx {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if st := rs2.Node().Status(); st.Role != raft.RoleLeader || st.LastApplied < committedIdx {
		t.Fatalf("restarted RaftStore status = %+v, want leader with LastApplied >= %d", st, committedIdx)
	}

	// Must NOT have double-applied AllocateNextClientIP or double-bumped epoch.
	allocs, err := rs2.ListAllocations(1)
	if err != nil {
		t.Fatalf("ListAllocations(1): %v", err)
	}
	if len(allocs) != 1 || allocs[0].Address != keytable.IPv4(10, 128, 0, 1) {
		t.Fatalf("allocations after crash replay = %+v, want single allocation [10.128.0.1]", allocs)
	}
	kt, err := verifier.VerifySignedKeyTable(rs2.Latest(), baseNow, 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(after restart): %v", err)
	}
	if kt.Epoch != 2 {
		t.Fatalf("epoch after crash replay = %d, want 2 (no double-bump)", kt.Epoch)
	}

	// Next allocation after restart advances cleanly to 10.128.0.2 and epoch 3.
	alloc2, _, err := rs2.AllocateNextClientIP(1, 16)
	if err != nil {
		t.Fatalf("post-restart AllocateNextClientIP(1): %v", err)
	}
	if alloc2.Address != keytable.IPv4(10, 128, 0, 2) {
		t.Fatalf("post-restart alloc = %s, want 10.128.0.2", keytable.FormatIPv4(alloc2.Address))
	}
	kt3, err := verifier.VerifySignedKeyTable(rs2.Latest(), baseNow, 2)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(epoch 3): %v", err)
	}
	if kt3.Epoch != 3 {
		t.Fatalf("epoch after post-restart alloc = %d, want 3", kt3.Epoch)
	}

	// Also confirm SaveLastApplied failure halts RaftStore without advancing Node.LastApplied.
	failDir := t.TempDir()
	failWAL, err := raft.NewSQLiteWAL(filepath.Join(failDir, "fail-wal.db"))
	if err != nil {
		t.Fatalf("NewSQLiteWAL(fail): %v", err)
	}
	t.Cleanup(func() { _ = failWAL.Close() })
	failSQL, err := store.NewSQLiteStore(filepath.Join(failDir, "fail-coord.db"), signer, 24*time.Hour, applyClock.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(fail): %v", err)
	}
	t.Cleanup(func() { _ = failSQL.Close() })

	saveErr := errors.New("injected WAL last_applied write failure")
	failNet := raft.NewNetwork()
	failRS, err := raft.NewRaftStore(raft.RaftStoreConfig{
		NodeConfig: raft.Config{
			ID:           1,
			Peers:        []raft.NodeID{1},
			Transport:    failNet,
			Storage:      failWAL,
			TickInterval: testTickInterval,
		},
		Backing:        failSQL,
		AppliedStorage: &failingAppliedStorage{AppliedIndexStorage: failWAL, failOnIndex: 1, err: saveErr},
		ApplyClock:     applyClock,
	})
	if err != nil {
		t.Fatalf("NewRaftStore(fail): %v", err)
	}
	failNet.Register(failRS.Node())

	fCtx, fCancel := context.WithCancel(context.Background())
	defer fCancel()
	fDone := make(chan error, 1)
	go func() { fDone <- failRS.Run(fCtx) }()

	deadline = time.Now().Add(testWaitTimeout)
	for time.Now().Before(deadline) {
		st := failRS.Node().Status()
		if st.Role == raft.RoleLeader && st.LastApplied >= 1 {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	beforeApplied := failRS.Node().Status().LastApplied
	if beforeApplied < 1 {
		t.Fatalf("failRS did not apply initial leader no-op entry, status = %+v", failRS.Node().Status())
	}
	if _, err := failRS.RefreshLease(); !errors.Is(err, saveErr) {
		t.Fatalf("RefreshLease() with failing SaveLastApplied err = %v, want %v", err, saveErr)
	}
	select {
	case runErr := <-fDone:
		if !errors.Is(runErr, saveErr) {
			t.Fatalf("failRS.Run() err = %v, want %v", runErr, saveErr)
		}
	case <-time.After(testWaitTimeout):
		t.Fatal("failRS.Run() did not halt after SaveLastApplied failure")
	}
	if st := failRS.Node().Status(); st.LastApplied != beforeApplied || st.LastApplied >= st.CommitIndex {
		t.Errorf("failRS status after SaveLastApplied error = %+v, want LastApplied=%d < CommitIndex", st, beforeApplied)
	}
}

func TestHandleReadyFatalApplyErrorHaltsWithoutAdvancing(t *testing.T) {
	t.Parallel()

	t.Run("follower_halts_without_advancing", func(t *testing.T) {
		t.Parallel()

		peers := []raft.NodeID{1, 2, 3}
		net := raft.NewNetwork()
		fatalErr := errors.New("fatal follower state machine persistence error")

		var failNode atomic.Uint64
		nodes := make(map[raft.NodeID]*raft.Node, len(peers))
		cancels := make(map[raft.NodeID]context.CancelFunc, len(peers))
		dones := make(map[raft.NodeID]chan error, len(peers))

		for _, id := range peers {
			nodeID := id
			n, err := raft.New(raft.Config{
				ID:           nodeID,
				Peers:        peers,
				Transport:    net,
				TickInterval: testTickInterval,
				RPCTimeout:   testRPCTimeout,
				Apply: func(e raft.LogEntry) error {
					if failNode.Load() == uint64(nodeID) && string(e.Command) == "poison" {
						return fatalErr
					}
					return nil
				},
			})
			if err != nil {
				t.Fatalf("raft.New(%d): %v", nodeID, err)
			}
			net.Register(n)
			nodes[nodeID] = n
			ctx, cancel := context.WithCancel(context.Background())
			done := make(chan error, 1)
			cancels[nodeID] = cancel
			dones[nodeID] = done
			go func() { done <- n.Run(ctx) }()
		}
		t.Cleanup(func() {
			for _, id := range peers {
				cancels[id]()
				<-dones[id]
			}
		})

		// Elect leader and commit a baseline entry across all 3 nodes.
		var leaderID raft.NodeID
		deadline := time.Now().Add(testWaitTimeout)
		for time.Now().Before(deadline) && leaderID == 0 {
			for _, id := range peers {
				if nodes[id].Status().Role == raft.RoleLeader {
					leaderID = id
					break
				}
			}
			time.Sleep(10 * time.Millisecond)
		}
		if leaderID == 0 {
			t.Fatal("no leader elected")
		}

		ctx1, cancel1 := context.WithTimeout(context.Background(), testWaitTimeout)
		baseEntry, err := nodes[leaderID].Propose(ctx1, []byte("ok-1"))
		cancel1()
		if err != nil {
			t.Fatalf("Propose(ok-1): %v", err)
		}

		var followerID raft.NodeID
		for _, id := range peers {
			if id != leaderID {
				followerID = id
				break
			}
		}

		deadline = time.Now().Add(testWaitTimeout)
		for time.Now().Before(deadline) && nodes[followerID].Status().LastApplied < baseEntry.Index {
			time.Sleep(10 * time.Millisecond)
		}
		if got := nodes[followerID].Status().LastApplied; got != baseEntry.Index {
			t.Fatalf("follower %d LastApplied = %d, want %d", followerID, got, baseEntry.Index)
		}

		// Arm fatal Apply error on the follower and commit "poison" on the leader.
		failNode.Store(uint64(followerID))
		ctx2, cancel2 := context.WithTimeout(context.Background(), testWaitTimeout)
		poisonEntry, err := nodes[leaderID].Propose(ctx2, []byte("poison"))
		cancel2()
		if err != nil {
			t.Fatalf("Propose(poison): %v", err)
		}
		if poisonEntry.Index <= baseEntry.Index {
			t.Fatalf("poisonEntry.Index = %d, want > %d", poisonEntry.Index, baseEntry.Index)
		}

		// Follower's Run loop MUST halt with fatalErr and NOT advance LastApplied.
		select {
		case runErr := <-dones[followerID]:
			if !errors.Is(runErr, fatalErr) {
				t.Fatalf("follower %d Run() err = %v, want %v", followerID, runErr, fatalErr)
			}
			// Replace done channel with already-closed channel so Cleanup doesn't block.
			closed := make(chan error, 1)
			closed <- runErr
			dones[followerID] = closed
		case <-time.After(testWaitTimeout):
			t.Fatalf("follower %d Run() did not halt on fatal Apply error", followerID)
		}

		if got := nodes[followerID].Status().LastApplied; got != baseEntry.Index {
			t.Errorf("follower %d LastApplied = %d after fatal Apply error at index %d, want unchanged %d",
				followerID, got, poisonEntry.Index, baseEntry.Index)
		}
	})

	t.Run("leader_halts_without_advancing", func(t *testing.T) {
		t.Parallel()

		fatalErr := errors.New("fatal leader apply error")
		net := raft.NewNetwork()
		node, err := raft.New(raft.Config{
			ID:           1,
			Peers:        []raft.NodeID{1},
			Transport:    net,
			TickInterval: testTickInterval,
			Apply: func(e raft.LogEntry) error {
				if string(e.Command) == "fatal" {
					return fatalErr
				}
				return nil
			},
		})
		if err != nil {
			t.Fatalf("raft.New(): %v", err)
		}
		net.Register(node)

		ctx, cancel := context.WithCancel(context.Background())
		defer cancel()
		done := make(chan error, 1)
		go func() { done <- node.Run(ctx) }()

		deadline := time.Now().Add(testWaitTimeout)
		for time.Now().Before(deadline) && node.Status().Role != raft.RoleLeader {
			time.Sleep(10 * time.Millisecond)
		}
		if node.Status().Role != raft.RoleLeader {
			t.Fatal("single node did not become leader")
		}

		okEntry, err := node.Propose(context.Background(), []byte("ok"))
		if err != nil {
			t.Fatalf("Propose(ok): %v", err)
		}
		if _, err := node.Propose(context.Background(), []byte("fatal")); !errors.Is(err, fatalErr) {
			t.Fatalf("Propose(fatal) err = %v, want %v", err, fatalErr)
		}

		select {
		case runErr := <-done:
			if !errors.Is(runErr, fatalErr) {
				t.Fatalf("leader Run() err = %v, want %v", runErr, fatalErr)
			}
		case <-time.After(testWaitTimeout):
			t.Fatal("leader Run() did not halt on fatal Apply error")
		}

		if got := node.Status().LastApplied; got != okEntry.Index {
			t.Errorf("leader LastApplied = %d after fatal Apply error, want unchanged %d", got, okEntry.Index)
		}
	})
}

func makeLegacyV1Frame(originID raft.NodeID, proposalID uint64, cmd []byte) []byte {
	buf := make([]byte, 19+len(cmd))
	buf[0] = 0x52 // 'R'
	buf[1] = 0x43 // 'C'
	buf[2] = 0x01 // v1
	binary.BigEndian.PutUint64(buf[3:11], uint64(originID))
	binary.BigEndian.PutUint64(buf[11:19], proposalID)
	copy(buf[19:], cmd)
	return buf
}

type gatingStore struct {
	store.Store
	gateEntered chan struct{}
	releaseGate chan struct{}
	gateOnce    sync.Once
}

func (g *gatingStore) RefreshLease() (*rcnpb.SignedKeyTable, error) {
	g.gateOnce.Do(func() {
		close(g.gateEntered)
		<-g.releaseGate
	})
	return g.Store.RefreshLease()
}

func TestPostRestartWaiterDoesNotCollideWithPreCrashWALSeq1(t *testing.T) {
	t.Parallel()

	t.Run("raft_node_proposal_id_1", func(t *testing.T) {
		t.Parallel()

		walPath := filepath.Join(t.TempDir(), "node-wal.db")
		wal, err := raft.NewSQLiteWAL(walPath)
		if err != nil {
			t.Fatalf("NewSQLiteWAL(): %v", err)
		}
		t.Cleanup(func() { _ = wal.Close() })

		// Pre-populate WAL with term-1 entries (Commit=0 so they commit right after
		// leader election in term 2): index 1 is a gate, index 2 is a pre-crash
		// proposal from originID=1 with legacy proposalID=1.
		hs := &raftpb.HardState{
			Term:   new(uint64(1)),
			Vote:   new(uint64(1)),
			Commit: new(uint64(0)),
		}
		entries := []*raftpb.Entry{
			{Term: new(uint64(1)), Index: new(uint64(1)), Type: raftpb.EntryNormal.Enum(), Data: []byte("gate")},
			{Term: new(uint64(1)), Index: new(uint64(2)), Type: raftpb.EntryNormal.Enum(), Data: makeLegacyV1Frame(1, 1, []byte("pre-crash-seq-1"))},
		}
		if err := wal.Save(hs, entries, nil); err != nil {
			t.Fatalf("wal.Save(): %v", err)
		}

		gateEntered := make(chan struct{})
		releaseGate := make(chan struct{})
		var gateOnce sync.Once

		net := raft.NewNetwork()
		node, err := raft.New(raft.Config{
			ID:           1,
			Peers:        []raft.NodeID{1},
			Transport:    net,
			Storage:      wal,
			TickInterval: testTickInterval,
			Apply: func(e raft.LogEntry) error {
				if string(e.Command) == "gate" {
					gateOnce.Do(func() {
						close(gateEntered)
						<-releaseGate
					})
				}
				return nil
			},
		})
		if err != nil {
			t.Fatalf("raft.New(): %v", err)
		}
		net.Register(node)

		ctx, cancel := context.WithCancel(context.Background())
		done := make(chan error, 1)
		go func() { done <- node.Run(ctx) }()
		defer func() {
			cancel()
			<-done
		}()

		select {
		case <-gateEntered:
		case <-time.After(testWaitTimeout):
			t.Fatal("timed out waiting for gate entry apply")
		}

		// Submit post-restart proposal #1 while pre-crash proposal #1 (index 2)
		// is queued next in the same Ready batch.
		type res struct {
			entry raft.LogEntry
			err   error
		}
		propCh := make(chan res, 1)
		go func() {
			e, pErr := node.Propose(context.Background(), []byte("post-restart-seq-1"))
			propCh <- res{entry: e, err: pErr}
		}()

		// Give Propose a brief window to register waiters[1] before releasing the gate.
		time.Sleep(25 * time.Millisecond)
		close(releaseGate)

		select {
		case r := <-propCh:
			if r.err != nil {
				t.Fatalf("post-restart Propose() err = %v", r.err)
			}
			if string(r.entry.Command) != "post-restart-seq-1" {
				t.Fatalf("post-restart Propose() resolved by %q (index %d), want %q",
					r.entry.Command, r.entry.Index, "post-restart-seq-1")
			}
			if r.entry.Index <= 2 {
				t.Fatalf("post-restart Propose() index = %d, want > 2", r.entry.Index)
			}
		case <-time.After(testWaitTimeout):
			t.Fatal("timed out waiting for post-restart Propose()")
		}
	})

	t.Run("raft_store_command_seq_1", func(t *testing.T) {
		t.Parallel()

		walPath := filepath.Join(t.TempDir(), "store-wal.db")
		wal, err := raft.NewSQLiteWAL(walPath)
		if err != nil {
			t.Fatalf("NewSQLiteWAL(): %v", err)
		}
		t.Cleanup(func() { _ = wal.Close() })

		signer, err := keytable.GenerateSignerV1("seq-collision-test")
		if err != nil {
			t.Fatalf("GenerateSignerV1(): %v", err)
		}
		memStore, err := store.NewMemoryStore(signer, time.Hour, time.Now)
		if err != nil {
			t.Fatalf("NewMemoryStore(): %v", err)
		}
		t.Cleanup(func() { _ = memStore.Close() })

		var key101, key202 [32]byte
		key101[0] = 0x11
		key202[0] = 0x22

		gateCmd, err := json.Marshal(map[string]any{
			"kind":            "refresh_lease",
			"origin_node_id":  1,
			"command_seq":     99,
			"applied_at_unix": time.Now().Unix(),
		})
		if err != nil {
			t.Fatalf("json.Marshal(gate): %v", err)
		}
		preCrashCmd, err := json.Marshal(map[string]any{
			"kind":            "enroll_node",
			"origin_node_id":  1,
			"command_seq":     1,
			"applied_at_unix": time.Now().Unix(),
			"node_id":         101,
			"wg_pub_key":      key101[:],
			"mgmt_ip":         keytable.IPv4(10, 253, 8, 1),
			"relay_region":    "us-east",
		})
		if err != nil {
			t.Fatalf("json.Marshal(preCrash): %v", err)
		}

		hs := &raftpb.HardState{
			Term:   new(uint64(1)),
			Vote:   new(uint64(1)),
			Commit: new(uint64(0)),
		}
		entries := []*raftpb.Entry{
			{Term: new(uint64(1)), Index: new(uint64(1)), Type: raftpb.EntryNormal.Enum(), Data: gateCmd},
			{Term: new(uint64(1)), Index: new(uint64(2)), Type: raftpb.EntryNormal.Enum(), Data: makeLegacyV1Frame(1, 1, preCrashCmd)},
		}
		if err := wal.Save(hs, entries, nil); err != nil {
			t.Fatalf("wal.Save(): %v", err)
		}

		gs := &gatingStore{
			Store:       memStore,
			gateEntered: make(chan struct{}),
			releaseGate: make(chan struct{}),
		}
		net := raft.NewNetwork()
		rs, err := raft.NewRaftStore(raft.RaftStoreConfig{
			NodeConfig: raft.Config{
				ID:           1,
				Peers:        []raft.NodeID{1},
				Transport:    net,
				Storage:      wal,
				TickInterval: testTickInterval,
			},
			Backing:        gs,
			ProposeTimeout: testWaitTimeout,
		})
		if err != nil {
			t.Fatalf("NewRaftStore(): %v", err)
		}
		net.Register(rs.Node())

		ctx, cancel := context.WithCancel(context.Background())
		done := make(chan error, 1)
		go func() { done <- rs.Run(ctx) }()
		defer func() {
			cancel()
			<-done
		}()

		select {
		case <-gs.gateEntered:
		case <-time.After(testWaitTimeout):
			t.Fatal("timed out waiting for gate RefreshLease apply")
		}

		type enrollRes struct {
			skt *rcnpb.SignedKeyTable
			err error
		}
		resCh := make(chan enrollRes, 1)
		go func() {
			skt, eErr := rs.EnrollNode(202, key202, keytable.IPv4(10, 253, 8, 2), nil, "us-west")
			resCh <- enrollRes{skt: skt, err: eErr}
		}()

		time.Sleep(25 * time.Millisecond)
		close(gs.releaseGate)

		select {
		case r := <-resCh:
			if r.err != nil {
				t.Fatalf("post-restart EnrollNode(202) err = %v", r.err)
			}
			kt := &rcnpb.KeyTable{}
			if err := proto.Unmarshal(r.skt.CanonicalPayload, kt); err != nil {
				t.Fatalf("proto.Unmarshal(KeyTable): %v", err)
			}
			found202 := false
			for _, p := range kt.Peers {
				if p.NodeId == 202 {
					found202 = true
					break
				}
			}
			if !found202 {
				t.Fatalf("post-restart EnrollNode(202) resolved prematurely by pre-crash seq=1 entry; returned peers = %+v", kt.Peers)
			}
		case <-time.After(testWaitTimeout):
			t.Fatal("timed out waiting for post-restart EnrollNode(202)")
		}
	})
}

func issueTestClientCertWithURIs(t *testing.T, ca *auth.CA, cn string, uris []*url.URL) (tls.Certificate, *x509.Certificate) {
	t.Helper()
	key, err := ecdsa.GenerateKey(elliptic.P384(), cryptorand.Reader)
	if err != nil {
		t.Fatalf("ecdsa.GenerateKey(): %v", err)
	}
	now := time.Now().UTC()
	tmpl := &x509.Certificate{
		SerialNumber:          big.NewInt(time.Now().UnixNano()),
		Subject:               pkix.Name{CommonName: cn},
		NotBefore:             now.Add(-time.Minute),
		NotAfter:              now.Add(time.Hour),
		KeyUsage:              x509.KeyUsageDigitalSignature,
		ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageClientAuth},
		BasicConstraintsValid: true,
		URIs:                  uris,
	}
	der, err := x509.CreateCertificate(cryptorand.Reader, tmpl, ca.Cert, &key.PublicKey, ca.Key)
	if err != nil {
		t.Fatalf("x509.CreateCertificate(): %v", err)
	}
	leaf, err := x509.ParseCertificate(der)
	if err != nil {
		t.Fatalf("x509.ParseCertificate(): %v", err)
	}
	return tls.Certificate{
		Certificate: [][]byte{der},
		PrivateKey:  key,
		Leaf:        leaf,
	}, leaf
}

func TestHTTPTransportPeerCertVerification(t *testing.T) {
	t.Parallel()

	ca, err := auth.GenerateCA("raft-mtls-peer-ca", time.Hour)
	if err != nil {
		t.Fatalf("auth.GenerateCA(): %v", err)
	}
	srvCertPEM, srvKeyPEM, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.ParseIP("127.0.0.1")}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert(): %v", err)
	}
	srvCert, err := tls.X509KeyPair(srvCertPEM, srvKeyPEM)
	if err != nil {
		t.Fatalf("X509KeyPair(server): %v", err)
	}
	caPool := x509.NewCertPool()
	if !caPool.AppendCertsFromPEM(ca.CertPEM) {
		t.Fatal("AppendCertsFromPEM returned false")
	}

	coord2Cert, coord2Leaf := issueTestClientCertWithURIs(t, ca, "coord-2", []*url.URL{
		{Scheme: "spiffe", Host: "retrocomp.network", Path: "/coord/2"},
	})
	coord3Cert, _ := issueTestClientCertWithURIs(t, ca, "coord-3", []*url.URL{
		{Scheme: "spiffe", Host: "retrocomp.network", Path: "/coord/3"},
	})
	node2CertPEM, node2KeyPEM, err := ca.IssueNodeCert(2, time.Hour)
	if err != nil {
		t.Fatalf("IssueNodeCert(2): %v", err)
	}
	node2Cert, err := tls.X509KeyPair(node2CertPEM, node2KeyPEM)
	if err != nil {
		t.Fatalf("X509KeyPair(node2): %v", err)
	}

	// Start a real running Raft node 1 to accept valid Step messages.
	memNet := raft.NewNetwork()
	node1, err := raft.New(raft.Config{
		ID:           1,
		Peers:        []raft.NodeID{1, 2, 3},
		Transport:    memNet,
		TickInterval: 10 * time.Second,
	})
	if err != nil {
		t.Fatalf("raft.New(1): %v", err)
	}
	runCtx, cancelRun := context.WithCancel(context.Background())
	runDone := make(chan error, 1)
	go func() { runDone <- node1.Run(runCtx) }()
	t.Cleanup(func() {
		cancelRun()
		<-runDone
	})

	// Wait until node1 accepts Step calls.
	pingMsg := &raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(2)),
		To:   new(uint64(1)),
		Term: new(uint64(1)),
	}
	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		if err := node1.Step(context.Background(), pingMsg); !errors.Is(err, raft.ErrNodeStopped) {
			break
		}
		time.Sleep(5 * time.Millisecond)
	}

	tr, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: map[raft.NodeID]string{
			1: "https://127.0.0.1:9444",
			2: "https://127.0.0.1:9445",
			3: "https://127.0.0.1:9446",
		},
		RequirePeerCert: true,
	})
	if err != nil {
		t.Fatalf("NewHTTPTransport(): %v", err)
	}
	defer tr.Close()

	ts := httptest.NewUnstartedServer(tr.Handler(node1))
	ts.TLS = &tls.Config{
		MinVersion:   tls.VersionTLS13,
		Certificates: []tls.Certificate{srvCert},
		ClientCAs:    caPool,
		ClientAuth:   tls.RequireAndVerifyClientCert,
	}
	ts.StartTLS()
	t.Cleanup(ts.Close)

	msgFrom2, err := proto.Marshal(pingMsg)
	if err != nil {
		t.Fatalf("proto.Marshal(): %v", err)
	}

	postWithCert := func(cert tls.Certificate) int {
		t.Helper()
		client := &http.Client{
			Transport: &http.Transport{
				TLSClientConfig: &tls.Config{
					MinVersion:   tls.VersionTLS13,
					RootCAs:      caPool,
					Certificates: []tls.Certificate{cert},
				},
			},
			Timeout: 2 * time.Second,
		}
		defer client.CloseIdleConnections()
		resp, err := client.Post(ts.URL+raft.StepPath, "application/x-protobuf", bytes.NewReader(msgFrom2))
		if err != nil {
			t.Fatalf("POST %s: %v", raft.StepPath, err)
		}
		defer func() { _ = resp.Body.Close() }()
		return resp.StatusCode
	}

	// 1. Matching coordinator certificate spiffe://retrocomp.network/coord/2 -> 204.
	if code := postWithCert(coord2Cert); code != http.StatusNoContent {
		t.Errorf("valid coord-2 cert status = %d, want %d", code, http.StatusNoContent)
	}

	// 2. Endpoint certificate spiffe://retrocomp.network/node/2 -> 403 Forbidden.
	if code := postWithCert(node2Cert); code != http.StatusForbidden {
		t.Errorf("endpoint node-2 cert status = %d, want %d", code, http.StatusForbidden)
	}

	// 3. Mismatched coordinator cert spiffe://retrocomp.network/coord/3 claiming From=2 -> 403 Forbidden.
	if code := postWithCert(coord3Cert); code != http.StatusForbidden {
		t.Errorf("mismatched coord-3 cert for From=2 status = %d, want %d", code, http.StatusForbidden)
	}

	// 4. Missing client certificate over TLS when RequirePeerCert=true -> 403 Forbidden.
	reqNoCert := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(msgFrom2))
	reqNoCert.TLS = &tls.ConnectionState{Version: tls.VersionTLS13, HandshakeComplete: true}
	recNoCert := httptest.NewRecorder()
	tr.Handler(node1).ServeHTTP(recNoCert, reqNoCert)
	if recNoCert.Code != http.StatusForbidden {
		t.Errorf("missing peer cert status = %d, want %d", recNoCert.Code, http.StatusForbidden)
	}

	// 4b. Unverified PeerCertificates-only TLS state (empty VerifiedChains) -> 403 Forbidden.
	reqUnverified := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(msgFrom2))
	reqUnverified.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{coord2Leaf},
	}
	recUnverified := httptest.NewRecorder()
	tr.Handler(node1).ServeHTTP(recUnverified, reqUnverified)
	if recUnverified.Code != http.StatusForbidden {
		t.Errorf("unverified PeerCertificates-only status = %d, want %d", recUnverified.Code, http.StatusForbidden)
	}

	// 4c. Empty chain entry in VerifiedChains -> 403 Forbidden.
	reqEmptyChain := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(msgFrom2))
	reqEmptyChain.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{coord2Leaf},
		VerifiedChains:    [][]*x509.Certificate{{}},
	}
	recEmptyChain := httptest.NewRecorder()
	tr.Handler(node1).ServeHTTP(recEmptyChain, reqEmptyChain)
	if recEmptyChain.Code != http.StatusForbidden {
		t.Errorf("empty VerifiedChains[0] status = %d, want %d", recEmptyChain.Code, http.StatusForbidden)
	}

	// 4d. Even when RequirePeerCert=false, unverified PeerCertificates-only TLS state -> 403 Forbidden.
	optTR, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{})
	if err != nil {
		t.Fatalf("NewHTTPTransport(optional): %v", err)
	}
	defer optTR.Close()
	reqOptUnverified := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(msgFrom2))
	reqOptUnverified.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{coord2Leaf},
	}
	recOptUnverified := httptest.NewRecorder()
	optTR.Handler(node1).ServeHTTP(recOptUnverified, reqOptUnverified)
	if recOptUnverified.Code != http.StatusForbidden {
		t.Errorf("optional transport unverified PeerCertificates-only status = %d, want %d", recOptUnverified.Code, http.StatusForbidden)
	}

	// 4e. ClientTLS with only GetClientCertificate (empty Certificates, as
	// returned by hot-reloading auth.NewClientTLSConfig) implies
	// requirePeerCert=true, rejecting requests without a verified peer cert.
	getClientCertTR, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: map[raft.NodeID]string{
			1: "https://127.0.0.1:9444",
			2: "https://127.0.0.1:9445",
		},
		ClientTLS: &tls.Config{
			MinVersion: tls.VersionTLS13,
			GetClientCertificate: func(*tls.CertificateRequestInfo) (*tls.Certificate, error) {
				return &coord2Cert, nil
			},
		},
	})
	if err != nil {
		t.Fatalf("NewHTTPTransport(GetClientCertificate): %v", err)
	}
	defer getClientCertTR.Close()
	reqGetClientCertNoPeer := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(msgFrom2))
	reqGetClientCertNoPeer.TLS = &tls.ConnectionState{Version: tls.VersionTLS13, HandshakeComplete: true}
	recGetClientCertNoPeer := httptest.NewRecorder()
	getClientCertTR.Handler(node1).ServeHTTP(recGetClientCertNoPeer, reqGetClientCertNoPeer)
	if recGetClientCertNoPeer.Code != http.StatusForbidden {
		t.Errorf("GetClientCertificate-only ClientTLS missing peer cert status = %d, want %d", recGetClientCertNoPeer.Code, http.StatusForbidden)
	}

	// 5. Custom PeerCertVerifier callback overrides default verification.
	customCert, customLeaf := issueTestClientCertWithURIs(t, ca, "custom-peer", []*url.URL{
		{Scheme: "spiffe", Host: "custom.example", Path: "/raft/2"},
	})
	_ = customCert
	var allowCustom atomic.Bool
	allowCustom.Store(true)
	customTR, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: map[raft.NodeID]string{
			1: "https://127.0.0.1:9444",
			2: "https://127.0.0.1:9445",
			3: "https://127.0.0.1:9446",
		},
		PeerCertVerifier: func(cert *x509.Certificate, from raft.NodeID) error {
			if !allowCustom.Load() {
				return errors.New("custom verifier denied")
			}
			if cert.Subject.CommonName != "custom-peer" || from != 2 {
				return errors.New("unexpected cert or sender")
			}
			return nil
		},
	})
	if err != nil {
		t.Fatalf("NewHTTPTransport(custom): %v", err)
	}
	defer customTR.Close()

	reqCustomUnverified := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(msgFrom2))
	reqCustomUnverified.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{customLeaf},
	}
	recCustomUnverified := httptest.NewRecorder()
	customTR.Handler(node1).ServeHTTP(recCustomUnverified, reqCustomUnverified)
	if recCustomUnverified.Code != http.StatusForbidden {
		t.Errorf("custom verifier unverified PeerCertificates-only status = %d, want %d", recCustomUnverified.Code, http.StatusForbidden)
	}

	reqCustom := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(msgFrom2))
	reqCustom.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{customLeaf},
		VerifiedChains:    [][]*x509.Certificate{{customLeaf, ca.Cert}},
	}
	recAllow := httptest.NewRecorder()
	customTR.Handler(node1).ServeHTTP(recAllow, reqCustom)
	if recAllow.Code != http.StatusNoContent {
		t.Errorf("custom verifier allow status = %d, want %d", recAllow.Code, http.StatusNoContent)
	}

	allowCustom.Store(false)
	reqCustomDeny := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(msgFrom2))
	reqCustomDeny.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{customLeaf},
		VerifiedChains:    [][]*x509.Certificate{{customLeaf, ca.Cert}},
	}
	recDeny := httptest.NewRecorder()
	customTR.Handler(node1).ServeHTTP(recDeny, reqCustomDeny)
	if recDeny.Code != http.StatusForbidden {
		t.Errorf("custom verifier deny status = %d, want %d", recDeny.Code, http.StatusForbidden)
	}

	// 6. VerifyCoordPeerCert rejects non-canonical SPIFFE URIs and foreign domains.
	nonCanonicalURIs := []string{
		"spiffe://retrocomp.network/coord/2?foo=1",
		"spiffe://retrocomp.network/coord/2?",
		"spiffe://retrocomp.network/coord/2#frag",
		"spiffe://user@retrocomp.network/coord/2",
		"spiffe://retrocomp.network/coord/%32",
		"spiffe:retrocomp.network/coord/2",
		"spiffe://evil.example/coord/2",
	}
	for _, rawURI := range nonCanonicalURIs {
		u, parseErr := url.Parse(rawURI)
		if parseErr != nil {
			t.Fatalf("url.Parse(%q) error: %v", rawURI, parseErr)
		}
		_, leaf := issueTestClientCertWithURIs(t, ca, "bad-coord", []*url.URL{u})
		if err := raft.VerifyCoordPeerCert(leaf, 2); err == nil {
			t.Errorf("VerifyCoordPeerCert(%q) = nil error, want rejection", rawURI)
		}
	}

	// 7. Handler rejects endpoint /node/ cert BEFORE reading request body.
	node2Leaf, err := x509.ParseCertificate(node2Cert.Certificate[0])
	if err != nil {
		t.Fatalf("x509.ParseCertificate(node2): %v", err)
	}
	var bodyReadCalled atomic.Bool
	sentinelBody := &trackingReader{
		onRead: func() { bodyReadCalled.Store(true) },
	}
	reqEarlyReject := httptest.NewRequest(http.MethodPost, raft.StepPath, sentinelBody)
	reqEarlyReject.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{node2Leaf},
		VerifiedChains:    [][]*x509.Certificate{{node2Leaf, ca.Cert}},
	}
	recEarlyReject := httptest.NewRecorder()
	tr.Handler(node1).ServeHTTP(recEarlyReject, reqEarlyReject)
	if recEarlyReject.Code != http.StatusForbidden {
		t.Errorf("endpoint cert early reject status = %d, want %d", recEarlyReject.Code, http.StatusForbidden)
	}
	if bodyReadCalled.Load() {
		t.Error("Handler read request body before rejecting unauthorized endpoint certificate")
	}

	// 8. Handler rejects raftpb.MsgProp with 403 Forbidden and wrong To with 400 Bad Request.
	propMsgRaw, err := proto.Marshal(&raftpb.Message{
		Type: raftpb.MsgProp.Enum(),
		From: new(uint64(2)),
		To:   new(uint64(1)),
		Term: new(uint64(1)),
	})
	if err != nil {
		t.Fatalf("proto.Marshal(MsgProp): %v", err)
	}
	reqProp := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(propMsgRaw))
	reqProp.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{coord2Leaf},
		VerifiedChains:    [][]*x509.Certificate{{coord2Leaf, ca.Cert}},
	}
	recProp := httptest.NewRecorder()
	tr.Handler(node1).ServeHTTP(recProp, reqProp)
	if recProp.Code != http.StatusForbidden {
		t.Errorf("MsgProp status = %d, want %d", recProp.Code, http.StatusForbidden)
	}

	wrongToRaw, err := proto.Marshal(&raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(2)),
		To:   new(uint64(99)),
		Term: new(uint64(1)),
	})
	if err != nil {
		t.Fatalf("proto.Marshal(wrongTo): %v", err)
	}
	reqWrongTo := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(wrongToRaw))
	reqWrongTo.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{coord2Leaf},
		VerifiedChains:    [][]*x509.Certificate{{coord2Leaf, ca.Cert}},
	}
	recWrongTo := httptest.NewRecorder()
	tr.Handler(node1).ServeHTTP(recWrongTo, reqWrongTo)
	if recWrongTo.Code != http.StatusBadRequest {
		t.Errorf("mismatched To status = %d, want %d", recWrongTo.Code, http.StatusBadRequest)
	}

	// 9. Outbound HTTPTransport.Send does not follow 3xx redirects.
	var redirectTargetHits atomic.Int32
	redirectTarget := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
		redirectTargetHits.Add(1)
		w.WriteHeader(http.StatusNoContent)
	}))
	t.Cleanup(redirectTarget.Close)

	redirectPeer := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		http.Redirect(w, r, redirectTarget.URL+raft.StepPath, http.StatusTemporaryRedirect)
	}))
	t.Cleanup(redirectPeer.Close)

	redirTR, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: map[raft.NodeID]string{2: redirectPeer.URL},
	})
	if err != nil {
		t.Fatalf("NewHTTPTransport(redirect): %v", err)
	}
	defer redirTR.Close()

	if err := redirTR.Send(context.Background(), &raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(1)),
		To:   new(uint64(2)),
		Term: new(uint64(1)),
	}); err == nil {
		t.Error("Send() to 307 redirect peer succeeded, want error")
	}
	if hits := redirectTargetHits.Load(); hits != 0 {
		t.Errorf("redirect target received %d hits, want 0", hits)
	}

	// 10. Outbound VerifyServerCert enforces target spiffe://retrocomp.network/coord/<targetID>.
	issueCoordServerCert := func(uri *url.URL) tls.Certificate {
		t.Helper()
		key, keyErr := ecdsa.GenerateKey(elliptic.P384(), cryptorand.Reader)
		if keyErr != nil {
			t.Fatalf("ecdsa.GenerateKey(): %v", keyErr)
		}
		now := time.Now().UTC()
		tmpl := &x509.Certificate{
			SerialNumber:          big.NewInt(time.Now().UnixNano()),
			Subject:               pkix.Name{CommonName: "coord-server"},
			NotBefore:             now.Add(-time.Minute),
			NotAfter:              now.Add(time.Hour),
			KeyUsage:              x509.KeyUsageDigitalSignature,
			ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
			BasicConstraintsValid: true,
			IPAddresses:           []net.IP{net.ParseIP("127.0.0.1")},
			URIs:                  []*url.URL{uri},
		}
		der, certErr := x509.CreateCertificate(cryptorand.Reader, tmpl, ca.Cert, &key.PublicKey, ca.Key)
		if certErr != nil {
			t.Fatalf("x509.CreateCertificate(): %v", certErr)
		}
		leaf, parseErr := x509.ParseCertificate(der)
		if parseErr != nil {
			t.Fatalf("x509.ParseCertificate(): %v", parseErr)
		}
		return tls.Certificate{Certificate: [][]byte{der}, PrivateKey: key, Leaf: leaf}
	}

	coord2SrvCert := issueCoordServerCert(&url.URL{Scheme: "spiffe", Host: "retrocomp.network", Path: "/coord/2"})
	coord3SrvCert := issueCoordServerCert(&url.URL{Scheme: "spiffe", Host: "retrocomp.network", Path: "/coord/3"})

	startPeerHTTPS := func(cert tls.Certificate) *httptest.Server {
		t.Helper()
		s := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
			w.WriteHeader(http.StatusNoContent)
		}))
		s.TLS = &tls.Config{
			MinVersion:   tls.VersionTLS13,
			Certificates: []tls.Certificate{cert},
		}
		s.StartTLS()
		t.Cleanup(s.Close)
		return s
	}

	goodPeerSrv := startPeerHTTPS(coord2SrvCert)
	wrongPeerSrv := startPeerHTTPS(coord3SrvCert)

	outTR, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: map[raft.NodeID]string{
			2: goodPeerSrv.URL,
			4: wrongPeerSrv.URL,
		},
		ClientTLS: &tls.Config{
			MinVersion: tls.VersionTLS13,
			RootCAs:    caPool,
		},
		VerifyServerCert: raft.VerifyCoordPeerCert,
	})
	if err != nil {
		t.Fatalf("NewHTTPTransport(VerifyServerCert): %v", err)
	}
	defer outTR.Close()

	if err := outTR.Send(context.Background(), &raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(1)),
		To:   new(uint64(2)),
		Term: new(uint64(1)),
	}); err != nil {
		t.Errorf("Send(matching server cert coord/2) error = %v, want nil", err)
	}
	if err := outTR.Send(context.Background(), &raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(1)),
		To:   new(uint64(4)),
		Term: new(uint64(1)),
	}); err == nil {
		t.Error("Send(mismatched server cert coord/3 for peer 4) succeeded, want TLS verification error")
	}

	// 11. Handler rejects decommissioned/non-cluster /coord/<id> cert and self-spoofed From with 403 Forbidden.
	_, coord99Leaf := issueTestClientCertWithURIs(t, ca, "coord-99", []*url.URL{
		{Scheme: "spiffe", Host: "retrocomp.network", Path: "/coord/99"},
	})
	_, coord1Leaf := issueTestClientCertWithURIs(t, ca, "coord-1", []*url.URL{
		{Scheme: "spiffe", Host: "retrocomp.network", Path: "/coord/1"},
	})

	// 11a. Non-cluster /coord/99 cert rejected with 403 BEFORE reading request body.
	var nonClusterBodyRead atomic.Bool
	reqNonCluster := httptest.NewRequest(http.MethodPost, raft.StepPath, &trackingReader{
		onRead: func() { nonClusterBodyRead.Store(true) },
	})
	reqNonCluster.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{coord99Leaf},
		VerifiedChains:    [][]*x509.Certificate{{coord99Leaf, ca.Cert}},
	}
	recNonCluster := httptest.NewRecorder()
	tr.Handler(node1).ServeHTTP(recNonCluster, reqNonCluster)
	if recNonCluster.Code != http.StatusForbidden {
		t.Errorf("non-cluster coord-99 cert status = %d, want %d", recNonCluster.Code, http.StatusForbidden)
	}
	if nonClusterBodyRead.Load() {
		t.Error("Handler read request body before rejecting non-cluster coordinator certificate")
	}

	// 11b. Self /coord/1 cert rejected with 403 BEFORE reading request body.
	var selfBodyRead atomic.Bool
	reqSelfCert := httptest.NewRequest(http.MethodPost, raft.StepPath, &trackingReader{
		onRead: func() { selfBodyRead.Store(true) },
	})
	reqSelfCert.TLS = &tls.ConnectionState{
		Version:           tls.VersionTLS13,
		HandshakeComplete: true,
		PeerCertificates:  []*x509.Certificate{coord1Leaf},
		VerifiedChains:    [][]*x509.Certificate{{coord1Leaf, ca.Cert}},
	}
	recSelfCert := httptest.NewRecorder()
	tr.Handler(node1).ServeHTTP(recSelfCert, reqSelfCert)
	if recSelfCert.Code != http.StatusForbidden {
		t.Errorf("self coord-1 cert status = %d, want %d", recSelfCert.Code, http.StatusForbidden)
	}
	if selfBodyRead.Load() {
		t.Error("Handler read request body before rejecting self coordinator certificate")
	}

	// 11c. Non-TLS Handler also rejects non-cluster From=99 and self-spoofed From=1 with 403.
	plainTR, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: map[raft.NodeID]string{
			1: "http://127.0.0.1:9444",
			2: "http://127.0.0.1:9445",
		},
	})
	if err != nil {
		t.Fatalf("NewHTTPTransport(plain): %v", err)
	}
	defer plainTR.Close()

	for _, tc := range []struct {
		name string
		from uint64
	}{
		{name: "non_cluster_peer", from: 99},
		{name: "self_spoofed_from", from: 1},
	} {
		rawMsg, marshalErr := proto.Marshal(&raftpb.Message{
			Type: raftpb.MsgHeartbeat.Enum(),
			From: new(tc.from),
			To:   new(uint64(1)),
			Term: new(uint64(1)),
		})
		if marshalErr != nil {
			t.Fatalf("proto.Marshal(%s): %v", tc.name, marshalErr)
		}
		req := httptest.NewRequest(http.MethodPost, raft.StepPath, bytes.NewReader(rawMsg))
		rec := httptest.NewRecorder()
		plainTR.Handler(node1).ServeHTTP(rec, req)
		if rec.Code != http.StatusForbidden {
			t.Errorf("plaintext %s (From=%d) status = %d, want %d", tc.name, tc.from, rec.Code, http.StatusForbidden)
		}
	}

	// 12. NewHTTPTransport with VerifyServerCert != nil rejects http:// peer URLs
	// and builds per-peer TLS 1.3 VerifyConnection clients even when ClientTLS == nil.
	if _, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: map[raft.NodeID]string{
			2: "http://127.0.0.1:9445",
		},
		VerifyServerCert: raft.VerifyCoordPeerCert,
	}); err == nil {
		t.Error("NewHTTPTransport(VerifyServerCert != nil, http:// peer) = nil error, want error")
	}

	nilClientTLSTR, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: map[raft.NodeID]string{
			2: goodPeerSrv.URL,
		},
		VerifyServerCert: raft.VerifyCoordPeerCert,
	})
	if err != nil {
		t.Fatalf("NewHTTPTransport(VerifyServerCert != nil, ClientTLS == nil, https://) error: %v", err)
	}
	defer nilClientTLSTR.Close()
	if err := nilClientTLSTR.Send(context.Background(), &raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(1)),
		To:   new(uint64(2)),
		Term: new(uint64(1)),
	}); err == nil {
		t.Error("Send(VerifyServerCert != nil, ClientTLS == nil) to untrusted test CA succeeded, want TLS verification error")
	}
}

func TestRaftStoreTrySubscribeAndSubscribeInternal(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("raftstore-sub-test")
	if err != nil {
		t.Fatalf("GenerateSignerV1(): %v", err)
	}
	memStore, err := store.NewMemoryStore(signer, time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore(): %v", err)
	}
	t.Cleanup(func() { _ = memStore.Close() })
	memStore.SetMaxSubscribers(1)

	memNet := raft.NewNetwork()
	rs, err := raft.NewRaftStore(raft.RaftStoreConfig{
		NodeConfig: raft.Config{
			ID:           1,
			Peers:        []raft.NodeID{1},
			Transport:    memNet,
			TickInterval: testTickInterval,
		},
		Backing:        memStore,
		ProposeTimeout: testWaitTimeout,
	})
	if err != nil {
		t.Fatalf("NewRaftStore(): %v", err)
	}
	memNet.Register(rs.Node())

	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan error, 1)
	go func() { done <- rs.Run(ctx) }()
	t.Cleanup(func() {
		cancel()
		<-done
	})

	deadline := time.Now().Add(testWaitTimeout)
	for time.Now().Before(deadline) && rs.Node().Status().Role != raft.RoleLeader {
		time.Sleep(10 * time.Millisecond)
	}
	if rs.Node().Status().Role != raft.RoleLeader {
		t.Fatal("single-node RaftStore did not become leader")
	}

	// First public TrySubscribe succeeds; second hits ErrTooManySubscribers.
	pubCh, unsubPub, err := rs.TrySubscribe()
	if err != nil {
		t.Fatalf("RaftStore.TrySubscribe(1) error: %v", err)
	}
	defer unsubPub()
	if _, _, err := rs.TrySubscribe(); !errors.Is(err, store.ErrTooManySubscribers) {
		t.Fatalf("RaftStore.TrySubscribe(2) error = %v, want %v", err, store.ErrTooManySubscribers)
	}

	// SubscribeInternal still succeeds even while public cap is saturated and receives committed updates.
	intCh, unsubInt := rs.SubscribeInternal()
	defer unsubInt()

	if _, err := rs.RefreshLease(); err != nil {
		t.Fatalf("RaftStore.RefreshLease() error: %v", err)
	}

	select {
	case skt, ok := <-pubCh:
		if !ok || skt == nil {
			t.Fatal("public subscriber did not receive committed SignedKeyTable")
		}
	case <-time.After(testWaitTimeout):
		t.Fatal("timed out waiting for public subscriber update")
	}
	select {
	case skt, ok := <-intCh:
		if !ok || skt == nil {
			t.Fatal("internal subscriber did not receive committed SignedKeyTable")
		}
	case <-time.After(testWaitTimeout):
		t.Fatal("timed out waiting for internal subscriber update")
	}
}

type trackingReader struct {
	onRead func()
}

func (r *trackingReader) Read(_ []byte) (int, error) {
	if r.onRead != nil {
		r.onRead()
	}
	return 0, io.EOF
}

func TestRaftStoreInvalidWGKeyDoesNotCrashLoop(t *testing.T) {
	t.Parallel()

	makeValidKey := func(seed byte) [keytable.WGKeySize]byte {
		var k [keytable.WGKeySize]byte
		for i := range k {
			k[i] = seed + byte(i)
		}
		k[keytable.WGKeySize-1] &= 0x7f
		return k
	}

	var allZeroKey [keytable.WGKeySize]byte
	nonCanonicalBit255 := makeValidKey(5)
	nonCanonicalBit255[keytable.WGKeySize-1] |= 0x80
	nonCanonicalModP := [keytable.WGKeySize]byte{
		0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
	}

	for _, backend := range []string{"memory", "sqlite"} {
		t.Run(backend, func(t *testing.T) {
			t.Parallel()

			signer, err := keytable.GenerateSignerV1("raft-invalid-wg-test-" + backend)
			if err != nil {
				t.Fatalf("GenerateSignerV1(): %v", err)
			}

			applyClock := raft.NewApplyClock(time.Now)
			var (
				backing store.Store
				storage raft.Storage
			)
			if backend == "memory" {
				memSt, err := store.NewMemoryStore(signer, time.Hour, applyClock.Now)
				if err != nil {
					t.Fatalf("NewMemoryStore(): %v", err)
				}
				t.Cleanup(func() { _ = memSt.Close() })
				backing = memSt
			} else {
				dir := t.TempDir()
				sqlSt, err := store.NewSQLiteStore(filepath.Join(dir, "coord.db"), signer, time.Hour, applyClock.Now)
				if err != nil {
					t.Fatalf("NewSQLiteStore(): %v", err)
				}
				t.Cleanup(func() { _ = sqlSt.Close() })
				wal, err := raft.NewSQLiteWAL(filepath.Join(dir, "raft.wal"))
				if err != nil {
					t.Fatalf("NewSQLiteWAL(): %v", err)
				}
				t.Cleanup(func() { _ = wal.Close() })
				backing = sqlSt
				storage = wal
			}

			memNet := raft.NewNetwork()
			rs, err := raft.NewRaftStore(raft.RaftStoreConfig{
				NodeConfig: raft.Config{
					ID:           1,
					Peers:        []raft.NodeID{1},
					Transport:    memNet,
					Storage:      storage,
					TickInterval: testTickInterval,
				},
				Backing:        backing,
				ApplyClock:     applyClock,
				ProposeTimeout: testWaitTimeout,
			})
			if err != nil {
				t.Fatalf("NewRaftStore(): %v", err)
			}
			memNet.Register(rs.Node())

			ctx, cancel := context.WithCancel(context.Background())
			runErrCh := make(chan error, 1)
			go func() {
				runErrCh <- rs.Run(ctx)
			}()
			t.Cleanup(func() {
				cancel()
				if runErr := <-runErrCh; runErr != nil && !errors.Is(runErr, context.Canceled) {
					t.Errorf("RaftStore.Run() exited with unexpected error: %v", runErr)
				}
			})

			deadline := time.Now().Add(testWaitTimeout)
			for time.Now().Before(deadline) && rs.Node().Status().Role != raft.RoleLeader {
				time.Sleep(10 * time.Millisecond)
			}
			if rs.Node().Status().Role != raft.RoleLeader {
				t.Fatal("single-node RaftStore did not become leader")
			}

			// Seed a valid peer 1.
			key1 := makeValidKey(10)
			if _, err := rs.EnrollNode(1, key1, keytable.IPv4(10, 253, 30, 1), nil, "us-east"); err != nil {
				t.Fatalf("EnrollNode(1, valid) error: %v", err)
			}

			// Invalid RotateKey proposals must return keytable.ErrInvalidWGKey cleanly
			// without crashing or wedging RaftStore.applyEntry.
			for _, tc := range []struct {
				name string
				key  [keytable.WGKeySize]byte
			}{
				{name: "all_zero", key: allZeroKey},
				{name: "non_canonical_bit255", key: nonCanonicalBit255},
				{name: "non_canonical_mod_p", key: nonCanonicalModP},
			} {
				if _, err := rs.RotateKey(1, tc.key); !errors.Is(err, keytable.ErrInvalidWGKey) {
					t.Fatalf("RotateKey(%s) err = %v, want %v", tc.name, err, keytable.ErrInvalidWGKey)
				}
				if _, err := rs.EnrollNode(2, tc.key, keytable.IPv4(10, 253, 30, 2), nil, "us-west"); !errors.Is(err, keytable.ErrInvalidWGKey) {
					t.Fatalf("EnrollNode(%s) err = %v, want %v", tc.name, err, keytable.ErrInvalidWGKey)
				}
			}

			// RaftStore.Run must still be healthy and able to commit subsequent valid mutations.
			select {
			case err := <-runErrCh:
				t.Fatalf("RaftStore.Run() crashed after invalid WG key: %v", err)
			default:
			}

			key2 := makeValidKey(20)
			if _, err := rs.EnrollNode(2, key2, keytable.IPv4(10, 253, 30, 2), nil, "us-west"); err != nil {
				t.Fatalf("subsequent valid EnrollNode(2) error: %v", err)
			}
			key1Rotated := makeValidKey(30)
			if _, err := rs.RotateKey(1, key1Rotated); err != nil {
				t.Fatalf("subsequent valid RotateKey(1) error: %v", err)
			}

			peers, err := rs.ListPeers()
			if err != nil {
				t.Fatalf("ListPeers() error: %v", err)
			}
			if len(peers) != 2 {
				t.Fatalf("ListPeers() count = %d, want 2", len(peers))
			}
			if !bytes.Equal(peers[0].WgPublicKey, key1Rotated[:]) {
				t.Errorf("peer 1 wg_public_key was not rotated to valid key")
			}
			if !bytes.Equal(peers[1].WgPublicKey, key2[:]) {
				t.Errorf("peer 2 wg_public_key mismatch")
			}
		})
	}
}

func TestRaftStoreRejectsOversizedProposalBeforeLogAppend(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("coord-raft-proposal-size-test")
	if err != nil {
		t.Fatalf("GenerateSignerV1(): %v", err)
	}
	applyClock := raft.NewApplyClock(time.Now)
	backing, err := store.NewMemoryStore(signer, time.Hour, applyClock.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore(): %v", err)
	}
	t.Cleanup(func() { _ = backing.Close() })

	memNet := raft.NewNetwork()
	rs, err := raft.NewRaftStore(raft.RaftStoreConfig{
		NodeConfig: raft.Config{
			ID:           1,
			Peers:        []raft.NodeID{1},
			Transport:    memNet,
			TickInterval: testTickInterval,
		},
		Backing:        backing,
		ApplyClock:     applyClock,
		ProposeTimeout: testWaitTimeout,
	})
	if err != nil {
		t.Fatalf("NewRaftStore(): %v", err)
	}
	memNet.Register(rs.Node())

	ctx, cancel := context.WithCancel(context.Background())
	runErrCh := make(chan error, 1)
	go func() {
		runErrCh <- rs.Run(ctx)
	}()
	t.Cleanup(func() {
		cancel()
		if runErr := <-runErrCh; runErr != nil && !errors.Is(runErr, context.Canceled) {
			t.Errorf("RaftStore.Run() exited with unexpected error: %v", runErr)
		}
	})

	deadline := time.Now().Add(testWaitTimeout)
	for time.Now().Before(deadline) && rs.Node().Status().Role != raft.RoleLeader {
		time.Sleep(10 * time.Millisecond)
	}
	if rs.Node().Status().Role != raft.RoleLeader {
		t.Fatal("single-node RaftStore did not become leader")
	}

	var key1 [keytable.WGKeySize]byte
	for i := range key1 {
		key1[i] = byte(10 + i)
	}
	key1[keytable.WGKeySize-1] &= 0x7f
	if _, err := rs.EnrollNode(1, key1, keytable.IPv4(10, 253, 31, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

	statusBefore := rs.Node().Status()

	// Oversized ML-KEM key (~300 KiB raw -> ~400 KiB base64 JSON > 256 KiB ceiling).
	if _, err := rs.RegisterMLKEMKey(1, bytes.Repeat([]byte{0xab}, 300<<10)); !errors.Is(err, store.ErrInvalidInput) {
		t.Fatalf("RegisterMLKEMKey(oversized) err = %v, want %v", err, store.ErrInvalidInput)
	}

	// Oversized UpdateUnderlay host containing NUL bytes (~60 KiB -> ~360 KiB JSON \u0000 expansion > 256 KiB ceiling).
	if _, err := rs.UpdateUnderlay(1, []*rcnpb.UnderlayEndpoint{
		{Host: string(bytes.Repeat([]byte{0x00}, 60<<10)), Port: 51820},
	}); !errors.Is(err, store.ErrInvalidInput) {
		t.Fatalf("UpdateUnderlay(oversized) err = %v, want %v", err, store.ErrInvalidInput)
	}

	statusAfter := rs.Node().Status()
	if statusAfter.LogLen != statusBefore.LogLen || statusAfter.CommitIndex != statusBefore.CommitIndex {
		t.Fatalf("oversized proposals mutated Raft log: before=(logLen=%d commit=%d), after=(logLen=%d commit=%d)",
			statusBefore.LogLen, statusBefore.CommitIndex, statusAfter.LogLen, statusAfter.CommitIndex)
	}

	// Subsequent valid mutations must continue committing cleanly.
	if _, err := rs.UpdateUnderlay(1, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.10", Port: 51820}}); err != nil {
		t.Fatalf("valid UpdateUnderlay after oversized proposals failed: %v", err)
	}
}

func TestVerifyCoordPeerCert(t *testing.T) {
	t.Parallel()

	ca, err := auth.GenerateCA("verify-coord-peer-cert-ca", time.Hour)
	if err != nil {
		t.Fatalf("auth.GenerateCA(): %v", err)
	}

	mustParseURIs := func(t *testing.T, rawURIs []string) []*url.URL {
		t.Helper()
		out := make([]*url.URL, 0, len(rawURIs))
		for _, raw := range rawURIs {
			u, parseErr := url.Parse(raw)
			if parseErr != nil {
				t.Fatalf("url.Parse(%q) error: %v", raw, parseErr)
			}
			out = append(out, u)
		}
		return out
	}

	tests := []struct {
		name    string
		uris    []string
		from    raft.NodeID
		wantErr bool
	}{
		// Accepted numeric and StatefulSet pod-name SPIFFE URIs.
		{
			name: "numeric_1_for_node_1",
			uris: []string{"spiffe://retrocomp.network/coord/1"},
			from: 1,
		},
		{
			name: "numeric_max_uint64",
			uris: []string{"spiffe://retrocomp.network/coord/18446744073709551615"},
			from: raft.NodeID(math.MaxUint64),
		},
		{
			name: "pod_coord_0_for_node_1",
			uris: []string{"spiffe://retrocomp.network/coord/coord-0"},
			from: 1,
		},
		{
			name: "pod_coord_1_for_node_2",
			uris: []string{"spiffe://retrocomp.network/coord/coord-1"},
			from: 2,
		},
		{
			name: "pod_coord_2_for_node_3",
			uris: []string{"spiffe://retrocomp.network/coord/coord-2"},
			from: 3,
		},
		{
			name: "pod_max_minus_1_for_max_uint64",
			uris: []string{"spiffe://retrocomp.network/coord/coord-18446744073709551614"},
			from: raft.NodeID(math.MaxUint64),
		},
		{
			name: "pod_coord_0_with_non_spiffe_uri",
			uris: []string{
				"https://retrocomp.network/metadata",
				"spiffe://retrocomp.network/coord/coord-0",
			},
			from: 1,
		},

		// Mismatched node IDs.
		{
			name:    "mismatch_coord_0_for_node_2",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-0"},
			from:    2,
			wantErr: true,
		},
		{
			name:    "mismatch_coord_1_for_node_1",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-1"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "mismatch_coord_2_for_node_2",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-2"},
			from:    2,
			wantErr: true,
		},
		{
			name:    "zero_from_rejected",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-0"},
			from:    0,
			wantErr: true,
		},

		// Malformed, non-canonical, overflow, uppercase, and wrong-prefix paths.
		{
			name:    "numeric_zero",
			uris:    []string{"spiffe://retrocomp.network/coord/0"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "numeric_leading_zero",
			uris:    []string{"spiffe://retrocomp.network/coord/01"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_double_zero",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-00"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_leading_zero",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-01"},
			from:    2,
			wantErr: true,
		},
		{
			name:    "pod_negative_ordinal",
			uris:    []string{"spiffe://retrocomp.network/coord/coord--1"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_plus_sign_ordinal",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-+1"},
			from:    2,
			wantErr: true,
		},
		{
			name:    "pod_empty_ordinal",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_uint64_max_overflow",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-18446744073709551615"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_uint64_above_max",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-18446744073709551616"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_extra_path_segment",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-0/extra"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_uppercase_prefix",
			uris:    []string{"spiffe://retrocomp.network/coord/COORD-0"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_mixedcase_prefix",
			uris:    []string{"spiffe://retrocomp.network/coord/Coord-0"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_query_param",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-0?foo=1"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_empty_query",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-0?"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_fragment",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-0#frag"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_userinfo",
			uris:    []string{"spiffe://user@retrocomp.network/coord/coord-0"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_percent_encoded_path",
			uris:    []string{"spiffe://retrocomp.network/coord/coord-%30"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_opaque_uri",
			uris:    []string{"spiffe:retrocomp.network/coord/coord-0"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "pod_foreign_trust_domain",
			uris:    []string{"spiffe://evil.example/coord/coord-0"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "endpoint_node_uri",
			uris:    []string{"spiffe://retrocomp.network/node/1"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "unsupported_path_prefix",
			uris:    []string{"spiffe://retrocomp.network/other/coord-0"},
			from:    1,
			wantErr: true,
		},
		{
			name:    "missing_spiffe_uri",
			uris:    nil,
			from:    1,
			wantErr: true,
		},

		// Multiple coordinator SPIFFE URIs on the same certificate.
		{
			name: "duplicate_mixed_numeric_then_pod_same_id",
			uris: []string{
				"spiffe://retrocomp.network/coord/1",
				"spiffe://retrocomp.network/coord/coord-0",
			},
			from:    1,
			wantErr: true,
		},
		{
			name: "duplicate_mixed_pod_then_numeric_same_id",
			uris: []string{
				"spiffe://retrocomp.network/coord/coord-0",
				"spiffe://retrocomp.network/coord/1",
			},
			from:    1,
			wantErr: true,
		},
		{
			name: "duplicate_pod_same_id",
			uris: []string{
				"spiffe://retrocomp.network/coord/coord-0",
				"spiffe://retrocomp.network/coord/coord-0",
			},
			from:    1,
			wantErr: true,
		},
		{
			name: "duplicate_pod_different_ids",
			uris: []string{
				"spiffe://retrocomp.network/coord/coord-0",
				"spiffe://retrocomp.network/coord/coord-1",
			},
			from:    1,
			wantErr: true,
		},
		{
			name: "pod_plus_endpoint_node_uri",
			uris: []string{
				"spiffe://retrocomp.network/coord/coord-0",
				"spiffe://retrocomp.network/node/1",
			},
			from:    1,
			wantErr: true,
		},
		{
			name: "pod_plus_foreign_domain_uri",
			uris: []string{
				"spiffe://retrocomp.network/coord/coord-0",
				"spiffe://evil.example/coord/1",
			},
			from:    1,
			wantErr: true,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			_, leaf := issueTestClientCertWithURIs(t, ca, tt.name, mustParseURIs(t, tt.uris))
			err := raft.VerifyCoordPeerCert(leaf, tt.from)
			if (err != nil) != tt.wantErr {
				t.Errorf("VerifyCoordPeerCert(uris=%v, from=%d) err = %v, wantErr %v", tt.uris, tt.from, err, tt.wantErr)
			}
		})
	}

	t.Run("nil_certificate", func(t *testing.T) {
		t.Parallel()
		if err := raft.VerifyCoordPeerCert(nil, 1); err == nil {
			t.Error("VerifyCoordPeerCert(nil, 1) = nil, want error")
		}
	})

	t.Run("non_canonical_uppercase_scheme", func(t *testing.T) {
		t.Parallel()
		cert := &x509.Certificate{
			URIs: []*url.URL{
				{Scheme: "SPIFFE", Host: "retrocomp.network", Path: "/coord/coord-0"},
			},
		}
		if err := raft.VerifyCoordPeerCert(cert, 1); err == nil {
			t.Error("VerifyCoordPeerCert(SPIFFE://.../coord/coord-0, 1) = nil, want error")
		}
	})
}

func TestHTTPTransportCSISPIFFEMTLSRoundTrip(t *testing.T) {
	t.Parallel()

	ca, err := auth.GenerateCA("raft-csi-spiffe-mtls-ca", time.Hour)
	if err != nil {
		t.Fatalf("auth.GenerateCA(): %v", err)
	}
	caPool := x509.NewCertPool()
	if !caPool.AppendCertsFromPEM(ca.CertPEM) {
		t.Fatal("AppendCertsFromPEM returned false")
	}

	var serialSeq atomic.Int64
	issueCSIPeerCert := func(podName string) tls.Certificate {
		t.Helper()
		key, keyErr := ecdsa.GenerateKey(elliptic.P384(), cryptorand.Reader)
		if keyErr != nil {
			t.Fatalf("ecdsa.GenerateKey(%s): %v", podName, keyErr)
		}
		now := time.Now().UTC()
		tmpl := &x509.Certificate{
			SerialNumber:          big.NewInt(serialSeq.Add(1)),
			Subject:               pkix.Name{CommonName: podName},
			NotBefore:             now.Add(-time.Minute),
			NotAfter:              now.Add(time.Hour),
			KeyUsage:              x509.KeyUsageDigitalSignature,
			ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth, x509.ExtKeyUsageClientAuth},
			BasicConstraintsValid: true,
			IPAddresses:           []net.IP{net.ParseIP("127.0.0.1")},
			URIs: []*url.URL{
				{Scheme: "spiffe", Host: "retrocomp.network", Path: "/coord/" + podName},
			},
		}
		der, certErr := x509.CreateCertificate(cryptorand.Reader, tmpl, ca.Cert, &key.PublicKey, ca.Key)
		if certErr != nil {
			t.Fatalf("x509.CreateCertificate(%s): %v", podName, certErr)
		}
		leaf, parseErr := x509.ParseCertificate(der)
		if parseErr != nil {
			t.Fatalf("x509.ParseCertificate(%s): %v", podName, parseErr)
		}
		return tls.Certificate{
			Certificate: [][]byte{der},
			PrivateKey:  key,
			Leaf:        leaf,
		}
	}

	// StatefulSet pod ordinals map strictly to Raft NodeID = ordinal + 1:
	// coord-0 -> NodeID 1, coord-1 -> NodeID 2, coord-2 -> NodeID 3.
	coord0Cert := issueCSIPeerCert("coord-0")
	coord1Cert := issueCSIPeerCert("coord-1")
	coord2Cert := issueCSIPeerCert("coord-2")

	var handler1, handler2 atomic.Pointer[http.Handler]
	startMTLSServer := func(cert tls.Certificate, hp *atomic.Pointer[http.Handler]) *httptest.Server {
		t.Helper()
		s := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			h := hp.Load()
			if h == nil {
				http.Error(w, "handler not ready", http.StatusServiceUnavailable)
				return
			}
			(*h).ServeHTTP(w, r)
		}))
		s.TLS = &tls.Config{
			MinVersion:   tls.VersionTLS13,
			Certificates: []tls.Certificate{cert},
			ClientCAs:    caPool,
			ClientAuth:   tls.RequireAndVerifyClientCert,
		}
		s.StartTLS()
		t.Cleanup(s.Close)
		return s
	}

	srv1 := startMTLSServer(coord0Cert, &handler1)
	srv2 := startMTLSServer(coord1Cert, &handler2)

	peerAddrs := map[raft.NodeID]string{
		1: srv1.URL,
		2: srv2.URL,
	}

	tr1, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: peerAddrs,
		ClientTLS: &tls.Config{
			MinVersion:   tls.VersionTLS13,
			RootCAs:      caPool,
			Certificates: []tls.Certificate{coord0Cert},
		},
		Timeout:          time.Second,
		RequirePeerCert:  true,
		VerifyServerCert: raft.VerifyCoordPeerCert,
	})
	if err != nil {
		t.Fatalf("NewHTTPTransport(node 1): %v", err)
	}
	t.Cleanup(tr1.Close)

	tr2, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: peerAddrs,
		ClientTLS: &tls.Config{
			MinVersion:   tls.VersionTLS13,
			RootCAs:      caPool,
			Certificates: []tls.Certificate{coord1Cert},
		},
		Timeout:          time.Second,
		RequirePeerCert:  true,
		VerifyServerCert: raft.VerifyCoordPeerCert,
	})
	if err != nil {
		t.Fatalf("NewHTTPTransport(node 2): %v", err)
	}
	t.Cleanup(tr2.Close)

	peers := []raft.NodeID{1, 2}
	mon := newSafetyMonitor(peers)

	node1, err := raft.New(raft.Config{
		ID:            1,
		Peers:         peers,
		Transport:     tr1,
		Apply:         mon.applyFunc(1),
		TickInterval:  50 * time.Millisecond,
		ElectionTick:  10,
		HeartbeatTick: 1,
		RPCTimeout:    time.Second,
	})
	if err != nil {
		t.Fatalf("raft.New(1): %v", err)
	}
	node2, err := raft.New(raft.Config{
		ID:            2,
		Peers:         peers,
		Transport:     tr2,
		Apply:         mon.applyFunc(2),
		TickInterval:  50 * time.Millisecond,
		ElectionTick:  10,
		HeartbeatTick: 1,
		RPCTimeout:    time.Second,
	})
	if err != nil {
		t.Fatalf("raft.New(2): %v", err)
	}

	h1 := tr1.Handler(node1)
	h2 := tr2.Handler(node2)
	handler1.Store(&h1)
	handler2.Store(&h2)

	runCtx, cancelRun := context.WithCancel(context.Background())
	done1 := make(chan error, 1)
	done2 := make(chan error, 1)
	go func() { done1 <- node1.Run(runCtx) }()
	go func() { done2 <- node2.Run(runCtx) }()
	t.Cleanup(func() {
		cancelRun()
		<-done1
		<-done2
	})

	waitLeader := func(ctx context.Context) *raft.Node {
		t.Helper()
		for {
			if node1.Status().Role == raft.RoleLeader {
				return node1
			}
			if node2.Status().Role == raft.RoleLeader {
				return node2
			}
			select {
			case <-ctx.Done():
				t.Fatalf("2-node CSI mTLS cluster did not elect a leader: %v (node1=%+v node2=%+v)", ctx.Err(), node1.Status(), node2.Status())
			case <-time.After(10 * time.Millisecond):
			}
		}
	}

	// 1. Wait for live 2-node election over CSI mTLS (requires both directions to succeed).
	leader := waitLeader(t.Context())

	// 2. Propose and replicate an entry across both nodes over live mTLS,
	// retrying on transient leadership loss under heavy CPU contention.
	var entry raft.LogEntry
	for {
		propCtx, propCancel := context.WithTimeout(t.Context(), testWaitTimeout)
		var propErr error
		entry, propErr = leader.Propose(propCtx, []byte("csi-spiffe-mtls-cmd"))
		propCancel()
		if propErr == nil {
			break
		}
		if errors.Is(propErr, raft.ErrNotLeader) && t.Context().Err() == nil {
			leader = waitLeader(t.Context())
			continue
		}
		t.Fatalf("Propose(csi-spiffe-mtls-cmd) err = %v", propErr)
	}

	for node1.Status().LastApplied < entry.Index || node2.Status().LastApplied < entry.Index {
		select {
		case <-t.Context().Done():
			t.Fatalf("nodes did not apply index %d: %v (node1=%+v node2=%+v)", entry.Index, t.Context().Err(), node1.Status(), node2.Status())
		case <-time.After(10 * time.Millisecond):
		}
	}
	applied1 := mon.appliedSnapshot(1)
	applied2 := mon.appliedSnapshot(2)
	assertEntriesEqual(t, "node 2 applied vs node 1 applied", applied2, applied1)
	if len(applied1) == 0 {
		t.Fatalf("node 1 applied is empty, want entry %+v", entry)
	}
	assertEntriesEqual(t, "last applied entry", applied1[len(applied1)-1:], []raft.LogEntry{entry})

	// 3. Direct bidirectional HTTPTransport.Send round-trips both succeed.
	if err := tr1.Send(context.Background(), &raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(1)),
		To:   new(uint64(2)),
		Term: new(uint64(1)),
	}); err != nil {
		t.Errorf("tr1.Send(1 -> 2 with coord-0/coord-1) err = %v, want nil", err)
	}
	if err := tr2.Send(context.Background(), &raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(2)),
		To:   new(uint64(1)),
		Term: new(uint64(1)),
	}); err != nil {
		t.Errorf("tr2.Send(2 -> 1 with coord-1/coord-0) err = %v, want nil", err)
	}

	// 4. Inbound mismatch: coord-2 (NodeID 3, non-cluster peer) or coord-0 (self)
	// claiming From=2 against node 1 must be rejected with 403 Forbidden.
	msgFrom2Raw, err := proto.Marshal(&raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(2)),
		To:   new(uint64(1)),
		Term: new(uint64(1)),
	})
	if err != nil {
		t.Fatalf("proto.Marshal(From=2): %v", err)
	}
	for _, tc := range []struct {
		name string
		cert tls.Certificate
	}{
		{name: "coord_2_non_cluster_cert", cert: coord2Cert},
		{name: "coord_0_self_cert_spoofing_from_2", cert: coord0Cert},
	} {
		client := &http.Client{
			Transport: &http.Transport{
				TLSClientConfig: &tls.Config{
					MinVersion:   tls.VersionTLS13,
					RootCAs:      caPool,
					Certificates: []tls.Certificate{tc.cert},
				},
			},
			Timeout: time.Second,
		}
		resp, postErr := client.Post(srv1.URL+raft.StepPath, "application/x-protobuf", bytes.NewReader(msgFrom2Raw))
		client.CloseIdleConnections()
		if postErr != nil {
			t.Fatalf("%s POST err = %v", tc.name, postErr)
		}
		_ = resp.Body.Close() // Read-only response body cleanup.
		if resp.StatusCode != http.StatusForbidden {
			t.Errorf("%s status = %d, want %d", tc.name, resp.StatusCode, http.StatusForbidden)
		}
	}

	// 5. Outbound mismatch: server presenting coord-2 cert for target peer 2
	// must fail VerifyServerCert during TLS handshake.
	wrongSrv := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
		w.WriteHeader(http.StatusNoContent)
	}))
	wrongSrv.TLS = &tls.Config{
		MinVersion:   tls.VersionTLS13,
		Certificates: []tls.Certificate{coord2Cert},
	}
	wrongSrv.StartTLS()
	t.Cleanup(wrongSrv.Close)

	mismatchOutTR, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: map[raft.NodeID]string{2: wrongSrv.URL},
		ClientTLS: &tls.Config{
			MinVersion:   tls.VersionTLS13,
			RootCAs:      caPool,
			Certificates: []tls.Certificate{coord0Cert},
		},
		Timeout:          time.Second,
		VerifyServerCert: raft.VerifyCoordPeerCert,
	})
	if err != nil {
		t.Fatalf("NewHTTPTransport(mismatchOut): %v", err)
	}
	t.Cleanup(mismatchOutTR.Close)

	if err := mismatchOutTR.Send(context.Background(), &raftpb.Message{
		Type: raftpb.MsgHeartbeat.Enum(),
		From: new(uint64(1)),
		To:   new(uint64(2)),
		Term: new(uint64(1)),
	}); err == nil {
		t.Error("Send(target=2 to server presenting coord-2 cert) = nil, want TLS verification error")
	}
}

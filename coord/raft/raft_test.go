package raft_test

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"strconv"
	"sync"
	"testing"
	"time"

	"go.etcd.io/raft/v3/raftpb"

	"retrocomp.network/coord/raft"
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

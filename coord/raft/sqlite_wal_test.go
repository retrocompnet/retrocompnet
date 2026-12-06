package raft

import (
	"bytes"
	"context"
	"path/filepath"
	"testing"
	"time"

	"go.etcd.io/raft/v3/raftpb"
	"google.golang.org/protobuf/proto"
)

type captureTransport struct {
	ch chan *raftpb.Message
}

func newCaptureTransport() *captureTransport {
	return &captureTransport{ch: make(chan *raftpb.Message, 32)}
}

func (t *captureTransport) Send(ctx context.Context, msg *raftpb.Message) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	cloned := proto.Clone(msg).(*raftpb.Message)
	select {
	case t.ch <- cloned:
		return nil
	case <-ctx.Done():
		return ctx.Err()
	}
}

func (t *captureTransport) waitResp(tTB *testing.T, wantType raftpb.MessageType) *raftpb.Message {
	tTB.Helper()
	deadline := time.After(3 * time.Second)
	for {
		select {
		case msg := <-t.ch:
			if msg.GetType() == wantType {
				return msg
			}
		case <-deadline:
			tTB.Fatalf("timed out waiting for outbound %v", wantType)
			return nil
		}
	}
}

func TestSQLiteWALCrashRecoveryAndSingleVotePerTerm(t *testing.T) {
	t.Parallel()

	walPath := filepath.Join(t.TempDir(), "raft-wal.db")

	wal, err := NewSQLiteWAL(walPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL(%q) error = %v", walPath, err)
	}

	tr := newCaptureTransport()
	node, err := New(Config{
		ID:           1,
		Peers:        []NodeID{1, 2, 3},
		Transport:    tr,
		Storage:      wal,
		TickInterval: 10 * time.Second, // Prevent autonomous election ticks during deterministic step test.
	})
	if err != nil {
		_ = wal.Close()
		t.Fatalf("New() error = %v", err)
	}

	ctx1, cancel1 := context.WithCancel(context.Background())
	done1 := make(chan error, 1)
	go func() { done1 <- node.Run(ctx1) }()

	// Wait briefly until Run has initialized etcdNode.
	waitRunning := func(n *Node) {
		t.Helper()
		deadline := time.Now().Add(2 * time.Second)
		for time.Now().Before(deadline) {
			n.mu.Lock()
			ok := n.running && n.etcdNode != nil
			n.mu.Unlock()
			if ok {
				return
			}
			time.Sleep(5 * time.Millisecond)
		}
		t.Fatal("node did not start running within 2s")
	}
	waitRunning(node)

	// Replicate two entries in term 2 so the log is non-empty on disk.
	if err := node.Step(ctx1, &raftpb.Message{
		Type:    raftpb.MsgApp.Enum(),
		From:    new(uint64(2)),
		To:      new(uint64(1)),
		Term:    new(uint64(2)),
		Index:   new(uint64(0)),
		LogTerm: new(uint64(0)),
		Entries: []*raftpb.Entry{
			{Type: raftpb.EntryNormal.Enum(), Index: new(uint64(1)), Term: new(uint64(2)), Data: []byte("cmd-1")},
			{Type: raftpb.EntryNormal.Enum(), Index: new(uint64(2)), Term: new(uint64(2)), Data: []byte("cmd-2")},
		},
		Commit: new(uint64(1)),
	}); err != nil {
		cancel1()
		<-done1
		_ = wal.Close()
		t.Fatalf("Step(MsgApp) error = %v", err)
	}
	appResp := tr.waitResp(t, raftpb.MsgAppResp)
	if appResp.GetReject() || appResp.GetTerm() != 2 || appResp.GetIndex() != 2 {
		cancel1()
		<-done1
		_ = wal.Close()
		t.Fatalf("MsgAppResp = {Term:%d Index:%d Reject:%v}, want {Term:2 Index:2 Reject:false}",
			appResp.GetTerm(), appResp.GetIndex(), appResp.GetReject())
	}

	// Clear leader lease so CheckQuorum allows voting in Term 3 without waiting
	// out the 10-tick election timeout.
	if err := node.etcdNode.ForgetLeader(ctx1); err != nil {
		cancel1()
		<-done1
		_ = wal.Close()
		t.Fatalf("ForgetLeader() error = %v", err)
	}

	// Vote for candidate 2 in Term 3.
	if err := node.Step(ctx1, &raftpb.Message{
		Type:    raftpb.MsgVote.Enum(),
		From:    new(uint64(2)),
		To:      new(uint64(1)),
		Term:    new(uint64(3)),
		Index:   new(uint64(2)),
		LogTerm: new(uint64(2)),
	}); err != nil {
		cancel1()
		<-done1
		_ = wal.Close()
		t.Fatalf("Step(MsgVote term=3, cand=2) error = %v", err)
	}
	voteResp := tr.waitResp(t, raftpb.MsgVoteResp)
	if voteResp.GetReject() || voteResp.GetTerm() != 3 {
		cancel1()
		<-done1
		_ = wal.Close()
		t.Fatalf("MsgVoteResp(term=3, cand=2) = {Term:%d Reject:%v}, want {Term:3 Reject:false}",
			voteResp.GetTerm(), voteResp.GetReject())
	}

	// Simulate crash by stopping Node 1 and closing WAL.
	cancel1()
	<-done1
	if err := wal.Close(); err != nil {
		t.Fatalf("wal.Close() error = %v", err)
	}

	// Reopen WAL and verify durable disk state.
	reopenedWAL, err := NewSQLiteWAL(walPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL(reopen %q) error = %v", walPath, err)
	}
	t.Cleanup(func() {
		if closeErr := reopenedWAL.Close(); closeErr != nil {
			t.Errorf("reopenedWAL.Close() error = %v", closeErr)
		}
	})

	hs, loadedLog, _, err := reopenedWAL.Load()
	if err != nil {
		t.Fatalf("reopenedWAL.Load() error = %v", err)
	}
	if hs.GetTerm() != 3 || hs.GetVote() != 2 || hs.GetCommit() != 1 || len(loadedLog) != 2 {
		t.Fatalf("reopenedWAL.Load() = (term=%d, vote=%d, commit=%d, len=%d), want (3, 2, 1, 2)",
			hs.GetTerm(), hs.GetVote(), hs.GetCommit(), len(loadedLog))
	}
	if !bytes.Equal(loadedLog[0].GetData(), []byte("cmd-1")) || !bytes.Equal(loadedLog[1].GetData(), []byte("cmd-2")) {
		t.Fatalf("reopenedWAL.Load() data = [%q, %q], want [\"cmd-1\", \"cmd-2\"]",
			loadedLog[0].GetData(), loadedLog[1].GetData())
	}

	tr2 := newCaptureTransport()
	recovered, err := New(Config{
		ID:           1,
		Peers:        []NodeID{1, 2, 3},
		Transport:    tr2,
		Storage:      reopenedWAL,
		TickInterval: 10 * time.Second,
	})
	if err != nil {
		t.Fatalf("New(recovered) error = %v", err)
	}

	ctx2, cancel2 := context.WithCancel(context.Background())
	done2 := make(chan error, 1)
	go func() { done2 <- recovered.Run(ctx2) }()
	t.Cleanup(func() {
		cancel2()
		<-done2
	})
	waitRunning(recovered)

	// SingleVotePerTerm: a different candidate (3) in Term 3 MUST be rejected!
	if err := recovered.Step(ctx2, &raftpb.Message{
		Type:    raftpb.MsgVote.Enum(),
		From:    new(uint64(3)),
		To:      new(uint64(1)),
		Term:    new(uint64(3)),
		Index:   new(uint64(5)),
		LogTerm: new(uint64(3)),
	}); err != nil {
		t.Fatalf("Step(MsgVote term=3, cand=3) error = %v", err)
	}
	rejectResp := tr2.waitResp(t, raftpb.MsgVoteResp)
	if !rejectResp.GetReject() || rejectResp.GetTerm() != 3 {
		t.Fatalf("MsgVoteResp(term=3, cand=3 after crash) = {Term:%d Reject:%v}, want {Term:3 Reject:true}",
			rejectResp.GetTerm(), rejectResp.GetReject())
	}

	// Idempotent re-request by the same candidate (2) in Term 3 is still granted.
	if err := recovered.Step(ctx2, &raftpb.Message{
		Type:    raftpb.MsgVote.Enum(),
		From:    new(uint64(2)),
		To:      new(uint64(1)),
		Term:    new(uint64(3)),
		Index:   new(uint64(2)),
		LogTerm: new(uint64(2)),
	}); err != nil {
		t.Fatalf("Step(MsgVote term=3, cand=2) error = %v", err)
	}
	sameResp := tr2.waitResp(t, raftpb.MsgVoteResp)
	if sameResp.GetReject() || sameResp.GetTerm() != 3 {
		t.Fatalf("MsgVoteResp(term=3, cand=2 after crash) = {Term:%d Reject:%v}, want {Term:3 Reject:false}",
			sameResp.GetTerm(), sameResp.GetReject())
	}

	// Higher term (4) resets vote and persists the new vote.
	if err := recovered.Step(ctx2, &raftpb.Message{
		Type:    raftpb.MsgVote.Enum(),
		From:    new(uint64(3)),
		To:      new(uint64(1)),
		Term:    new(uint64(4)),
		Index:   new(uint64(2)),
		LogTerm: new(uint64(2)),
	}); err != nil {
		t.Fatalf("Step(MsgVote term=4, cand=3) error = %v", err)
	}
	term4Resp := tr2.waitResp(t, raftpb.MsgVoteResp)
	if term4Resp.GetReject() || term4Resp.GetTerm() != 4 {
		t.Fatalf("MsgVoteResp(term=4, cand=3) = {Term:%d Reject:%v}, want {Term:4 Reject:false}",
			term4Resp.GetTerm(), term4Resp.GetReject())
	}

	hs, _, _, err = reopenedWAL.Load()
	if err != nil {
		t.Fatalf("reopenedWAL.Load(term 4) error = %v", err)
	}
	if hs.GetTerm() != 4 || hs.GetVote() != 3 {
		t.Fatalf("reopenedWAL.Load(term 4) = (term=%d, vote=%d), want (4, 3)", hs.GetTerm(), hs.GetVote())
	}
}

func TestSQLiteWALLogTruncationSnapshotAndLastApplied(t *testing.T) {
	t.Parallel()

	walPath := filepath.Join(t.TempDir(), "wal-trunc.db")
	wal, err := NewSQLiteWAL(walPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL() error = %v", err)
	}

	initial := []*raftpb.Entry{
		{Type: raftpb.EntryNormal.Enum(), Index: new(uint64(1)), Term: new(uint64(1)), Data: []byte("a")},
		{Type: raftpb.EntryNormal.Enum(), Index: new(uint64(2)), Term: new(uint64(1)), Data: []byte("b")},
		{Type: raftpb.EntryNormal.Enum(), Index: new(uint64(3)), Term: new(uint64(1)), Data: []byte("c")},
	}
	hs1 := &raftpb.HardState{Term: new(uint64(1)), Vote: new(uint64(1)), Commit: new(uint64(1))}
	if err := wal.Save(hs1, initial, nil); err != nil {
		_ = wal.Close()
		t.Fatalf("Save(initial) error = %v", err)
	}

	// Overwrite from index 2 onward with a shorter term-2 suffix (simulating follower conflict truncation).
	truncated := []*raftpb.Entry{
		{Type: raftpb.EntryNormal.Enum(), Index: new(uint64(2)), Term: new(uint64(2)), Data: nil},
	}
	hs2 := &raftpb.HardState{Term: new(uint64(2)), Vote: new(uint64(0)), Commit: new(uint64(2))}
	if err := wal.Save(hs2, truncated, nil); err != nil {
		_ = wal.Close()
		t.Fatalf("Save(truncated) error = %v", err)
	}

	if err := wal.SaveLastApplied(2); err != nil {
		_ = wal.Close()
		t.Fatalf("SaveLastApplied(2) error = %v", err)
	}
	if err := wal.Close(); err != nil {
		t.Fatalf("wal.Close() error = %v", err)
	}

	reopened, err := NewSQLiteWAL(walPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL(reopen) error = %v", err)
	}
	t.Cleanup(func() {
		if closeErr := reopened.Close(); closeErr != nil {
			t.Errorf("reopened.Close() error = %v", closeErr)
		}
	})

	hs, entries, snap, err := reopened.Load()
	if err != nil {
		t.Fatalf("Load() error = %v", err)
	}
	if hs.GetTerm() != 2 || hs.GetVote() != 0 || hs.GetCommit() != 2 || len(entries) != 2 || snap != nil {
		t.Fatalf("Load() = (term=%d, vote=%d, commit=%d, len=%d, snap=%v), want (2, 0, 2, 2, nil)",
			hs.GetTerm(), hs.GetVote(), hs.GetCommit(), len(entries), snap)
	}
	if entries[1].GetIndex() != 2 || entries[1].GetTerm() != 2 || len(entries[1].GetData()) != 0 {
		t.Fatalf("entries[1] = {Index:%d Term:%d Data:%q}, want {Index:2 Term:2 Data:empty}",
			entries[1].GetIndex(), entries[1].GetTerm(), entries[1].GetData())
	}

	lastApplied, err := reopened.LoadLastApplied()
	if err != nil {
		t.Fatalf("LoadLastApplied() error = %v", err)
	}
	if lastApplied != 2 {
		t.Fatalf("LoadLastApplied() = %d, want 2", lastApplied)
	}

	// Verify snapshot persistence compacts earlier log entries cleanly.
	snapToSave := &raftpb.Snapshot{
		Data: []byte("snap-state"),
		Metadata: &raftpb.SnapshotMetadata{
			Index:     new(uint64(2)),
			Term:      new(uint64(2)),
			ConfState: &raftpb.ConfState{Voters: []uint64{1, 2, 3}},
		},
	}
	postSnapEntries := []*raftpb.Entry{
		{Type: raftpb.EntryNormal.Enum(), Index: new(uint64(3)), Term: new(uint64(2)), Data: []byte("after-snap")},
	}
	if err := reopened.Save(nil, postSnapEntries, snapToSave); err != nil {
		t.Fatalf("Save(snapshot) error = %v", err)
	}
	_, entriesAfterSnap, loadedSnap, err := reopened.Load()
	if err != nil {
		t.Fatalf("Load(after snapshot) error = %v", err)
	}
	if loadedSnap == nil || loadedSnap.GetMetadata().GetIndex() != 2 || !bytes.Equal(loadedSnap.GetData(), []byte("snap-state")) {
		t.Fatalf("loadedSnap = %+v, want index=2 data=snap-state", loadedSnap)
	}
	if len(entriesAfterSnap) != 1 || entriesAfterSnap[0].GetIndex() != 3 || !bytes.Equal(entriesAfterSnap[0].GetData(), []byte("after-snap")) {
		t.Fatalf("entriesAfterSnap = %+v, want [index=3 after-snap]", entriesAfterSnap)
	}
}

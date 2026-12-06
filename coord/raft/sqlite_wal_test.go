package raft

import (
	"bytes"
	"path/filepath"
	"testing"
)

func TestSQLiteWALCrashRecoveryAndSingleVotePerTerm(t *testing.T) {
	t.Parallel()

	walPath := filepath.Join(t.TempDir(), "raft-wal.db")

	wal, err := NewSQLiteWAL(walPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL(%q) error = %v", walPath, err)
	}

	net := NewNetwork()
	node, err := New(Config{
		ID:        1,
		Peers:     []NodeID{1, 2, 3},
		Transport: net,
		Storage:   wal,
	})
	if err != nil {
		_ = wal.Close()
		t.Fatalf("New() error = %v", err)
	}

	// Replicate two entries in term 2 so the log is non-empty on disk.
	aeReply := node.HandleAppendEntries(AppendEntriesArgs{
		Term:         2,
		LeaderID:     2,
		PrevLogIndex: 0,
		PrevLogTerm:  0,
		Entries: []LogEntry{
			{Index: 1, Term: 2, Command: []byte("cmd-1")},
			{Index: 2, Term: 2, Command: []byte("cmd-2")},
		},
		LeaderCommit: 1,
	})
	if !aeReply.Success || aeReply.Term != 2 {
		_ = wal.Close()
		t.Fatalf("HandleAppendEntries(term=2) = %+v, want {Term:2 Success:true}", aeReply)
	}

	// Vote for candidate 2 in Term 3.
	voteReply := node.HandleRequestVote(RequestVoteArgs{
		Term:         3,
		CandidateID:  2,
		LastLogIndex: 2,
		LastLogTerm:  2,
	})
	if !voteReply.VoteGranted || voteReply.Term != 3 {
		_ = wal.Close()
		t.Fatalf("HandleRequestVote(term=3, candidate=2) = %+v, want {Term:3 VoteGranted:true}", voteReply)
	}

	// Simulate crash by closing WAL and discarding the in-memory Node.
	if err := wal.Close(); err != nil {
		t.Fatalf("wal.Close() error = %v", err)
	}

	// Reopen WAL and reconstruct Node from durable disk state.
	reopenedWAL, err := NewSQLiteWAL(walPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL(reopen %q) error = %v", walPath, err)
	}
	t.Cleanup(func() {
		if closeErr := reopenedWAL.Close(); closeErr != nil {
			t.Errorf("reopenedWAL.Close() error = %v", closeErr)
		}
	})

	term, votedFor, loadedLog, err := reopenedWAL.Load()
	if err != nil {
		t.Fatalf("reopenedWAL.Load() error = %v", err)
	}
	if term != 3 || votedFor != 2 || len(loadedLog) != 2 {
		t.Fatalf("reopenedWAL.Load() = (term=%d, votedFor=%d, len=%d), want (3, 2, 2)", term, votedFor, len(loadedLog))
	}
	if !bytes.Equal(loadedLog[0].Command, []byte("cmd-1")) || !bytes.Equal(loadedLog[1].Command, []byte("cmd-2")) {
		t.Fatalf("reopenedWAL.Load() commands = [%q, %q], want [\"cmd-1\", \"cmd-2\"]", loadedLog[0].Command, loadedLog[1].Command)
	}

	recovered, err := New(Config{
		ID:        1,
		Peers:     []NodeID{1, 2, 3},
		Transport: net,
		Storage:   reopenedWAL,
	})
	if err != nil {
		t.Fatalf("New(recovered) error = %v", err)
	}

	// SingleVotePerTerm: a different candidate (3) in Term 3 MUST be rejected!
	rejectReply := recovered.HandleRequestVote(RequestVoteArgs{
		Term:         3,
		CandidateID:  3,
		LastLogIndex: 5,
		LastLogTerm:  3,
	})
	if rejectReply.VoteGranted || rejectReply.Term != 3 {
		t.Fatalf("HandleRequestVote(term=3, candidate=3 after crash) = %+v, want {Term:3 VoteGranted:false}", rejectReply)
	}

	// Idempotent re-request by the same candidate (2) in Term 3 is still granted.
	sameReply := recovered.HandleRequestVote(RequestVoteArgs{
		Term:         3,
		CandidateID:  2,
		LastLogIndex: 2,
		LastLogTerm:  2,
	})
	if !sameReply.VoteGranted || sameReply.Term != 3 {
		t.Fatalf("HandleRequestVote(term=3, candidate=2 after crash) = %+v, want {Term:3 VoteGranted:true}", sameReply)
	}

	// Higher term (4) resets vote and persists the new vote.
	term4Reply := recovered.HandleRequestVote(RequestVoteArgs{
		Term:         4,
		CandidateID:  3,
		LastLogIndex: 2,
		LastLogTerm:  2,
	})
	if !term4Reply.VoteGranted || term4Reply.Term != 4 {
		t.Fatalf("HandleRequestVote(term=4, candidate=3) = %+v, want {Term:4 VoteGranted:true}", term4Reply)
	}

	term, votedFor, _, err = reopenedWAL.Load()
	if err != nil {
		t.Fatalf("reopenedWAL.Load(term 4) error = %v", err)
	}
	if term != 4 || votedFor != 3 {
		t.Fatalf("reopenedWAL.Load(term 4) = (term=%d, votedFor=%d), want (4, 3)", term, votedFor)
	}
}

func TestSQLiteWALLogTruncationAndLastApplied(t *testing.T) {
	t.Parallel()

	walPath := filepath.Join(t.TempDir(), "wal-trunc.db")
	wal, err := NewSQLiteWAL(walPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL() error = %v", err)
	}

	initial := []LogEntry{
		{Index: 1, Term: 1, Command: []byte("a")},
		{Index: 2, Term: 1, Command: []byte("b")},
		{Index: 3, Term: 1, Command: []byte("c")},
	}
	if err := wal.SaveState(1, 1, initial); err != nil {
		_ = wal.Close()
		t.Fatalf("SaveState(initial) error = %v", err)
	}

	// Overwrite from index 2 onward with shorter term-2 log (simulating follower conflict truncation).
	truncated := []LogEntry{
		{Index: 1, Term: 1, Command: []byte("a")},
		{Index: 2, Term: 2, Command: nil},
	}
	if err := wal.SaveState(2, 0, truncated); err != nil {
		_ = wal.Close()
		t.Fatalf("SaveState(truncated) error = %v", err)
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

	term, votedFor, entries, err := reopened.Load()
	if err != nil {
		t.Fatalf("Load() error = %v", err)
	}
	if term != 2 || votedFor != 0 || len(entries) != 2 {
		t.Fatalf("Load() = (term=%d, votedFor=%d, len=%d), want (2, 0, 2)", term, votedFor, len(entries))
	}
	if entries[1].Term != 2 || len(entries[1].Command) != 0 {
		t.Fatalf("entries[1] = %+v, want {Index:2 Term:2 Command:empty}", entries[1])
	}

	lastApplied, err := reopened.LoadLastApplied()
	if err != nil {
		t.Fatalf("LoadLastApplied() error = %v", err)
	}
	if lastApplied != 2 {
		t.Fatalf("LoadLastApplied() = %d, want 2", lastApplied)
	}
}

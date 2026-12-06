package raft

import (
	"database/sql"
	"errors"
	"fmt"
	"sync"

	etcdraft "go.etcd.io/raft/v3"
	"go.etcd.io/raft/v3/raftpb"
	"google.golang.org/protobuf/proto"

	_ "modernc.org/sqlite"
)

const sqliteWALSchemaDDL = `
CREATE TABLE IF NOT EXISTS raft_hard_state (
	id INTEGER PRIMARY KEY CHECK (id = 1),
	term INTEGER NOT NULL,
	vote INTEGER NOT NULL,
	commit_index INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS raft_log (
	log_index INTEGER PRIMARY KEY,
	data BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS raft_snapshot (
	id INTEGER PRIMARY KEY CHECK (id = 1),
	snap_index INTEGER NOT NULL,
	snap_term INTEGER NOT NULL,
	data BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS raft_meta (
	id INTEGER PRIMARY KEY CHECK (id = 1),
	last_applied INTEGER NOT NULL
);
`

// AppliedIndexStorage durably tracks the highest Raft log index applied to a
// local state machine so durable stores avoid re-applying committed entries
// across restarts.
type AppliedIndexStorage interface {
	LoadLastApplied() (uint64, error)
	SaveLastApplied(index uint64) error
}

// SQLiteWAL implements Storage and AppliedIndexStorage on top of SQLite in
// synchronous WAL mode. Every Save call persists HardState, log entries, and
// snapshot updates atomically inside a single SQLite transaction.
type SQLiteWAL struct {
	mu     sync.Mutex
	db     *sql.DB
	closed bool
}

var (
	_ Storage             = (*SQLiteWAL)(nil)
	_ AppliedIndexStorage = (*SQLiteWAL)(nil)
)

// NewSQLiteWAL opens or creates a crash-durable SQLite Raft WAL at dbPath.
func NewSQLiteWAL(dbPath string) (*SQLiteWAL, error) {
	if dbPath == "" {
		return nil, errors.New("raft: sqlite WAL path is required")
	}

	db, err := sql.Open("sqlite", dbPath)
	if err != nil {
		return nil, fmt.Errorf("raft: open sqlite WAL %q: %w", dbPath, err)
	}
	// Limit to a single connection so connection-scoped PRAGMAs apply
	// consistently and in-process writes never hit SQLITE_BUSY.
	db.SetMaxOpenConns(1)

	pragmas := []string{
		"PRAGMA journal_mode=WAL;",
		"PRAGMA synchronous=FULL;",
		"PRAGMA busy_timeout=5000;",
	}
	for _, p := range pragmas {
		if _, err := db.Exec(p); err != nil {
			_ = db.Close() // Best-effort cleanup on init failure.
			return nil, fmt.Errorf("raft: apply WAL pragma %q: %w", p, err)
		}
	}

	if _, err := db.Exec(sqliteWALSchemaDDL); err != nil {
		_ = db.Close() // Best-effort cleanup on init failure.
		return nil, fmt.Errorf("raft: init WAL schema: %w", err)
	}

	return &SQLiteWAL{db: db}, nil
}

// Load restores the persisted HardState, protobuf log entries, and optional
// Snapshot from SQLite. On a fresh database it returns (nil, nil, nil, nil).
func (w *SQLiteWAL) Load() (*raftpb.HardState, []*raftpb.Entry, *raftpb.Snapshot, error) {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.closed {
		return nil, nil, nil, errors.New("raft: sqlite WAL is closed")
	}

	var hs *raftpb.HardState
	var term, vote, commitIdx uint64
	err := w.db.QueryRow("SELECT term, vote, commit_index FROM raft_hard_state WHERE id = 1").Scan(&term, &vote, &commitIdx)
	if err != nil && !errors.Is(err, sql.ErrNoRows) {
		return nil, nil, nil, fmt.Errorf("raft: load hard state: %w", err)
	}
	if err == nil {
		hs = &raftpb.HardState{
			Term:   new(term),
			Vote:   new(vote),
			Commit: new(commitIdx),
		}
	}

	var snap *raftpb.Snapshot
	var snapRaw []byte
	err = w.db.QueryRow("SELECT data FROM raft_snapshot WHERE id = 1").Scan(&snapRaw)
	if err != nil && !errors.Is(err, sql.ErrNoRows) {
		return nil, nil, nil, fmt.Errorf("raft: load snapshot: %w", err)
	}
	if err == nil && len(snapRaw) > 0 {
		var loaded raftpb.Snapshot
		if err := proto.Unmarshal(snapRaw, &loaded); err != nil {
			return nil, nil, nil, fmt.Errorf("raft: decode snapshot: %w", err)
		}
		snap = &loaded
	}

	rows, err := w.db.Query("SELECT log_index, data FROM raft_log ORDER BY log_index ASC")
	if err != nil {
		return nil, nil, nil, fmt.Errorf("raft: query raft_log: %w", err)
	}
	defer func() {
		_ = rows.Close() // Read-only cursor cleanup; rows.Err is checked below.
	}()

	var entries []*raftpb.Entry
	for rows.Next() {
		var idx uint64
		var raw []byte
		if err := rows.Scan(&idx, &raw); err != nil {
			return nil, nil, nil, fmt.Errorf("raft: scan raft_log row: %w", err)
		}
		var entry raftpb.Entry
		if err := proto.Unmarshal(raw, &entry); err != nil {
			return nil, nil, nil, fmt.Errorf("raft: decode raft_log entry %d: %w", idx, err)
		}
		if entry.GetIndex() != idx {
			return nil, nil, nil, fmt.Errorf("raft: raft_log row index %d does not match entry index %d", idx, entry.GetIndex())
		}
		entries = append(entries, &entry)
	}
	if err := rows.Err(); err != nil {
		return nil, nil, nil, fmt.Errorf("raft: iterate raft_log: %w", err)
	}

	return hs, entries, snap, nil
}

// Save atomically persists any non-empty HardState, log entries, and Snapshot
// inside a single synchronous SQLite transaction. When entries is non-empty,
// any previously persisted entries at or after entries[0].Index are truncated
// before inserting the new entries so conflicting uncommitted suffixes are
// cleanly overwritten.
func (w *SQLiteWAL) Save(hardState *raftpb.HardState, entries []*raftpb.Entry, snapshot *raftpb.Snapshot) error {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.closed {
		return errors.New("raft: sqlite WAL is closed")
	}

	saveHS := !etcdraft.IsEmptyHardState(hardState)
	saveSnap := !etcdraft.IsEmptySnap(snapshot)
	if !saveHS && !saveSnap && len(entries) == 0 {
		return nil
	}

	var snapBytes []byte
	if saveSnap {
		var err error
		snapBytes, err = proto.Marshal(snapshot)
		if err != nil {
			return fmt.Errorf("raft: marshal snapshot: %w", err)
		}
	}

	var marshaledEntries [][]byte
	if len(entries) > 0 {
		marshaledEntries = make([][]byte, len(entries))
		for i, e := range entries {
			if e == nil {
				return fmt.Errorf("raft: nil log entry at position %d", i)
			}
			if i > 0 && e.GetIndex() != entries[i-1].GetIndex()+1 {
				return fmt.Errorf("raft: non-contiguous log entries %d -> %d", entries[i-1].GetIndex(), e.GetIndex())
			}
			raw, err := proto.Marshal(e)
			if err != nil {
				return fmt.Errorf("raft: marshal entry %d: %w", e.GetIndex(), err)
			}
			marshaledEntries[i] = raw
		}
	}

	tx, err := w.db.Begin()
	if err != nil {
		return fmt.Errorf("raft: begin WAL save tx: %w", err)
	}
	committed := false
	defer func() {
		if !committed {
			_ = tx.Rollback() // Best-effort rollback on error path.
		}
	}()

	if saveHS {
		if _, err := tx.Exec(
			`INSERT INTO raft_hard_state (id, term, vote, commit_index) VALUES (1, ?, ?, ?)
			 ON CONFLICT(id) DO UPDATE SET
			   term = excluded.term,
			   vote = excluded.vote,
			   commit_index = excluded.commit_index`,
			int64(hardState.GetTerm()), int64(hardState.GetVote()), int64(hardState.GetCommit()),
		); err != nil {
			return fmt.Errorf("raft: upsert raft_hard_state: %w", err)
		}
	}

	if saveSnap {
		snapIdx := snapshot.GetMetadata().GetIndex()
		snapTerm := snapshot.GetMetadata().GetTerm()
		if _, err := tx.Exec(
			`INSERT INTO raft_snapshot (id, snap_index, snap_term, data) VALUES (1, ?, ?, ?)
			 ON CONFLICT(id) DO UPDATE SET
			   snap_index = excluded.snap_index,
			   snap_term = excluded.snap_term,
			   data = excluded.data`,
			int64(snapIdx), int64(snapTerm), snapBytes,
		); err != nil {
			return fmt.Errorf("raft: upsert raft_snapshot: %w", err)
		}
		if _, err := tx.Exec("DELETE FROM raft_log WHERE log_index <= ?", int64(snapIdx)); err != nil {
			return fmt.Errorf("raft: compact raft_log through snapshot %d: %w", snapIdx, err)
		}
	}

	if len(entries) > 0 {
		firstIdx := entries[0].GetIndex()
		if _, err := tx.Exec("DELETE FROM raft_log WHERE log_index >= ?", int64(firstIdx)); err != nil {
			return fmt.Errorf("raft: truncate raft_log from %d: %w", firstIdx, err)
		}
		for i, e := range entries {
			if saveSnap && e.GetIndex() <= snapshot.GetMetadata().GetIndex() {
				continue
			}
			if _, err := tx.Exec(
				"INSERT OR REPLACE INTO raft_log (log_index, data) VALUES (?, ?)",
				int64(e.GetIndex()), marshaledEntries[i],
			); err != nil {
				return fmt.Errorf("raft: insert raft_log index %d: %w", e.GetIndex(), err)
			}
		}
	}

	if err := tx.Commit(); err != nil {
		return fmt.Errorf("raft: commit WAL save tx: %w", err)
	}
	committed = true
	return nil
}

// LoadLastApplied returns the persisted highest applied Raft log index (0 when
// no entry has been recorded yet).
func (w *SQLiteWAL) LoadLastApplied() (uint64, error) {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.closed {
		return 0, errors.New("raft: sqlite WAL is closed")
	}
	var idx uint64
	err := w.db.QueryRow("SELECT last_applied FROM raft_meta WHERE id = 1").Scan(&idx)
	if errors.Is(err, sql.ErrNoRows) {
		return 0, nil
	}
	if err != nil {
		return 0, fmt.Errorf("raft: load last_applied: %w", err)
	}
	return idx, nil
}

// SaveLastApplied durably updates the highest applied Raft log index.
func (w *SQLiteWAL) SaveLastApplied(index uint64) error {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.closed {
		return errors.New("raft: sqlite WAL is closed")
	}
	if _, err := w.db.Exec(
		`INSERT INTO raft_meta (id, last_applied) VALUES (1, ?)
		 ON CONFLICT(id) DO UPDATE SET last_applied = excluded.last_applied`,
		int64(index),
	); err != nil {
		return fmt.Errorf("raft: save last_applied %d: %w", index, err)
	}
	return nil
}

// Close closes the underlying SQLite database handle. Calling Close more than
// once is safe and returns nil on subsequent calls.
func (w *SQLiteWAL) Close() error {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.closed {
		return nil
	}
	w.closed = true
	if err := w.db.Close(); err != nil {
		return fmt.Errorf("raft: close sqlite WAL: %w", err)
	}
	return nil
}

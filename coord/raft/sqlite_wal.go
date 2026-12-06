package raft

import (
	"bytes"
	"database/sql"
	"errors"
	"fmt"
	"sync"

	_ "modernc.org/sqlite"
)

const sqliteWALSchemaDDL = `
CREATE TABLE IF NOT EXISTS raft_hard_state (
	id INTEGER PRIMARY KEY CHECK (id = 1),
	current_term INTEGER NOT NULL,
	voted_for INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS raft_log (
	log_index INTEGER PRIMARY KEY,
	term INTEGER NOT NULL,
	command BLOB NOT NULL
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
// synchronous WAL mode. Every SaveState call persists currentTerm, votedFor,
// and log updates inside a single atomic SQLite transaction.
type SQLiteWAL struct {
	mu        sync.Mutex
	db        *sql.DB
	persisted []LogEntry
	closed    bool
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

	w := &SQLiteWAL{db: db}
	_, _, entries, err := w.loadLocked()
	if err != nil {
		_ = db.Close() // Best-effort cleanup on init failure.
		return nil, err
	}
	w.persisted = entries
	return w, nil
}

// Load restores currentTerm, votedFor, and all 1-indexed log entries from
// SQLite. On a fresh database it returns (0, 0, nil, nil).
func (w *SQLiteWAL) Load() (uint64, NodeID, []LogEntry, error) {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.closed {
		return 0, 0, nil, errors.New("raft: sqlite WAL is closed")
	}
	term, votedFor, entries, err := w.loadLocked()
	if err != nil {
		return 0, 0, nil, err
	}
	w.persisted = cloneLogEntries(entries)
	return term, votedFor, entries, nil
}

func (w *SQLiteWAL) loadLocked() (uint64, NodeID, []LogEntry, error) {
	var term, votedFor uint64
	err := w.db.QueryRow("SELECT current_term, voted_for FROM raft_hard_state WHERE id = 1").Scan(&term, &votedFor)
	if err != nil && !errors.Is(err, sql.ErrNoRows) {
		return 0, 0, nil, fmt.Errorf("raft: load hard state: %w", err)
	}

	rows, err := w.db.Query("SELECT log_index, term, command FROM raft_log ORDER BY log_index ASC")
	if err != nil {
		return 0, 0, nil, fmt.Errorf("raft: query raft_log: %w", err)
	}
	defer func() {
		_ = rows.Close() // Read-only cursor cleanup; rows.Err is checked below.
	}()

	var entries []LogEntry
	for rows.Next() {
		var idx, entryTerm uint64
		var cmd []byte
		if err := rows.Scan(&idx, &entryTerm, &cmd); err != nil {
			return 0, 0, nil, fmt.Errorf("raft: scan raft_log row: %w", err)
		}
		entries = append(entries, LogEntry{
			Index:   idx,
			Term:    entryTerm,
			Command: bytes.Clone(cmd),
		})
	}
	if err := rows.Err(); err != nil {
		return 0, 0, nil, fmt.Errorf("raft: iterate raft_log: %w", err)
	}
	return term, NodeID(votedFor), entries, nil
}

// SaveState atomically persists currentTerm, votedFor, and log updates inside
// a single SQLite transaction. Only entries diverging from or appended after
// the previously persisted prefix are written or truncated.
func (w *SQLiteWAL) SaveState(term uint64, votedFor NodeID, log []LogEntry) error {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.closed {
		return errors.New("raft: sqlite WAL is closed")
	}

	// Normalize to 1-indexed entries if a caller passes the index-0 sentinel.
	entries := log
	if len(entries) > 0 && entries[0].Index == 0 {
		entries = entries[1:]
	}
	for i, e := range entries {
		wantIdx := uint64(i + 1)
		if e.Index != wantIdx {
			return fmt.Errorf("raft: WAL log entry at position %d has index %d, want %d", i, e.Index, wantIdx)
		}
	}

	common := 0
	for common < len(w.persisted) && common < len(entries) {
		a, b := w.persisted[common], entries[common]
		if a.Index != b.Index || a.Term != b.Term || !bytes.Equal(a.Command, b.Command) {
			break
		}
		common++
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

	if _, err := tx.Exec(
		`INSERT INTO raft_hard_state (id, current_term, voted_for) VALUES (1, ?, ?)
		 ON CONFLICT(id) DO UPDATE SET current_term = excluded.current_term, voted_for = excluded.voted_for`,
		int64(term), int64(votedFor),
	); err != nil {
		return fmt.Errorf("raft: upsert raft_hard_state: %w", err)
	}

	if common < len(w.persisted) {
		if _, err := tx.Exec("DELETE FROM raft_log WHERE log_index > ?", int64(common)); err != nil {
			return fmt.Errorf("raft: truncate raft_log after %d: %w", common, err)
		}
	}

	for i := common; i < len(entries); i++ {
		e := entries[i]
		cmd := e.Command
		if cmd == nil {
			cmd = []byte{}
		}
		if _, err := tx.Exec(
			"INSERT OR REPLACE INTO raft_log (log_index, term, command) VALUES (?, ?, ?)",
			int64(e.Index), int64(e.Term), cmd,
		); err != nil {
			return fmt.Errorf("raft: insert raft_log index %d: %w", e.Index, err)
		}
	}

	if err := tx.Commit(); err != nil {
		return fmt.Errorf("raft: commit WAL save tx: %w", err)
	}
	committed = true

	// Mirror committed log in memory for fast delta saves.
	if common < len(w.persisted) {
		w.persisted = w.persisted[:common]
	}
	for i := common; i < len(entries); i++ {
		w.persisted = append(w.persisted, cloneLogEntry(entries[i]))
	}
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

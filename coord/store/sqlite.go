package store

import (
	"bytes"
	"cmp"
	"context"
	"crypto/mlkem"
	"crypto/sha256"
	"crypto/subtle"
	"database/sql"
	"encoding/json"
	"errors"
	"fmt"
	"slices"
	"sync"
	"time"

	"google.golang.org/protobuf/proto"
	_ "modernc.org/sqlite"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/crdt"
	"retrocomp.network/pkg/keytable"
)

const sqliteSchemaDDL = `
CREATE TABLE IF NOT EXISTS meta (
	id INTEGER PRIMARY KEY CHECK (id = 1),
	epoch INTEGER NOT NULL,
	latest_signed_pb BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS peers (
	node_id INTEGER PRIMARY KEY,
	wg_public_key BLOB NOT NULL UNIQUE,
	mgmt_ip INTEGER NOT NULL UNIQUE,
	underlays_json TEXT NOT NULL,
	relay_region TEXT NOT NULL,
	mlkem_pubkey_sha256 BLOB NOT NULL DEFAULT X'',
	mlkem_public_key BLOB NOT NULL DEFAULT X'',
	username TEXT NOT NULL DEFAULT ''
);
CREATE TABLE IF NOT EXISTS allocations (
	client_ip INTEGER PRIMARY KEY,
	node_id INTEGER NOT NULL REFERENCES peers(node_id) ON DELETE CASCADE,
	allocated_at_unix INTEGER NOT NULL,
	bucket_idx INTEGER NOT NULL,
	last_evaluated_unix INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS ever_nodes (
	node_id INTEGER PRIMARY KEY
);
CREATE TABLE IF NOT EXISTS ever_keys (
	wg_public_key BLOB PRIMARY KEY
);
CREATE TABLE IF NOT EXISTS revoked_keys (
	wg_public_key BLOB PRIMARY KEY,
	revoked_epoch INTEGER NOT NULL,
	revoked_at_unix INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS revocation_certs (
	wg_public_key BLOB PRIMARY KEY,
	revoked_epoch INTEGER NOT NULL,
	revoked_at_unix INTEGER NOT NULL,
	key_id TEXT NOT NULL,
	ecdsa_sig BLOB NOT NULL,
	mldsa_sig BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS raft_meta (
	id INTEGER PRIMARY KEY CHECK (id = 1),
	last_applied INTEGER NOT NULL
);
`

type underlayJSON struct {
	Host string `json:"host"`
	Port uint32 `json:"port"`
}

var _ Store = (*SQLiteStore)(nil)

// SQLiteStore is a crash-durable, concurrency-safe Store backed by SQLite in
// WAL mode. Every state mutation runs in a single atomic SQLite transaction
// that validates and signs the resulting KeyTable before committing, and fans
// snapshots out to Subscribe listeners only after commit succeeds.
type SQLiteStore struct {
	db          *sql.DB
	signer      *keytable.SignerV1
	verifier    *keytable.Verifier
	leaseTTL    time.Duration
	now         func() time.Time
	revocations *crdt.RevocationGSet
	locators    *crdt.LocatorLWWMap

	mu               sync.RWMutex
	epoch            uint64
	latest           *rcnpb.SignedKeyTable
	latestKT         *rcnpb.KeyTable
	deltas           *deltaRing
	compactBroadcast bool
	raftLastApplied  uint64
	pendingRaftIndex uint64
	pendingRaftSaved bool
	subs             *subscriberHub
}

// NewSQLiteStore opens or creates the SQLite coordination database at dbPath.
// On a fresh database it initializes epoch 0 with a signed empty KeyTable; on
// an existing database it reloads the durable epoch and latest SignedKeyTable
// without resetting epoch continuity.
func NewSQLiteStore(dbPath string, signer *keytable.SignerV1, leaseTTL time.Duration, now func() time.Time) (*SQLiteStore, error) {
	if dbPath == "" {
		return nil, fmt.Errorf("%w: dbPath is required", ErrInvalidConfig)
	}
	if signer == nil {
		return nil, fmt.Errorf("%w: signer is required", ErrInvalidConfig)
	}
	if leaseTTL <= 0 {
		return nil, fmt.Errorf("%w: leaseTTL must be positive", ErrInvalidConfig)
	}
	if now == nil {
		now = time.Now
	}

	db, err := sql.Open("sqlite", dbPath)
	if err != nil {
		return nil, fmt.Errorf("open sqlite %q: %w", dbPath, err)
	}
	// Limit to a single connection so connection-scoped pragmas (foreign_keys,
	// busy_timeout) apply consistently and in-process writes never contend on
	// SQLITE_BUSY.
	db.SetMaxOpenConns(1)

	pragmas := []string{
		"PRAGMA journal_mode=WAL;",
		"PRAGMA foreign_keys=ON;",
		"PRAGMA busy_timeout=5000;",
	}
	for _, p := range pragmas {
		if _, err := db.Exec(p); err != nil {
			_ = db.Close() // Best-effort cleanup on init failure.
			return nil, fmt.Errorf("apply pragma %q: %w", p, err)
		}
	}

	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		_ = db.Close() // Best-effort cleanup on init failure.
		return nil, fmt.Errorf("create store verifier: %w", err)
	}

	s := &SQLiteStore{
		db:          db,
		signer:      signer,
		verifier:    verifier,
		leaseTTL:    leaseTTL,
		now:         now,
		revocations: crdt.NewRevocationGSet(),
		locators:    crdt.NewLocatorLWWMap(),
		deltas:      newDeltaRing(DefaultDeltaHistorySize),
		subs:        newSubscriberHub(DefaultMaxSubscribers),
	}

	if err := s.initSchemaAndLoadMeta(); err != nil {
		_ = db.Close() // Best-effort cleanup on init failure.
		return nil, err
	}
	return s, nil
}

// SetCompactBroadcast configures whether subsequent broadcast KeyTables and
// KeyTableDeltas omit 1,568-byte ML-KEM-1024 public keys while keeping
// MlkemKeyRegistered and the 32-byte SHA-256 commitment. Full ML-KEM keys
// remain persisted in SQLite for GetPeerMLKEMKey.
func (s *SQLiteStore) SetCompactBroadcast(enabled bool) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.compactBroadcast = enabled
}

// SetMaxSubscribers overrides the maximum number of concurrent Subscribe
// listeners allowed on this SQLiteStore. Non-positive values restore
// DefaultMaxSubscribers.
func (s *SQLiteStore) SetMaxSubscribers(limit int) {
	s.subs.setMax(limit)
}

func (s *SQLiteStore) initSchemaAndLoadMeta() error {
	tx, err := s.beginImmediate()
	if err != nil {
		return fmt.Errorf("begin schema init tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	if _, err := tx.Exec(sqliteSchemaDDL); err != nil {
		return fmt.Errorf("create sqlite schema: %w", err)
	}
	if err := ensurePeersColumnsTx(tx); err != nil {
		return err
	}
	if _, err := tx.Exec("INSERT OR IGNORE INTO ever_nodes (node_id) SELECT node_id FROM peers"); err != nil {
		return fmt.Errorf("backfill ever_nodes: %w", err)
	}

	var epochInt int64
	var latestRaw []byte
	err = tx.QueryRow("SELECT epoch, latest_signed_pb FROM meta WHERE id = 1").Scan(&epochInt, &latestRaw)
	switch {
	case errors.Is(err, sql.ErrNoRows):
		ts := s.now().UTC().Truncate(time.Second)
		initTable := &rcnpb.KeyTable{
			Epoch:         0,
			IssuedAtUnix:  ts.Unix(),
			ExpiresAtUnix: ts.Add(s.leaseTTL).Unix(),
			SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		}
		signed, signErr := s.signer.SignKeyTable(initTable)
		if signErr != nil {
			return fmt.Errorf("sign initial key table: %w", signErr)
		}
		pbBytes, marshalErr := proto.Marshal(signed)
		if marshalErr != nil {
			return fmt.Errorf("marshal initial signed key table: %w", marshalErr)
		}
		if _, execErr := tx.Exec("INSERT INTO meta (id, epoch, latest_signed_pb) VALUES (1, 0, ?)", pbBytes); execErr != nil {
			return fmt.Errorf("insert initial meta: %w", execErr)
		}
		if commitErr := tx.Commit(); commitErr != nil {
			return fmt.Errorf("commit initial meta: %w", commitErr)
		}
		committed = true
		s.epoch = 0
		s.latest = signed
		s.latestKT = initTable
		return nil

	case err != nil:
		return fmt.Errorf("load meta row: %w", err)
	}

	persistedEpoch := uint64(epochInt)
	signed, kt, err := decodePersistedKeyTable(persistedEpoch, latestRaw)
	if err != nil {
		return err
	}
	if err := s.loadRevocationCertsTx(tx); err != nil {
		return err
	}
	var raftApplied uint64
	var raftAppliedInt int64
	raftErr := tx.QueryRow("SELECT last_applied FROM raft_meta WHERE id = 1").Scan(&raftAppliedInt)
	if raftErr != nil && !errors.Is(raftErr, sql.ErrNoRows) {
		return fmt.Errorf("load raft_meta row: %w", raftErr)
	}
	if raftErr == nil {
		if raftAppliedInt < 0 {
			return fmt.Errorf("corrupt negative raft_meta last_applied %d", raftAppliedInt)
		}
		raftApplied = uint64(raftAppliedInt)
	}

	if err := tx.Commit(); err != nil {
		return fmt.Errorf("commit schema init tx: %w", err)
	}
	committed = true
	s.epoch = persistedEpoch
	s.latest = signed
	s.latestKT = kt
	s.raftLastApplied = raftApplied
	return nil
}

func decodePersistedKeyTable(persistedEpoch uint64, latestRaw []byte) (*rcnpb.SignedKeyTable, *rcnpb.KeyTable, error) {
	signed := &rcnpb.SignedKeyTable{}
	if err := proto.Unmarshal(latestRaw, signed); err != nil {
		return nil, nil, fmt.Errorf("unmarshal persisted signed key table: %w", err)
	}
	kt := &rcnpb.KeyTable{}
	if err := proto.Unmarshal(signed.CanonicalPayload, kt); err != nil {
		return nil, nil, fmt.Errorf("unmarshal persisted key table payload: %w", err)
	}
	if kt.Epoch != persistedEpoch {
		return nil, nil, fmt.Errorf("persisted meta epoch %d does not match key table epoch %d", persistedEpoch, kt.Epoch)
	}
	return signed, kt, nil
}

// ReloadIfStale checks the persisted epoch in SQLite and, if an external writer
// (such as rcn-noc) has advanced the database past this store's in-memory
// epoch, reloads the signed KeyTable and revocation certificates, records a
// signed KeyTableDelta from the previous in-memory table, and broadcasts the
// updated SignedKeyTable to all active Subscribe listeners.
//
// When the on-disk epoch is less than or equal to the in-memory epoch,
// ReloadIfStale is a fast, read-only no-op returning (false, currentEpoch, nil).
func (s *SQLiteStore) ReloadIfStale() (reloaded bool, epoch uint64, err error) {
	s.mu.RLock()
	memEpoch := s.epoch
	var diskEpochInt int64
	queryErr := s.db.QueryRow("SELECT epoch FROM meta WHERE id = 1").Scan(&diskEpochInt)
	s.mu.RUnlock()
	if queryErr != nil {
		return false, memEpoch, fmt.Errorf("check persisted epoch: %w", queryErr)
	}
	if diskEpochInt < 0 {
		return false, memEpoch, fmt.Errorf("corrupt negative persisted meta epoch %d", diskEpochInt)
	}
	if uint64(diskEpochInt) <= memEpoch {
		return false, memEpoch, nil
	}

	var broadcastEpoch uint64
	var broadcastSigned *rcnpb.SignedKeyTable
	defer func() {
		if broadcastSigned != nil {
			s.subs.broadcast(broadcastEpoch, broadcastSigned)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	reloaded, ep, signed, err := s.reloadIfStaleLocked()
	if reloaded {
		broadcastEpoch = ep
		broadcastSigned = signed
	}
	return reloaded, ep, err
}

func (s *SQLiteStore) reloadIfStaleLocked() (bool, uint64, *rcnpb.SignedKeyTable, error) {
	tx, err := s.db.BeginTx(context.Background(), &sql.TxOptions{ReadOnly: true})
	if err != nil {
		return false, s.epoch, nil, fmt.Errorf("begin reload tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	var epochInt int64
	var latestRaw []byte
	if err := tx.QueryRow("SELECT epoch, latest_signed_pb FROM meta WHERE id = 1").Scan(&epochInt, &latestRaw); err != nil {
		return false, s.epoch, nil, fmt.Errorf("load persisted meta row: %w", err)
	}
	if epochInt < 0 {
		return false, s.epoch, nil, fmt.Errorf("corrupt negative persisted meta epoch %d", epochInt)
	}
	persistedEpoch := uint64(epochInt)
	if persistedEpoch <= s.epoch {
		return false, s.epoch, nil, nil
	}

	signed, kt, err := decodePersistedKeyTable(persistedEpoch, latestRaw)
	if err != nil {
		return false, s.epoch, nil, err
	}

	var signedDelta *rcnpb.SignedKeyTableDelta
	if s.latestKT != nil {
		delta, err := keytable.ComputeDelta(s.latestKT, kt)
		if err != nil {
			return false, s.epoch, nil, fmt.Errorf("compute reloaded key table delta: %w", err)
		}
		signedDelta, err = s.signer.SignKeyTableDelta(delta)
		if err != nil {
			return false, s.epoch, nil, fmt.Errorf("sign reloaded key table delta: %w", err)
		}
	}

	if err := s.loadRevocationCertsTx(tx); err != nil {
		return false, s.epoch, nil, err
	}
	if err := tx.Commit(); err != nil {
		return false, s.epoch, nil, fmt.Errorf("commit reload tx: %w", err)
	}
	committed = true

	baseEpoch := s.epoch
	s.epoch = persistedEpoch
	s.latest = signed
	s.latestKT = kt
	if signedDelta != nil {
		s.deltas.put(baseEpoch, signedDelta)
	}
	return true, persistedEpoch, signed, nil
}

func (s *SQLiteStore) loadRevocationCertsTx(tx sqlQuerier) error {
	rows, err := tx.Query("SELECT wg_public_key, revoked_epoch, revoked_at_unix, key_id, ecdsa_sig, mldsa_sig FROM revocation_certs")
	if err != nil {
		return fmt.Errorf("query revocation_certs: %w", err)
	}
	var loaded []*crdt.RevocationCertificate
	for rows.Next() {
		var keyBytes, ecdsaSig, mldsaSig []byte
		var epInt, revUnix int64
		var keyID string
		if scanErr := rows.Scan(&keyBytes, &epInt, &revUnix, &keyID, &ecdsaSig, &mldsaSig); scanErr != nil {
			_ = rows.Close() // Best-effort close on scan error.
			return fmt.Errorf("scan revocation_certs: %w", scanErr)
		}
		if len(keyBytes) != keytable.WGKeySize {
			_ = rows.Close() // Best-effort close on validation error.
			return fmt.Errorf("corrupt revocation_certs key length %d", len(keyBytes))
		}
		var pub [keytable.WGKeySize]byte
		copy(pub[:], keyBytes)
		loaded = append(loaded, &crdt.RevocationCertificate{
			WGPublicKey:   pub,
			RevokedEpoch:  uint64(epInt),
			RevokedAtUnix: revUnix,
			KeyID:         keyID,
			ECDSASig:      bytes.Clone(ecdsaSig),
			MLDSASig:      bytes.Clone(mldsaSig),
		})
	}
	iterErr := rows.Err()
	_ = rows.Close() // Read-only rows close before loading fallback rows.
	if iterErr != nil {
		return fmt.Errorf("iterate revocation_certs: %w", iterErr)
	}

	haveKey := make(map[[keytable.WGKeySize]byte]bool, len(loaded))
	for _, cert := range loaded {
		if s.revocations.IsRevoked(cert.WGPublicKey) {
			haveKey[cert.WGPublicKey] = true
			continue
		}
		if _, err := s.revocations.AddVerified(s.verifier, cert); err != nil {
			// If the store was reopened with a rotated signer key, re-sign the
			// revocation record with the current authority key below.
			continue
		}
		haveKey[cert.WGPublicKey] = true
	}

	// Backfill any pre-existing revoked_keys rows that lack a valid cert under
	// the current signer.
	revRows, err := tx.Query("SELECT wg_public_key, revoked_epoch, revoked_at_unix FROM revoked_keys")
	if err != nil {
		return fmt.Errorf("query revoked_keys for backfill: %w", err)
	}
	defer func() {
		_ = revRows.Close() // Read-only rows close.
	}()
	for revRows.Next() {
		var keyBytes []byte
		var epInt, revUnix int64
		if err := revRows.Scan(&keyBytes, &epInt, &revUnix); err != nil {
			return fmt.Errorf("scan revoked_keys for backfill: %w", err)
		}
		if len(keyBytes) != keytable.WGKeySize {
			return fmt.Errorf("corrupt revoked key length %d", len(keyBytes))
		}
		var pub [keytable.WGKeySize]byte
		copy(pub[:], keyBytes)
		if haveKey[pub] || s.revocations.IsRevoked(pub) {
			continue
		}
		cert, err := crdt.SignRevocationCert(s.signer, pub, uint64(epInt), time.Unix(revUnix, 0).UTC())
		if err != nil {
			return fmt.Errorf("backfill revocation cert: %w", err)
		}
		if _, err := s.revocations.AddVerified(s.verifier, cert); err != nil {
			return fmt.Errorf("verify backfilled revocation cert: %w", err)
		}
	}
	if err := revRows.Err(); err != nil {
		return fmt.Errorf("iterate revoked_keys for backfill: %w", err)
	}
	return nil
}

// EnrollNode enrolls a new node atomically into SQLite and broadcasts the
// resulting signed KeyTable after commit.
func (s *SQLiteStore) EnrollNode(
	nodeID uint64,
	wgPubKey [keytable.WGKeySize]byte,
	mgmtIP uint32,
	underlays []*rcnpb.UnderlayEndpoint,
	relayRegion string,
) (*rcnpb.SignedKeyTable, error) {
	return s.EnrollNodeFull(nodeID, wgPubKey, mgmtIP, underlays, nil, relayRegion, nil, "")
}

// EnrollNodeFull validates and enrolls a new node together with optional
// underlays, initial client overlay IPs, ML-KEM-1024 SHA-256 commitment, and
// DNS username atomically inside a single BEGIN IMMEDIATE SQLite transaction,
// emitting a single signed KeyTable epoch on commit and zero partial state on
// error.
func (s *SQLiteStore) EnrollNodeFull(
	nodeID uint64,
	wgPub [keytable.WGKeySize]byte,
	mgmtIP uint32,
	underlays []*rcnpb.UnderlayEndpoint,
	clientIPs []uint32,
	relayRegion string,
	mlkemCommit []byte,
	username string,
) (*rcnpb.SignedKeyTable, error) {
	if nodeID == 0 {
		return nil, ErrInvalidNodeID
	}
	if err := keytable.ValidateWGPublicKey(wgPub[:]); err != nil {
		return nil, err
	}
	if !keytable.IsMgmtIP(mgmtIP) {
		return nil, fmt.Errorf("%w: %s is not in management subnet", ErrInvalidIP, keytable.FormatIPv4(mgmtIP))
	}
	clonedUnderlays, err := cloneUnderlays(underlays)
	if err != nil {
		return nil, err
	}
	underlaysRaw, err := marshalUnderlays(clonedUnderlays)
	if err != nil {
		return nil, err
	}
	if err := keytable.ValidateRelayRegion(relayRegion); err != nil {
		return nil, fmt.Errorf("%w: %w", ErrInvalidInput, err)
	}
	if len(clientIPs) > 0 {
		seen := make(map[uint32]struct{}, len(clientIPs))
		for _, cip := range clientIPs {
			if !keytable.IsClientIP(cip) {
				return nil, fmt.Errorf("%w: %s is not in client subnet", ErrInvalidIP, keytable.FormatIPv4(cip))
			}
			if _, dup := seen[cip]; dup {
				return nil, fmt.Errorf("%w: duplicate client IP %s", ErrIPInUse, keytable.FormatIPv4(cip))
			}
			seen[cip] = struct{}{}
		}
	}
	commitBlob := []byte{}
	if len(mlkemCommit) > 0 {
		if len(mlkemCommit) != keytable.MLKEMCommitmentSize {
			return nil, fmt.Errorf("%w: mlkem_pubkey_sha256 commitment must be %d bytes, got %d", ErrInvalidInput, keytable.MLKEMCommitmentSize, len(mlkemCommit))
		}
		var zeroCommit [keytable.MLKEMCommitmentSize]byte
		if bytes.Equal(mlkemCommit, zeroCommit[:]) {
			return nil, fmt.Errorf("%w: mlkem_pubkey_sha256 commitment must be non-zero", ErrInvalidInput)
		}
		commitBlob = bytes.Clone(mlkemCommit)
	}
	if username != "" {
		if err := keytable.ValidateUsername(username); err != nil {
			return nil, fmt.Errorf("%w: %w", ErrInvalidInput, err)
		}
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin enroll tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	exists, err := rowExistsTx(tx, "SELECT 1 FROM ever_nodes WHERE node_id = ?", int64(nodeID))
	if err != nil {
		return nil, fmt.Errorf("check ever_nodes: %w", err)
	}
	if exists {
		return nil, fmt.Errorf("%w: %d", ErrNodeExists, nodeID)
	}

	keyUsed, err := rowExistsTx(tx, "SELECT 1 FROM ever_keys WHERE wg_public_key = ?", wgPub[:])
	if err != nil {
		return nil, fmt.Errorf("check ever_keys: %w", err)
	}
	if keyUsed {
		return nil, ErrKeyAlreadyUsed
	}

	ipUsed, err := rowExistsTx(tx, "SELECT 1 FROM peers WHERE mgmt_ip = ?", int64(mgmtIP))
	if err != nil {
		return nil, fmt.Errorf("check mgmt_ip: %w", err)
	}
	if ipUsed {
		return nil, fmt.Errorf("%w: %s", ErrIPInUse, keytable.FormatIPv4(mgmtIP))
	}

	for _, cip := range clientIPs {
		cipUsed, err := rowExistsTx(tx, "SELECT 1 FROM allocations WHERE client_ip = ?", int64(cip))
		if err != nil {
			return nil, fmt.Errorf("check client_ip: %w", err)
		}
		if cipUsed {
			return nil, fmt.Errorf("%w: %s", ErrIPInUse, keytable.FormatIPv4(cip))
		}
	}

	if len(commitBlob) > 0 {
		dupCommit, err := rowExistsTx(tx, "SELECT 1 FROM peers WHERE mlkem_pubkey_sha256 = ?", commitBlob)
		if err != nil {
			return nil, fmt.Errorf("check duplicate mlkem commitment: %w", err)
		}
		if dupCommit {
			return nil, ErrCommitmentInUse
		}
	}

	if username != "" {
		dupUser, err := rowExistsTx(tx, "SELECT 1 FROM peers WHERE username = ?", username)
		if err != nil {
			return nil, fmt.Errorf("check duplicate username: %w", err)
		}
		if dupUser {
			return nil, fmt.Errorf("%w: %q", ErrUsernameInUse, username)
		}
	}

	if _, err := tx.Exec(
		"INSERT INTO peers (node_id, wg_public_key, mgmt_ip, underlays_json, relay_region, mlkem_pubkey_sha256, username) VALUES (?, ?, ?, ?, ?, ?, ?)",
		int64(nodeID), wgPub[:], int64(mgmtIP), underlaysRaw, relayRegion, commitBlob, username,
	); err != nil {
		return nil, fmt.Errorf("insert peer: %w", err)
	}
	if _, err := tx.Exec("INSERT INTO ever_nodes (node_id) VALUES (?)", int64(nodeID)); err != nil {
		return nil, fmt.Errorf("insert ever_nodes: %w", err)
	}
	if _, err := tx.Exec("INSERT INTO ever_keys (wg_public_key) VALUES (?)", wgPub[:]); err != nil {
		return nil, fmt.Errorf("insert ever_keys: %w", err)
	}

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	for _, cip := range clientIPs {
		if _, err := tx.Exec(
			"INSERT INTO allocations (client_ip, node_id, allocated_at_unix, bucket_idx, last_evaluated_unix) VALUES (?, ?, ?, 0, ?)",
			int64(cip), int64(nodeID), ts.Unix(), ts.Unix(),
		); err != nil {
			return nil, fmt.Errorf("insert allocation: %w", err)
		}
	}

	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit enroll tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// AllocateClientIP assigns clientIP to nodeID atomically in SQLite.
func (s *SQLiteStore) AllocateClientIP(nodeID uint64, clientIP uint32) (*rcnpb.SignedKeyTable, error) {
	if !keytable.IsClientIP(clientIP) {
		return nil, fmt.Errorf("%w: %s is not in client subnet", ErrInvalidIP, keytable.FormatIPv4(clientIP))
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin allocate tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	nodeExists, err := rowExistsTx(tx, "SELECT 1 FROM peers WHERE node_id = ?", int64(nodeID))
	if err != nil {
		return nil, fmt.Errorf("check peer exists: %w", err)
	}
	if !nodeExists {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}

	ipUsed, err := rowExistsTx(tx, "SELECT 1 FROM allocations WHERE client_ip = ?", int64(clientIP))
	if err != nil {
		return nil, fmt.Errorf("check client_ip: %w", err)
	}
	if ipUsed {
		return nil, fmt.Errorf("%w: %s", ErrIPInUse, keytable.FormatIPv4(clientIP))
	}

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	if _, err := tx.Exec(
		"INSERT INTO allocations (client_ip, node_id, allocated_at_unix, bucket_idx, last_evaluated_unix) VALUES (?, ?, ?, 0, ?)",
		int64(clientIP), int64(nodeID), ts.Unix(), ts.Unix(),
	); err != nil {
		return nil, fmt.Errorf("insert allocation: %w", err)
	}

	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit allocate tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// AllocateNextClientIP picks the lowest unused client host IP starting at
// 10.128.0.1, enforces maxPerNode when > 0, persists the allocation atomically,
// and broadcasts the new signed KeyTable after commit.
func (s *SQLiteStore) AllocateNextClientIP(nodeID uint64, maxPerNode int) (AllocationInfo, *rcnpb.SignedKeyTable, error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return AllocationInfo{}, nil, fmt.Errorf("begin allocate-next tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	nodeExists, err := rowExistsTx(tx, "SELECT 1 FROM peers WHERE node_id = ?", int64(nodeID))
	if err != nil {
		return AllocationInfo{}, nil, fmt.Errorf("check peer exists: %w", err)
	}
	if !nodeExists {
		return AllocationInfo{}, nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}

	if maxPerNode > 0 {
		var count int
		if err := tx.QueryRow("SELECT COUNT(*) FROM allocations WHERE node_id = ?", int64(nodeID)).Scan(&count); err != nil {
			return AllocationInfo{}, nil, fmt.Errorf("count node allocations: %w", err)
		}
		if count >= maxPerNode {
			return AllocationInfo{}, nil, fmt.Errorf("%w: node %d already holds %d/%d client IPs", ErrQuotaExceeded, nodeID, count, maxPerNode)
		}
	}

	nextIP, err := findLowestUnusedClientIPTx(tx)
	if err != nil {
		return AllocationInfo{}, nil, err
	}

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return AllocationInfo{}, nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	if _, err := tx.Exec(
		"INSERT INTO allocations (client_ip, node_id, allocated_at_unix, bucket_idx, last_evaluated_unix) VALUES (?, ?, ?, 0, ?)",
		int64(nextIP), int64(nodeID), ts.Unix(), ts.Unix(),
	); err != nil {
		return AllocationInfo{}, nil, fmt.Errorf("insert next allocation: %w", err)
	}

	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return AllocationInfo{}, nil, err
	}
	if err := tx.Commit(); err != nil {
		return AllocationInfo{}, nil, fmt.Errorf("commit allocate-next tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand

	info := AllocationInfo{
		Address:         nextIP,
		NodeID:          nodeID,
		AllocatedAt:     ts,
		BucketIdx:       0,
		LastEvaluatedAt: ts,
	}
	return info, cloneSignedKeyTable(cand.signed), nil
}

// ReleaseClientIP releases clientIP owned by nodeID atomically in SQLite.
func (s *SQLiteStore) ReleaseClientIP(nodeID uint64, clientIP uint32) (*rcnpb.SignedKeyTable, error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin release tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	nodeExists, err := rowExistsTx(tx, "SELECT 1 FROM peers WHERE node_id = ?", int64(nodeID))
	if err != nil {
		return nil, fmt.Errorf("check peer exists: %w", err)
	}
	if !nodeExists {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}

	res, err := tx.Exec("DELETE FROM allocations WHERE client_ip = ? AND node_id = ?", int64(clientIP), int64(nodeID))
	if err != nil {
		return nil, fmt.Errorf("delete allocation: %w", err)
	}
	affected, err := res.RowsAffected()
	if err != nil {
		return nil, fmt.Errorf("check deleted allocation rows: %w", err)
	}
	if affected == 0 {
		return nil, fmt.Errorf("%w: node %d does not own %s", ErrIPNotOwned, nodeID, keytable.FormatIPv4(clientIP))
	}

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit release tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// ListAllocations returns all client IP allocations held by nodeID sorted by
// IPv4 address ascending.
func (s *SQLiteStore) ListAllocations(nodeID uint64) ([]AllocationInfo, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	tx, err := s.db.BeginTx(context.Background(), &sql.TxOptions{ReadOnly: true})
	if err != nil {
		return nil, fmt.Errorf("begin list-allocations tx: %w", err)
	}
	defer func() {
		_ = tx.Rollback() // Read-only snapshot transaction cleanup.
	}()

	var marker int
	err = tx.QueryRow("SELECT 1 FROM peers WHERE node_id = ?", int64(nodeID)).Scan(&marker)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	if err != nil {
		return nil, fmt.Errorf("check peer exists: %w", err)
	}

	rows, err := tx.Query(
		"SELECT client_ip, node_id, allocated_at_unix, bucket_idx, last_evaluated_unix FROM allocations WHERE node_id = ? ORDER BY client_ip ASC",
		int64(nodeID),
	)
	if err != nil {
		return nil, fmt.Errorf("query allocations: %w", err)
	}
	defer func() {
		_ = rows.Close() // Read-only rows close.
	}()

	var out []AllocationInfo
	for rows.Next() {
		var cipInt, nidInt, allocUnix, evalUnix int64
		var bucketIdx int
		if err := rows.Scan(&cipInt, &nidInt, &allocUnix, &bucketIdx, &evalUnix); err != nil {
			return nil, fmt.Errorf("scan allocation: %w", err)
		}
		out = append(out, AllocationInfo{
			Address:         uint32(cipInt),
			NodeID:          uint64(nidInt),
			AllocatedAt:     time.Unix(allocUnix, 0).UTC(),
			BucketIdx:       bucketIdx,
			LastEvaluatedAt: time.Unix(evalUnix, 0).UTC(),
		})
	}
	if err := rows.Err(); err != nil {
		return nil, fmt.Errorf("iterate allocations: %w", err)
	}
	return out, nil
}

// EvaluateAllocationTTL evaluates one TTL measurement period for clientIP in
// an atomic SQLite transaction. If kept, only the allocation row is updated;
// if deallocated, the allocation is deleted and a newly signed KeyTable is
// committed and broadcast.
func (s *SQLiteStore) EvaluateAllocationTTL(
	clientIP uint32,
	pktCount, pingsOK, pingsTotal uint64,
) (deallocated bool, nextBucketIdx int, signed *rcnpb.SignedKeyTable, err error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return false, 0, nil, fmt.Errorf("begin ttl evaluation tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	var bucketIdx int
	err = tx.QueryRow("SELECT bucket_idx FROM allocations WHERE client_ip = ?", int64(clientIP)).Scan(&bucketIdx)
	if errors.Is(err, sql.ErrNoRows) {
		return false, 0, nil, fmt.Errorf("%w: %s", ErrAllocationNotFound, keytable.FormatIPv4(clientIP))
	}
	if err != nil {
		return false, 0, nil, fmt.Errorf("load allocation ttl: %w", err)
	}

	healthy := keytable.PeriodHealthy(pktCount, pingsOK, pingsTotal)
	nextIdx, keep := keytable.StepTTL(bucketIdx, healthy)
	ts := s.now().UTC().Truncate(time.Second)

	if keep {
		if _, err := tx.Exec(
			"UPDATE allocations SET bucket_idx = ?, last_evaluated_unix = ? WHERE client_ip = ?",
			nextIdx, ts.Unix(), int64(clientIP),
		); err != nil {
			return false, 0, nil, fmt.Errorf("update allocation ttl: %w", err)
		}
		if err := s.recordPendingRaftIndexTx(tx); err != nil {
			return false, 0, nil, err
		}
		if err := tx.Commit(); err != nil {
			return false, 0, nil, fmt.Errorf("commit ttl update tx: %w", err)
		}
		committed = true
		s.markPendingRaftIndexCommittedLocked()
		return false, nextIdx, nil, nil
	}

	if _, err := tx.Exec("DELETE FROM allocations WHERE client_ip = ?", int64(clientIP)); err != nil {
		return false, 0, nil, fmt.Errorf("delete expired allocation: %w", err)
	}
	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return false, 0, nil, err
	}
	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return false, 0, nil, err
	}
	if err := tx.Commit(); err != nil {
		return false, 0, nil, fmt.Errorf("commit ttl deallocation tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return true, 0, cloneSignedKeyTable(cand.signed), nil
}

// UpdateUnderlay replaces nodeID's advertised underlay endpoints atomically.
func (s *SQLiteStore) UpdateUnderlay(nodeID uint64, underlays []*rcnpb.UnderlayEndpoint) (*rcnpb.SignedKeyTable, error) {
	clonedUnderlays, err := cloneUnderlays(underlays)
	if err != nil {
		return nil, err
	}
	underlaysRaw, err := marshalUnderlays(clonedUnderlays)
	if err != nil {
		return nil, err
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin update-underlay tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	res, err := tx.Exec("UPDATE peers SET underlays_json = ? WHERE node_id = ?", underlaysRaw, int64(nodeID))
	if err != nil {
		return nil, fmt.Errorf("update peer underlays: %w", err)
	}
	affected, err := res.RowsAffected()
	if err != nil {
		return nil, fmt.Errorf("check updated peer rows: %w", err)
	}
	if affected == 0 {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit update-underlay tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// SetMLKEMCommitment records or updates nodeID's in-person enrolled 32-byte
// SHA-256 ML-KEM-1024 commitment atomically in SQLite.
func (s *SQLiteStore) SetMLKEMCommitment(nodeID uint64, commitment [32]byte) (*rcnpb.SignedKeyTable, error) {
	if commitment == ([32]byte{}) {
		return nil, fmt.Errorf("%w: mlkem_pubkey_sha256 commitment must be non-zero", ErrInvalidInput)
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin set-mlkem-commitment tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	var existingPubKey []byte
	err = tx.QueryRow("SELECT mlkem_public_key FROM peers WHERE node_id = ?", int64(nodeID)).Scan(&existingPubKey)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	if err != nil {
		return nil, fmt.Errorf("load peer mlkem_public_key: %w", err)
	}

	dupCommit, err := rowExistsTx(
		tx,
		"SELECT 1 FROM peers WHERE node_id != ? AND mlkem_pubkey_sha256 = ?",
		int64(nodeID), commitment[:],
	)
	if err != nil {
		return nil, fmt.Errorf("check duplicate mlkem commitment: %w", err)
	}
	if dupCommit {
		return nil, ErrCommitmentInUse
	}

	nextPubKey := existingPubKey
	if len(existingPubKey) > 0 {
		sum := sha256.Sum256(existingPubKey)
		if subtle.ConstantTimeCompare(sum[:], commitment[:]) != 1 {
			nextPubKey = []byte{}
		}
	} else {
		nextPubKey = []byte{}
	}

	if _, err := tx.Exec(
		"UPDATE peers SET mlkem_pubkey_sha256 = ?, mlkem_public_key = ? WHERE node_id = ?",
		commitment[:], nextPubKey, int64(nodeID),
	); err != nil {
		return nil, fmt.Errorf("update peer mlkem commitment: %w", err)
	}

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit set-mlkem-commitment tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// RegisterMLKEMKey verifies that mlkemPubKey is a valid 1,568-byte ML-KEM-1024
// encapsulation key matching nodeID's enrolled SHA-256 commitment and unused
// by any other peer, then persists and publishes it atomically in SQLite.
func (s *SQLiteStore) RegisterMLKEMKey(nodeID uint64, mlkemPubKey []byte) (*rcnpb.SignedKeyTable, error) {
	if len(mlkemPubKey) != keytable.MLKEMPublicKeySize {
		return nil, fmt.Errorf("%w: mlkem_public_key must be %d bytes, got %d", ErrInvalidInput, keytable.MLKEMPublicKeySize, len(mlkemPubKey))
	}
	if _, err := mlkem.NewEncapsulationKey1024(mlkemPubKey); err != nil {
		return nil, fmt.Errorf("%w: invalid ML-KEM-1024 encapsulation key: %v", ErrInvalidInput, err)
	}
	sum := sha256.Sum256(mlkemPubKey)

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin register-mlkem-key tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	var enrolledCommit []byte
	err = tx.QueryRow("SELECT mlkem_pubkey_sha256 FROM peers WHERE node_id = ?", int64(nodeID)).Scan(&enrolledCommit)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	if err != nil {
		return nil, fmt.Errorf("load peer mlkem commitment: %w", err)
	}
	if len(enrolledCommit) != keytable.MLKEMCommitmentSize {
		return nil, fmt.Errorf("%w: node %d", ErrNoMLKEMCommitment, nodeID)
	}
	if subtle.ConstantTimeCompare(sum[:], enrolledCommit) != 1 {
		return nil, fmt.Errorf("%w: node %d", ErrCommitmentMismatch, nodeID)
	}

	dupKey, err := rowExistsTx(
		tx,
		"SELECT 1 FROM peers WHERE node_id != ? AND mlkem_public_key = ?",
		int64(nodeID), mlkemPubKey,
	)
	if err != nil {
		return nil, fmt.Errorf("check duplicate mlkem public key: %w", err)
	}
	if dupKey {
		return nil, ErrMLKEMKeyInUse
	}

	if _, err := tx.Exec(
		"UPDATE peers SET mlkem_public_key = ? WHERE node_id = ?",
		mlkemPubKey, int64(nodeID),
	); err != nil {
		return nil, fmt.Errorf("update peer mlkem_public_key: %w", err)
	}

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit register-mlkem-key tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// SetUsername assigns or clears nodeID's optional DNS username label
// atomically in SQLite and broadcasts the signed KeyTable after commit.
func (s *SQLiteStore) SetUsername(nodeID uint64, username string) (*rcnpb.SignedKeyTable, error) {
	if username != "" {
		if err := keytable.ValidateUsername(username); err != nil {
			return nil, fmt.Errorf("%w: %w", ErrInvalidInput, err)
		}
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin set-username tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	nodeExists, err := rowExistsTx(tx, "SELECT 1 FROM peers WHERE node_id = ?", int64(nodeID))
	if err != nil {
		return nil, fmt.Errorf("check peer exists: %w", err)
	}
	if !nodeExists {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}

	if username != "" {
		dupUser, err := rowExistsTx(
			tx,
			"SELECT 1 FROM peers WHERE node_id != ? AND username = ?",
			int64(nodeID), username,
		)
		if err != nil {
			return nil, fmt.Errorf("check duplicate username: %w", err)
		}
		if dupUser {
			return nil, fmt.Errorf("%w: %q", ErrUsernameInUse, username)
		}
	}

	if _, err := tx.Exec(
		"UPDATE peers SET username = ? WHERE node_id = ?",
		username, int64(nodeID),
	); err != nil {
		return nil, fmt.Errorf("update peer username: %w", err)
	}

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit set-username tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// RevokeNode removes nodeID (cascading its allocations) and permanently
// records its WireGuard public key in revoked_keys inside one SQLite tx.
func (s *SQLiteStore) RevokeNode(nodeID uint64) (*rcnpb.SignedKeyTable, error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin revoke tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	var oldKey []byte
	err = tx.QueryRow("SELECT wg_public_key FROM peers WHERE node_id = ?", int64(nodeID)).Scan(&oldKey)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	if err != nil {
		return nil, fmt.Errorf("load peer key for revocation: %w", err)
	}

	if _, err := tx.Exec("DELETE FROM peers WHERE node_id = ?", int64(nodeID)); err != nil {
		return nil, fmt.Errorf("delete revoked peer: %w", err)
	}

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	var oldKeyArr [keytable.WGKeySize]byte
	if len(oldKey) != keytable.WGKeySize {
		return nil, fmt.Errorf("corrupt peer wg_public_key length %d", len(oldKey))
	}
	copy(oldKeyArr[:], oldKey)

	revCert, err := crdt.SignRevocationCert(s.signer, oldKeyArr, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if _, err := tx.Exec(
		"INSERT INTO revoked_keys (wg_public_key, revoked_epoch, revoked_at_unix) VALUES (?, ?, ?)",
		oldKey, int64(newEpoch), ts.Unix(),
	); err != nil {
		return nil, fmt.Errorf("insert revoked key: %w", err)
	}
	if _, err := tx.Exec(
		"INSERT OR REPLACE INTO revocation_certs (wg_public_key, revoked_epoch, revoked_at_unix, key_id, ecdsa_sig, mldsa_sig) VALUES (?, ?, ?, ?, ?, ?)",
		oldKey, int64(revCert.RevokedEpoch), revCert.RevokedAtUnix, revCert.KeyID, revCert.ECDSASig, revCert.MLDSASig,
	); err != nil {
		return nil, fmt.Errorf("insert revocation cert: %w", err)
	}

	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit revoke tx: %w", err)
	}
	committed = true
	s.markPendingRaftIndexCommittedLocked()
	if _, err := s.revocations.AddVerified(s.verifier, revCert); err != nil {
		return nil, err
	}
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// RotateKey atomically replaces nodeID's WireGuard public key with a fresh
// never-before-used key and permanently revokes the previous key.
func (s *SQLiteStore) RotateKey(nodeID uint64, newWGPubKey [keytable.WGKeySize]byte) (*rcnpb.SignedKeyTable, error) {
	if err := keytable.ValidateWGPublicKey(newWGPubKey[:]); err != nil {
		return nil, err
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin rotate-key tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	var oldKey []byte
	err = tx.QueryRow("SELECT wg_public_key FROM peers WHERE node_id = ?", int64(nodeID)).Scan(&oldKey)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	if err != nil {
		return nil, fmt.Errorf("load peer key for rotation: %w", err)
	}

	keyUsed, err := rowExistsTx(tx, "SELECT 1 FROM ever_keys WHERE wg_public_key = ?", newWGPubKey[:])
	if err != nil {
		return nil, fmt.Errorf("check ever_keys: %w", err)
	}
	if keyUsed {
		return nil, ErrKeyAlreadyUsed
	}

	if _, err := tx.Exec("UPDATE peers SET wg_public_key = ? WHERE node_id = ?", newWGPubKey[:], int64(nodeID)); err != nil {
		return nil, fmt.Errorf("update peer wg_public_key: %w", err)
	}
	if _, err := tx.Exec("INSERT INTO ever_keys (wg_public_key) VALUES (?)", newWGPubKey[:]); err != nil {
		return nil, fmt.Errorf("insert rotated key into ever_keys: %w", err)
	}

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	var oldKeyArr [keytable.WGKeySize]byte
	if len(oldKey) != keytable.WGKeySize {
		return nil, fmt.Errorf("corrupt peer wg_public_key length %d", len(oldKey))
	}
	copy(oldKeyArr[:], oldKey)

	revCert, err := crdt.SignRevocationCert(s.signer, oldKeyArr, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if _, err := tx.Exec(
		"INSERT INTO revoked_keys (wg_public_key, revoked_epoch, revoked_at_unix) VALUES (?, ?, ?)",
		oldKey, int64(newEpoch), ts.Unix(),
	); err != nil {
		return nil, fmt.Errorf("insert rotated-out key into revoked_keys: %w", err)
	}
	if _, err := tx.Exec(
		"INSERT OR REPLACE INTO revocation_certs (wg_public_key, revoked_epoch, revoked_at_unix, key_id, ecdsa_sig, mldsa_sig) VALUES (?, ?, ?, ?, ?, ?)",
		oldKey, int64(revCert.RevokedEpoch), revCert.RevokedAtUnix, revCert.KeyID, revCert.ECDSASig, revCert.MLDSASig,
	); err != nil {
		return nil, fmt.Errorf("insert rotated-out revocation cert: %w", err)
	}

	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit rotate-key tx: %w", err)
	}
	committed = true
	s.markPendingRaftIndexCommittedLocked()
	if _, err := s.revocations.AddVerified(s.verifier, revCert); err != nil {
		return nil, err
	}
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// RefreshLease advances the epoch and persists a freshly signed KeyTable lease.
func (s *SQLiteStore) RefreshLease() (*rcnpb.SignedKeyTable, error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin refresh-lease tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	newEpoch, err := s.nextEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	ts := s.now().UTC().Truncate(time.Second)
	cand, err := s.signAndPersistMetaTx(tx, newEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit refresh-lease tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// BumpEpoch jumps the persisted KeyTable epoch straight to minEpoch and commits
// a freshly signed [now, now+leaseTTL] KeyTable atomically. It is intended for
// disaster recovery after restoring a stale SQLite backup so fleet endpoints
// that already observed a higher epoch can converge without breaking
// anti-rollback. Returns ErrInvalidInput if minEpoch <= current epoch.
func (s *SQLiteStore) BumpEpoch(minEpoch uint64) (*rcnpb.SignedKeyTable, error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	tx, err := s.beginImmediate()
	if err != nil {
		return nil, fmt.Errorf("begin bump-epoch tx: %w", err)
	}
	committed := false
	defer rollbackOnError(tx, &committed)

	curEpoch, err := s.currentEpochAndSyncTx(tx)
	if err != nil {
		return nil, err
	}
	if minEpoch <= curEpoch {
		return nil, fmt.Errorf("%w: target epoch %d must exceed current epoch %d", ErrInvalidInput, minEpoch, curEpoch)
	}

	ts := s.now().UTC().Truncate(time.Second)
	cand, err := s.signAndPersistMetaTx(tx, minEpoch, ts)
	if err != nil {
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, fmt.Errorf("commit bump-epoch tx: %w", err)
	}
	committed = true
	s.publishCommittedLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// Latest returns a defensive copy of the most recently committed SignedKeyTable.
func (s *SQLiteStore) Latest() *rcnpb.SignedKeyTable {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return cloneSignedKeyTable(s.latest)
}

// LatestEpoch returns the epoch of the most recently committed KeyTable in O(1)
// without cloning or unmarshaling the protobuf payload.
func (s *SQLiteStore) LatestEpoch() uint64 {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.epoch
}

// DeltaSince returns a defensive copy of the signed incremental delta starting
// at baseEpoch if it is still present in the bounded delta ring buffer.
func (s *SQLiteStore) DeltaSince(baseEpoch uint64) (*rcnpb.SignedKeyTableDelta, bool) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.deltas.get(baseEpoch)
}

// GetPeerMLKEMKey looks up an active non-revoked peer in SQLite by nodeID (or
// by wgPubKey when nodeID == 0) and returns its registered 1,568-byte
// ML-KEM-1024 encapsulation key and 32-byte SHA-256 commitment.
func (s *SQLiteStore) GetPeerMLKEMKey(nodeID uint64, wgPubKey []byte) (resolvedNodeID uint64, mlkemPubKey []byte, commitment []byte, err error) {
	if err := validatePeerMLKEMLookupArgs(nodeID, wgPubKey); err != nil {
		return 0, nil, nil, err
	}

	s.mu.RLock()
	defer s.mu.RUnlock()

	var (
		nidInt      int64
		dbWGKey     []byte
		mlkemPub    []byte
		mlkemCommit []byte
	)
	if nodeID != 0 {
		err = s.db.QueryRow(
			"SELECT node_id, wg_public_key, mlkem_public_key, mlkem_pubkey_sha256 FROM peers WHERE node_id = ?",
			int64(nodeID),
		).Scan(&nidInt, &dbWGKey, &mlkemPub, &mlkemCommit)
		if errors.Is(err, sql.ErrNoRows) {
			return 0, nil, nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
		}
		if err != nil {
			return 0, nil, nil, fmt.Errorf("query peer mlkem key: %w", err)
		}
		if len(wgPubKey) == keytable.WGKeySize && !bytes.Equal(dbWGKey, wgPubKey) {
			return 0, nil, nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
		}
	} else {
		err = s.db.QueryRow(
			"SELECT node_id, wg_public_key, mlkem_public_key, mlkem_pubkey_sha256 FROM peers WHERE wg_public_key = ?",
			wgPubKey,
		).Scan(&nidInt, &dbWGKey, &mlkemPub, &mlkemCommit)
		if errors.Is(err, sql.ErrNoRows) {
			return 0, nil, nil, ErrNodeNotFound
		}
		if err != nil {
			return 0, nil, nil, fmt.Errorf("query peer mlkem key by wg key: %w", err)
		}
	}

	resolved := uint64(nidInt)
	if len(mlkemPub) == 0 {
		return 0, nil, nil, fmt.Errorf("%w: node %d", ErrMLKEMKeyNotRegistered, resolved)
	}
	return resolved, append([]byte(nil), mlkemPub...), append([]byte(nil), mlkemCommit...), nil
}

// IsRevoked reports whether wgPubKey was permanently revoked.
func (s *SQLiteStore) IsRevoked(wgPubKey [keytable.WGKeySize]byte) (epoch uint64, revokedAt time.Time, ok bool) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	var epInt, revUnix int64
	err := s.db.QueryRow(
		"SELECT revoked_epoch, revoked_at_unix FROM revoked_keys WHERE wg_public_key = ?",
		wgPubKey[:],
	).Scan(&epInt, &revUnix)
	if err != nil {
		return 0, time.Time{}, false
	}
	return uint64(epInt), time.Unix(revUnix, 0).UTC(), true
}

// ListPeers returns all currently enrolled peers sorted by NodeId ascending
// from a consistent read-only SQLite snapshot transaction.
func (s *SQLiteStore) ListPeers() ([]*rcnpb.PeerRecord, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	tx, err := s.db.BeginTx(context.Background(), &sql.TxOptions{ReadOnly: true})
	if err != nil {
		return nil, fmt.Errorf("begin list-peers tx: %w", err)
	}
	defer func() {
		_ = tx.Rollback() // Read-only snapshot transaction cleanup.
	}()

	return loadPeersQuerier(tx)
}

// ListRevoked returns all permanently revoked keys sorted by epoch ascending.
func (s *SQLiteStore) ListRevoked() ([]RevocationRecord, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	rows, err := s.db.Query("SELECT wg_public_key, revoked_epoch, revoked_at_unix FROM revoked_keys")
	if err != nil {
		return nil, fmt.Errorf("query revoked_keys: %w", err)
	}
	defer func() {
		_ = rows.Close() // Read-only rows close.
	}()

	var out []RevocationRecord
	for rows.Next() {
		var keyBytes []byte
		var epInt, revUnix int64
		if err := rows.Scan(&keyBytes, &epInt, &revUnix); err != nil {
			return nil, fmt.Errorf("scan revoked_keys: %w", err)
		}
		if len(keyBytes) != keytable.WGKeySize {
			return nil, fmt.Errorf("corrupt revoked key length %d", len(keyBytes))
		}
		var rec RevocationRecord
		copy(rec.WGPublicKey[:], keyBytes)
		rec.Epoch = uint64(epInt)
		rec.RevokedAt = time.Unix(revUnix, 0).UTC()
		out = append(out, rec)
	}
	if err := rows.Err(); err != nil {
		return nil, fmt.Errorf("iterate revoked_keys: %w", err)
	}
	sortRevocations(out)
	return out, nil
}

// RevocationCerts returns all authority-signed revocation certificates stored
// in the store's RevocationGSet CRDT, deterministically sorted.
func (s *SQLiteStore) RevocationCerts() []*crdt.RevocationCertificate {
	return s.revocations.Certificates()
}

// UpdateLocatorCRDT updates a peer's STUN underlay locator in the store's
// LocatorLWWMap CRDT without bumping the global KeyTable epoch.
func (s *SQLiteStore) UpdateLocatorCRDT(loc crdt.Locator) bool {
	return s.locators.Upsert(loc)
}

// Locators returns the store's concurrency-safe LocatorLWWMap CRDT.
func (s *SQLiteStore) Locators() *crdt.LocatorLWWMap {
	return s.locators
}

// TrySubscribe registers a non-blocking latest-wins snapshot channel notified
// after every committed KeyTable mutation, returning ErrTooManySubscribers if
// the store's concurrent subscriber cap has been reached.
func (s *SQLiteStore) TrySubscribe() (<-chan *rcnpb.SignedKeyTable, func(), error) {
	return s.subs.trySubscribe()
}

// Subscribe registers a non-blocking latest-wins snapshot channel notified
// after every committed KeyTable mutation. Callers MUST invoke the returned
// unsubscribe function when finished. If the subscriber cap is reached, a
// closed channel and no-op unsubscribe function are returned.
func (s *SQLiteStore) Subscribe() (<-chan *rcnpb.SignedKeyTable, func()) {
	return s.subs.subscribe()
}

// SubscribeInternal registers a cap-exempt non-blocking latest-wins snapshot
// channel for trusted internal subsystems (such as embedded DNS sync) so
// external watch stream floods cannot starve internal updates. Callers MUST
// invoke the returned unsubscribe function when finished.
func (s *SQLiteStore) SubscribeInternal() (<-chan *rcnpb.SignedKeyTable, func()) {
	return s.subs.subscribeInternal()
}

// Close closes all active subscriber channels and the underlying SQLite handle.
func (s *SQLiteStore) Close() error {
	s.subs.closeAll()
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.db.Close()
}

// RaftLastApplied returns the highest Raft log index durably committed inside
// coord.db's raft_meta table (0 if none has been recorded yet).
func (s *SQLiteStore) RaftLastApplied() (uint64, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	var idx int64
	err := s.db.QueryRow("SELECT last_applied FROM raft_meta WHERE id = 1").Scan(&idx)
	if errors.Is(err, sql.ErrNoRows) {
		return 0, nil
	}
	if err != nil {
		return 0, fmt.Errorf("load raft_meta last_applied: %w", err)
	}
	if idx < 0 {
		return 0, fmt.Errorf("corrupt negative raft_meta last_applied %d", idx)
	}
	return uint64(idx), nil
}

// SetPendingRaftIndex arms the next committed SQLiteStore transaction to
// atomically persist index in raft_meta.last_applied inside the same SQLite
// transaction as the state mutation.
func (s *SQLiteStore) SetPendingRaftIndex(index uint64) {
	s.mu.Lock()
	s.pendingRaftIndex = index
	s.pendingRaftSaved = false
	s.mu.Unlock()
}

// ClearPendingRaftIndex disarms pending Raft index tracking and reports
// whether the armed index was atomically persisted by a committed transaction.
func (s *SQLiteStore) ClearPendingRaftIndex() bool {
	s.mu.Lock()
	saved := s.pendingRaftSaved
	s.pendingRaftIndex = 0
	s.pendingRaftSaved = false
	s.mu.Unlock()
	return saved
}

// SaveRaftLastApplied durably records index in raft_meta.last_applied for
// committed Raft entries that did not commit a store mutation transaction
// (for example, domain-level rejected commands or no-ops).
func (s *SQLiteStore) SaveRaftLastApplied(index uint64) error {
	s.mu.Lock()
	defer s.mu.Unlock()

	if _, err := s.db.Exec(
		`INSERT INTO raft_meta (id, last_applied) VALUES (1, ?)
		 ON CONFLICT(id) DO UPDATE SET last_applied = MAX(last_applied, excluded.last_applied)`,
		int64(index),
	); err != nil {
		return fmt.Errorf("save raft_meta last_applied %d: %w", index, err)
	}
	if index > s.raftLastApplied {
		s.raftLastApplied = index
	}
	return nil
}

func (s *SQLiteStore) recordPendingRaftIndexTx(tx sqlTx) error {
	if s.pendingRaftIndex == 0 {
		return nil
	}
	if _, err := tx.Exec(
		`INSERT INTO raft_meta (id, last_applied) VALUES (1, ?)
		 ON CONFLICT(id) DO UPDATE SET last_applied = MAX(last_applied, excluded.last_applied)`,
		int64(s.pendingRaftIndex),
	); err != nil {
		return fmt.Errorf("persist raft_meta last_applied %d: %w", s.pendingRaftIndex, err)
	}
	return nil
}

func (s *SQLiteStore) markPendingRaftIndexCommittedLocked() {
	if s.pendingRaftIndex > 0 {
		if s.pendingRaftIndex > s.raftLastApplied {
			s.raftLastApplied = s.pendingRaftIndex
		}
		s.pendingRaftSaved = true
	}
}

// currentEpochAndSyncTx returns max(s.epoch, meta.epoch) inside tx and loads
// any externally committed revocation certificates when another process (such
// as rcn-noc) has advanced SQLite since this store last synchronized.
func (s *SQLiteStore) currentEpochAndSyncTx(tx sqlTx) (uint64, error) {
	var epochInt int64
	if err := tx.QueryRow("SELECT epoch FROM meta WHERE id = 1").Scan(&epochInt); err != nil {
		return 0, fmt.Errorf("load persisted meta epoch: %w", err)
	}
	if epochInt < 0 {
		return 0, fmt.Errorf("corrupt negative persisted meta epoch %d", epochInt)
	}
	diskEpoch := uint64(epochInt)
	if diskEpoch > s.epoch {
		if err := s.loadRevocationCertsTx(tx); err != nil {
			return 0, err
		}
		return diskEpoch, nil
	}
	return s.epoch, nil
}

func (s *SQLiteStore) nextEpochAndSyncTx(tx sqlTx) (uint64, error) {
	cur, err := s.currentEpochAndSyncTx(tx)
	if err != nil {
		return 0, err
	}
	return cur + 1, nil
}

func (s *SQLiteStore) signAndPersistMetaTx(tx sqlTx, newEpoch uint64, ts time.Time) (signedCandidate, error) {
	peers, err := loadPeersQuerier(tx)
	if err != nil {
		return signedCandidate{}, err
	}
	kt := &rcnpb.KeyTable{
		Epoch:         newEpoch,
		IssuedAtUnix:  ts.Unix(),
		ExpiresAtUnix: ts.Add(s.leaseTTL).Unix(),
		Peers:         peers,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}
	if s.compactBroadcast {
		kt = keytable.CompactKeyTable(kt)
	}
	signed, err := s.signer.SignKeyTable(kt)
	if err != nil {
		return signedCandidate{}, err
	}
	delta, err := keytable.ComputeDelta(s.latestKT, kt)
	if err != nil {
		return signedCandidate{}, fmt.Errorf("compute key table delta: %w", err)
	}
	signedDelta, err := s.signer.SignKeyTableDelta(delta)
	if err != nil {
		return signedCandidate{}, fmt.Errorf("sign key table delta: %w", err)
	}
	pbBytes, err := proto.Marshal(signed)
	if err != nil {
		return signedCandidate{}, fmt.Errorf("marshal signed key table: %w", err)
	}
	if _, err := tx.Exec("UPDATE meta SET epoch = ?, latest_signed_pb = ? WHERE id = 1", int64(newEpoch), pbBytes); err != nil {
		return signedCandidate{}, fmt.Errorf("update meta: %w", err)
	}
	if err := s.recordPendingRaftIndexTx(tx); err != nil {
		return signedCandidate{}, err
	}
	return signedCandidate{
		epoch:       newEpoch,
		ts:          ts,
		kt:          kt,
		signed:      signed,
		signedDelta: signedDelta,
	}, nil
}

func (s *SQLiteStore) publishCommittedLocked(c signedCandidate) {
	s.markPendingRaftIndexCommittedLocked()
	baseEpoch := s.epoch
	s.epoch = c.epoch
	s.latest = c.signed
	s.latestKT = c.kt
	s.deltas.put(baseEpoch, c.signedDelta)
}

type sqlQuerier interface {
	Query(query string, args ...any) (*sql.Rows, error)
}

type sqlTx interface {
	sqlQuerier
	Exec(query string, args ...any) (sql.Result, error)
	QueryRow(query string, args ...any) *sql.Row
	Commit() error
	Rollback() error
}

type immediateTx struct {
	ctx  context.Context
	conn *sql.Conn
	done bool
}

func (s *SQLiteStore) beginImmediate() (*immediateTx, error) {
	ctx := context.Background()
	conn, err := s.db.Conn(ctx)
	if err != nil {
		return nil, err
	}
	if _, err := conn.ExecContext(ctx, "BEGIN IMMEDIATE"); err != nil {
		_ = conn.Close() // Best-effort release on BEGIN IMMEDIATE error.
		return nil, err
	}
	return &immediateTx{ctx: ctx, conn: conn}, nil
}

func (t *immediateTx) Exec(query string, args ...any) (sql.Result, error) {
	return t.conn.ExecContext(t.ctx, query, args...)
}

func (t *immediateTx) Query(query string, args ...any) (*sql.Rows, error) {
	return t.conn.QueryContext(t.ctx, query, args...)
}

func (t *immediateTx) QueryRow(query string, args ...any) *sql.Row {
	return t.conn.QueryRowContext(t.ctx, query, args...)
}

func (t *immediateTx) Commit() error {
	if t.done {
		return sql.ErrTxDone
	}
	t.done = true
	_, err := t.conn.ExecContext(t.ctx, "COMMIT")
	if err != nil {
		_, _ = t.conn.ExecContext(t.ctx, "ROLLBACK") // Best-effort cleanup before returning conn to pool.
	}
	closeErr := t.conn.Close()
	if err != nil {
		return err
	}
	return closeErr
}

func (t *immediateTx) Rollback() error {
	if t.done {
		return sql.ErrTxDone
	}
	t.done = true
	_, err := t.conn.ExecContext(t.ctx, "ROLLBACK")
	closeErr := t.conn.Close()
	if err != nil {
		return err
	}
	return closeErr
}

func loadPeersQuerier(q sqlQuerier) ([]*rcnpb.PeerRecord, error) {
	peerRows, err := q.Query(
		"SELECT node_id, wg_public_key, mgmt_ip, underlays_json, relay_region, mlkem_pubkey_sha256, mlkem_public_key, username FROM peers",
	)
	if err != nil {
		return nil, fmt.Errorf("query peers: %w", err)
	}
	defer func() {
		_ = peerRows.Close() // Read-only rows close.
	}()

	byNode := make(map[uint64]*rcnpb.PeerRecord)
	var peers []*rcnpb.PeerRecord
	for peerRows.Next() {
		var nidInt, mgmtInt int64
		var wgKey, mlkemCommit, mlkemPub []byte
		var underlaysRaw, relayRegion, username string
		if err := peerRows.Scan(&nidInt, &wgKey, &mgmtInt, &underlaysRaw, &relayRegion, &mlkemCommit, &mlkemPub, &username); err != nil {
			return nil, fmt.Errorf("scan peer: %w", err)
		}
		underlays, err := unmarshalUnderlays(underlaysRaw)
		if err != nil {
			return nil, err
		}
		nid := uint64(nidInt)
		rec := &rcnpb.PeerRecord{
			NodeId:            nid,
			WgPublicKey:       append([]byte(nil), wgKey...),
			MgmtIp:            &rcnpb.Ipv4Address{Address: uint32(mgmtInt)},
			UnderlayEndpoints: underlays,
			RelayRegion:       relayRegion,
			Username:          username,
		}
		if len(mlkemCommit) > 0 {
			rec.MlkemPubkeySha256 = append([]byte(nil), mlkemCommit...)
		}
		if len(mlkemPub) > 0 {
			rec.MlkemPublicKey = append([]byte(nil), mlkemPub...)
			rec.MlkemKeyRegistered = true
		}
		byNode[nid] = rec
		peers = append(peers, rec)
	}
	if err := peerRows.Err(); err != nil {
		return nil, fmt.Errorf("iterate peers: %w", err)
	}

	allocRows, err := q.Query("SELECT client_ip, node_id FROM allocations ORDER BY client_ip ASC")
	if err != nil {
		return nil, fmt.Errorf("query allocations for key table: %w", err)
	}
	defer func() {
		_ = allocRows.Close() // Read-only rows close.
	}()

	for allocRows.Next() {
		var cipInt, nidInt int64
		if err := allocRows.Scan(&cipInt, &nidInt); err != nil {
			return nil, fmt.Errorf("scan allocation for key table: %w", err)
		}
		if peer, ok := byNode[uint64(nidInt)]; ok {
			peer.ClientIps = append(peer.ClientIps, &rcnpb.Ipv4Address{Address: uint32(cipInt)})
		}
	}
	if err := allocRows.Err(); err != nil {
		return nil, fmt.Errorf("iterate allocations for key table: %w", err)
	}

	slices.SortFunc(peers, func(a, b *rcnpb.PeerRecord) int {
		return cmp.Compare(a.NodeId, b.NodeId)
	})
	return peers, nil
}

func findLowestUnusedClientIPTx(tx sqlQuerier) (uint32, error) {
	rows, err := tx.Query(
		"SELECT client_ip FROM allocations WHERE client_ip >= ? AND client_ip <= ? ORDER BY client_ip ASC",
		int64(firstClientHostIP), int64(lastClientHostIP),
	)
	if err != nil {
		return 0, fmt.Errorf("scan allocated client IPs: %w", err)
	}
	defer func() {
		_ = rows.Close() // Read-only rows close.
	}()

	candidate := firstClientHostIP
	for rows.Next() {
		var usedInt int64
		if err := rows.Scan(&usedInt); err != nil {
			return 0, fmt.Errorf("scan client_ip: %w", err)
		}
		used := uint32(usedInt)
		if used == candidate {
			candidate++
			continue
		}
		if used > candidate {
			break
		}
	}
	if err := rows.Err(); err != nil {
		return 0, fmt.Errorf("iterate allocated client IPs: %w", err)
	}
	if candidate > lastClientHostIP {
		return 0, ErrSubnetExhausted
	}
	return candidate, nil
}

func ensurePeersColumnsTx(tx sqlTx) error {
	rows, err := tx.Query("PRAGMA table_info(peers)")
	if err != nil {
		return fmt.Errorf("inspect peers columns: %w", err)
	}
	cols := make(map[string]bool)
	for rows.Next() {
		var cid int
		var name, colType string
		var notNull, pk int
		var dflt sql.NullString
		if err := rows.Scan(&cid, &name, &colType, &notNull, &dflt, &pk); err != nil {
			_ = rows.Close() // Best-effort close on scan error.
			return fmt.Errorf("scan peers table_info: %w", err)
		}
		cols[name] = true
	}
	iterErr := rows.Err()
	_ = rows.Close() // Read-only pragma close before DDL alterations.
	if iterErr != nil {
		return fmt.Errorf("iterate peers table_info: %w", iterErr)
	}

	if !cols["mlkem_pubkey_sha256"] {
		if _, err := tx.Exec("ALTER TABLE peers ADD COLUMN mlkem_pubkey_sha256 BLOB NOT NULL DEFAULT X''"); err != nil {
			return fmt.Errorf("add mlkem_pubkey_sha256 column: %w", err)
		}
	}
	if !cols["mlkem_public_key"] {
		if _, err := tx.Exec("ALTER TABLE peers ADD COLUMN mlkem_public_key BLOB NOT NULL DEFAULT X''"); err != nil {
			return fmt.Errorf("add mlkem_public_key column: %w", err)
		}
	}
	if !cols["username"] {
		if _, err := tx.Exec("ALTER TABLE peers ADD COLUMN username TEXT NOT NULL DEFAULT ''"); err != nil {
			return fmt.Errorf("add username column: %w", err)
		}
	}
	return nil
}

func rowExistsTx(tx sqlTx, query string, args ...any) (bool, error) {
	var marker int
	err := tx.QueryRow(query, args...).Scan(&marker)
	if errors.Is(err, sql.ErrNoRows) {
		return false, nil
	}
	if err != nil {
		return false, err
	}
	return true, nil
}

func rollbackOnError(tx interface{ Rollback() error }, committed *bool) {
	if !*committed {
		_ = tx.Rollback() // Best-effort rollback on error path.
	}
}

func marshalUnderlays(in []*rcnpb.UnderlayEndpoint) (string, error) {
	items := make([]underlayJSON, len(in))
	for i, u := range in {
		items[i] = underlayJSON{Host: u.Host, Port: u.Port}
	}
	raw, err := json.Marshal(items)
	if err != nil {
		return "", fmt.Errorf("marshal underlays JSON: %w", err)
	}
	return string(raw), nil
}

func unmarshalUnderlays(raw string) ([]*rcnpb.UnderlayEndpoint, error) {
	if raw == "" || raw == "[]" || raw == "null" {
		return nil, nil
	}
	var items []underlayJSON
	if err := json.Unmarshal([]byte(raw), &items); err != nil {
		return nil, fmt.Errorf("unmarshal underlays JSON: %w", err)
	}
	if len(items) == 0 {
		return nil, nil
	}
	out := make([]*rcnpb.UnderlayEndpoint, len(items))
	for i, item := range items {
		out[i] = &rcnpb.UnderlayEndpoint{Host: item.Host, Port: item.Port}
	}
	return out, nil
}

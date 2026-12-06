package main

import (
	"bytes"
	"crypto/mlkem"
	"crypto/sha256"
	"encoding/base64"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

func testWGKeyB64(seed byte) string {
	k := make([]byte, keytable.WGKeySize)
	for i := range k {
		k[i] = seed + byte(i)
	}
	return base64.StdEncoding.EncodeToString(k)
}

func TestNOCFullCLILifecycleAndVerification(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	keyPath := filepath.Join(dir, "coord-v1.key.json")
	pubPath := filepath.Join(dir, "coord-v1.pub.json")
	dbPath := filepath.Join(dir, "coord.sqlite")

	execCLI := func(t *testing.T, args ...string) string {
		t.Helper()
		var stdout, stderr bytes.Buffer
		if err := run(args, &stdout, &stderr); err != nil {
			t.Fatalf("run(%v) error: %v (stderr=%q)", args, err, stderr.String())
		}
		return stdout.String()
	}

	// 1. gen-key
	out := execCLI(t, "gen-key", "--key-file", keyPath, "--pub-out", pubPath, "--key-id", "noc-test-v1")
	if !strings.Contains(out, "noc-test-v1") {
		t.Errorf("gen-key output = %q, want key ID", out)
	}

	// Refuses to overwrite existing key without --force.
	var errOut bytes.Buffer
	if err := run([]string{"gen-key", "--key-file", keyPath}, &bytes.Buffer{}, &errOut); err == nil {
		t.Error("gen-key without --force on existing key file = nil, want error")
	}

	// Load pinned public key bundle and create verifier.
	pinnedPub, err := keytable.LoadPublicKeyV1(pubPath)
	if err != nil {
		t.Fatalf("LoadPublicKeyV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pinnedPub)
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	// 2. enroll two peers
	wgKey1 := testWGKeyB64(1)
	wgKey2 := testWGKeyB64(2)
	execCLI(t, "enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "1",
		"--wg-pubkey-b64", wgKey1,
		"--mgmt-ip", "10.253.0.1",
		"--underlay", "198.51.100.1:51820",
		"--relay-region", "us-west",
	)
	execCLI(t, "enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "2",
		"--wg-pubkey-b64", wgKey2,
		"--mgmt-ip", "10.253.0.2",
		"--relay-region", "eu-central",
	)

	// 3. allocate (both automatic and explicit IP)
	allocOut1 := execCLI(t, "allocate", "--db", dbPath, "--key-file", keyPath, "--node-id", "1")
	if !strings.Contains(allocOut1, "10.128.0.1") {
		t.Errorf("allocate(auto) output = %q, want 10.128.0.1", allocOut1)
	}
	allocOut2 := execCLI(t, "allocate", "--db", dbPath, "--key-file", keyPath, "--node-id", "1", "--ip", "10.128.5.42")
	if !strings.Contains(allocOut2, "10.128.5.42") {
		t.Errorf("allocate(explicit) output = %q, want 10.128.5.42", allocOut2)
	}

	// 4. list-peers
	peersOut := execCLI(t, "list-peers", "--db", dbPath, "--key-file", keyPath)
	for _, want := range []string{"node=1", "mgmt=10.253.0.1", "10.128.0.1,10.128.5.42", "198.51.100.1:51820", "node=2", "mgmt=10.253.0.2"} {
		if !strings.Contains(peersOut, want) {
			t.Errorf("list-peers output missing %q:\n%s", want, peersOut)
		}
	}

	// 5. release explicit IP
	relOut := execCLI(t, "release", "--db", dbPath, "--key-file", keyPath, "--node-id", "1", "--ip", "10.128.5.42")
	if !strings.Contains(relOut, "10.128.5.42") {
		t.Errorf("release output = %q, want 10.128.5.42", relOut)
	}

	// 6. revoke node 2
	revOut := execCLI(t, "revoke", "--db", dbPath, "--key-file", keyPath, "--node-id", "2")
	if !strings.Contains(revOut, "revoked node 2") {
		t.Errorf("revoke output = %q, want 'revoked node 2'", revOut)
	}

	// 7. list-revoked
	listRevOut := execCLI(t, "list-revoked", "--db", dbPath, "--key-file", keyPath)
	if !strings.Contains(listRevOut, wgKey2) {
		t.Errorf("list-revoked output = %q, want revoked key %q", listRevOut, wgKey2)
	}

	// 8. Reopen the persisted SQLite DB and verify its SignedKeyTable with keytable.Verifier!
	signer, err := keytable.LoadSignerV1(keyPath)
	if err != nil {
		t.Fatalf("LoadSignerV1() error: %v", err)
	}
	st, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore() error: %v", err)
	}
	defer func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("store.Close() error: %v", closeErr)
		}
	}()

	kt, err := verifier.VerifySignedKeyTable(st.Latest(), time.Now().UTC(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(persisted DB) error: %v", err)
	}
	// Epochs: 1 (enroll 1), 2 (enroll 2), 3 (alloc auto), 4 (alloc explicit), 5 (release), 6 (revoke).
	if kt.Epoch != 6 {
		t.Errorf("verified epoch = %d, want 6", kt.Epoch)
	}
	if len(kt.Peers) != 1 || kt.Peers[0].NodeId != 1 {
		t.Fatalf("verified peers = %+v, want only node 1", kt.Peers)
	}
	if len(kt.Peers[0].ClientIps) != 1 || kt.Peers[0].ClientIps[0].Address != keytable.IPv4(10, 128, 0, 1) {
		t.Errorf("node 1 client_ips = %+v, want [10.128.0.1]", kt.Peers[0].ClientIps)
	}
}

func TestNOCErrors(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name string
		args []string
	}{
		{name: "no_args", args: nil},
		{name: "unknown_subcmd", args: []string{"bogus"}},
		{name: "gen_key_missing_path", args: []string{"gen-key"}},
		{name: "gen_key_bad_flag", args: []string{"gen-key", "--unknown-flag"}},
		{name: "enroll_bad_key", args: []string{"enroll", "--wg-pubkey-b64", "not-base64!!!"}},
		{name: "enroll_short_key", args: []string{"enroll", "--wg-pubkey-b64", base64.StdEncoding.EncodeToString([]byte{1, 2, 3})}},
		{name: "enroll_bad_ip", args: []string{"enroll", "--wg-pubkey-b64", testWGKeyB64(1), "--mgmt-ip", "not-an-ip"}},
		{name: "enroll_bad_underlay", args: []string{"enroll", "--wg-pubkey-b64", testWGKeyB64(1), "--mgmt-ip", "10.253.0.1", "--underlay", "no-port"}},
		{name: "enroll_bad_underlay_port", args: []string{"enroll", "--wg-pubkey-b64", testWGKeyB64(1), "--mgmt-ip", "10.253.0.1", "--underlay", "198.51.100.1:0"}},
		{name: "enroll_missing_db", args: []string{"enroll", "--wg-pubkey-b64", testWGKeyB64(1), "--mgmt-ip", "10.253.0.1"}},
		{name: "enroll_missing_key_file", args: []string{"enroll", "--db", "/tmp/x.db", "--wg-pubkey-b64", testWGKeyB64(1), "--mgmt-ip", "10.253.0.1"}},
		{name: "enroll_bad_mlkem_commit", args: []string{"enroll", "--wg-pubkey-b64", testWGKeyB64(1), "--mgmt-ip", "10.253.0.1", "--mlkem-sha256-b64", "not-base64!!!"}},
		{name: "enroll_short_mlkem_commit", args: []string{"enroll", "--wg-pubkey-b64", testWGKeyB64(1), "--mgmt-ip", "10.253.0.1", "--mlkem-sha256-b64", base64.StdEncoding.EncodeToString([]byte{1, 2, 3})}},
		{name: "enroll_bad_username", args: []string{"enroll", "--wg-pubkey-b64", testWGKeyB64(1), "--mgmt-ip", "10.253.0.1", "--username", "Bad_User"}},
		{name: "set_mlkem_commit_zero_node", args: []string{"set-mlkem-commit", "--node-id", "0", "--mlkem-sha256-b64", testWGKeyB64(1)}},
		{name: "set_mlkem_commit_missing_commit", args: []string{"set-mlkem-commit", "--node-id", "1"}},
		{name: "set_mlkem_commit_missing_db", args: []string{"set-mlkem-commit", "--node-id", "1", "--mlkem-sha256-b64", testWGKeyB64(1)}},
		{name: "set_username_zero_node", args: []string{"set-username", "--node-id", "0", "--username", "bob"}},
		{name: "set_username_invalid", args: []string{"set-username", "--node-id", "1", "--username", "-bob"}},
		{name: "set_username_missing_db", args: []string{"set-username", "--node-id", "1", "--username", "bob"}},
		{name: "revoke_zero_node", args: []string{"revoke", "--node-id", "0"}},
		{name: "revoke_missing_db", args: []string{"revoke", "--node-id", "1"}},
		{name: "allocate_zero_node", args: []string{"allocate", "--node-id", "0"}},
		{name: "allocate_missing_db", args: []string{"allocate", "--node-id", "1"}},
		{name: "release_missing_ip", args: []string{"release", "--node-id", "1"}},
		{name: "release_zero_node", args: []string{"release", "--node-id", "0", "--ip", "10.128.0.1"}},
		{name: "bump_epoch_missing_to", args: []string{"bump-epoch"}},
		{name: "bump_epoch_zero_to", args: []string{"bump-epoch", "--to", "0"}},
		{name: "bump_epoch_missing_db", args: []string{"bump-epoch", "--to", "100"}},
		{name: "list_peers_missing_db", args: []string{"list-peers"}},
		{name: "list_revoked_missing_db", args: []string{"list-revoked"}},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			var stdout, stderr bytes.Buffer
			if err := run(tc.args, &stdout, &stderr); err == nil {
				t.Errorf("run(%v) = nil, want error", tc.args)
			}
		})
	}
}

func TestNOCMLKEMCommitmentEnrollmentAndSubcommand(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	keyPath := filepath.Join(dir, "coord-v1.key.json")
	pubPath := filepath.Join(dir, "coord-v1.pub.json")
	dbPath := filepath.Join(dir, "coord.sqlite")

	execCLI := func(t *testing.T, args ...string) string {
		t.Helper()
		var stdout, stderr bytes.Buffer
		if err := run(args, &stdout, &stderr); err != nil {
			t.Fatalf("run(%v) error: %v (stderr=%q)", args, err, stderr.String())
		}
		return stdout.String()
	}

	execCLI(t, "gen-key", "--key-file", keyPath, "--pub-out", pubPath, "--key-id", "noc-mlkem-v1")

	dk1, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024(1) error: %v", err)
	}
	dk2, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024(2) error: %v", err)
	}
	commit1 := sha256.Sum256(dk1.EncapsulationKey().Bytes())
	commit2 := sha256.Sum256(dk2.EncapsulationKey().Bytes())
	commit1B64 := base64.StdEncoding.EncodeToString(commit1[:])
	commit2B64 := base64.StdEncoding.EncodeToString(commit2[:])

	// Node 1 enrolled directly with --mlkem-sha256-b64.
	execCLI(t, "enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "1",
		"--wg-pubkey-b64", testWGKeyB64(10),
		"--mgmt-ip", "10.253.1.1",
		"--mlkem-sha256-b64", commit1B64,
	)

	// Node 2 enrolled without commitment, then updated via set-mlkem-commit.
	execCLI(t, "enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "2",
		"--wg-pubkey-b64", testWGKeyB64(20),
		"--mgmt-ip", "10.253.1.2",
	)
	commitOut := execCLI(t, "set-mlkem-commit",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "2",
		"--mlkem-sha256-b64", commit2B64,
	)
	if !strings.Contains(commitOut, commit2B64) {
		t.Errorf("set-mlkem-commit output = %q, want commitment %q", commitOut, commit2B64)
	}

	// Reopen SQLiteStore and verify signed KeyTable holds both commitments.
	signer, err := keytable.LoadSignerV1(keyPath)
	if err != nil {
		t.Fatalf("LoadSignerV1() error: %v", err)
	}
	pinnedPub, err := keytable.LoadPublicKeyV1(pubPath)
	if err != nil {
		t.Fatalf("LoadPublicKeyV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pinnedPub)
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	st, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore() error: %v", err)
	}
	defer func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("store.Close() error: %v", closeErr)
		}
	}()

	kt, err := verifier.VerifySignedKeyTable(st.Latest(), time.Now().UTC(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable() error: %v", err)
	}
	if len(kt.Peers) != 2 {
		t.Fatalf("verified peers len = %d, want 2", len(kt.Peers))
	}
	if !bytes.Equal(kt.Peers[0].MlkemPubkeySha256, commit1[:]) {
		t.Errorf("node 1 mlkem_pubkey_sha256 mismatch")
	}
	if !bytes.Equal(kt.Peers[1].MlkemPubkeySha256, commit2[:]) {
		t.Errorf("node 2 mlkem_pubkey_sha256 mismatch")
	}
}

func TestNOCUsernameEnrollmentAndSubcommand(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	keyPath := filepath.Join(dir, "coord-v1.key.json")
	pubPath := filepath.Join(dir, "coord-v1.pub.json")
	dbPath := filepath.Join(dir, "coord.sqlite")

	execCLI := func(t *testing.T, args ...string) string {
		t.Helper()
		var stdout, stderr bytes.Buffer
		if err := run(args, &stdout, &stderr); err != nil {
			t.Fatalf("run(%v) error: %v (stderr=%q)", args, err, stderr.String())
		}
		return stdout.String()
	}

	execCLI(t, "gen-key", "--key-file", keyPath, "--pub-out", pubPath, "--key-id", "noc-user-v1")

	// Node 1 enrolled directly with --username.
	execCLI(t, "enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "1",
		"--wg-pubkey-b64", testWGKeyB64(30),
		"--mgmt-ip", "10.253.2.1",
		"--username", "alice",
	)

	// Node 2 enrolled without username, then assigned via set-username.
	execCLI(t, "enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "2",
		"--wg-pubkey-b64", testWGKeyB64(31),
		"--mgmt-ip", "10.253.2.2",
	)

	// Duplicate username rejected.
	if err := run([]string{"set-username", "--db", dbPath, "--key-file", keyPath, "--node-id", "2", "--username", "alice"}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("set-username(duplicate alice) = nil, want error")
	}

	userOut := execCLI(t, "set-username",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "2",
		"--username", "bob",
	)
	if !strings.Contains(userOut, `username="bob"`) {
		t.Errorf("set-username output = %q, want username=\"bob\"", userOut)
	}

	peersOut := execCLI(t, "list-peers", "--db", dbPath, "--key-file", keyPath)
	for _, want := range []string{`username="alice"`, `username="bob"`} {
		if !strings.Contains(peersOut, want) {
			t.Errorf("list-peers output missing %q:\n%s", want, peersOut)
		}
	}

	// Clear node 1's username.
	clearOut := execCLI(t, "set-username",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "1",
		"--username", "",
	)
	if !strings.Contains(clearOut, `username=""`) {
		t.Errorf("set-username(clear) output = %q, want username=\"\"", clearOut)
	}

	signer, err := keytable.LoadSignerV1(keyPath)
	if err != nil {
		t.Fatalf("LoadSignerV1() error: %v", err)
	}
	pinnedPub, err := keytable.LoadPublicKeyV1(pubPath)
	if err != nil {
		t.Fatalf("LoadPublicKeyV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pinnedPub)
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	st, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore() error: %v", err)
	}
	defer func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("store.Close() error: %v", closeErr)
		}
	}()

	kt, err := verifier.VerifySignedKeyTable(st.Latest(), time.Now().UTC(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable() error: %v", err)
	}
	if len(kt.Peers) != 2 || kt.Peers[0].Username != "" || kt.Peers[1].Username != "bob" {
		t.Fatalf("verified peers = %+v, want node 1 empty and node 2 bob", kt.Peers)
	}
}

func TestNOCBumpEpochSubcommand(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	keyPath := filepath.Join(dir, "coord-v1.key.json")
	pubPath := filepath.Join(dir, "coord-v1.pub.json")
	dbPath := filepath.Join(dir, "coord.sqlite")

	execCLI := func(t *testing.T, args ...string) string {
		t.Helper()
		var stdout, stderr bytes.Buffer
		if err := run(args, &stdout, &stderr); err != nil {
			t.Fatalf("run(%v) error: %v (stderr=%q)", args, err, stderr.String())
		}
		return stdout.String()
	}

	execCLI(t, "gen-key", "--key-file", keyPath, "--pub-out", pubPath, "--key-id", "noc-bump-v1")
	execCLI(t, "enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "1",
		"--wg-pubkey-b64", testWGKeyB64(40),
		"--mgmt-ip", "10.253.3.1",
	)
	execCLI(t, "enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "2",
		"--wg-pubkey-b64", testWGKeyB64(41),
		"--mgmt-ip", "10.253.3.2",
	)

	// Target <= current epoch (2) must fail.
	if err := run([]string{"bump-epoch", "--db", dbPath, "--key-file", keyPath, "--to", "2"}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("bump-epoch --to 2 at epoch 2 = nil, want error")
	}

	out := execCLI(t, "bump-epoch", "--db", dbPath, "--key-file", keyPath, "--to", "100")
	if !strings.Contains(out, "bumped epoch to 100") {
		t.Errorf("bump-epoch output = %q, want 'bumped epoch to 100'", out)
	}

	// Reopen DB and verify signed KeyTable is valid at epoch 100 with both peers intact.
	signer, err := keytable.LoadSignerV1(keyPath)
	if err != nil {
		t.Fatalf("LoadSignerV1() error: %v", err)
	}
	pinnedPub, err := keytable.LoadPublicKeyV1(pubPath)
	if err != nil {
		t.Fatalf("LoadPublicKeyV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pinnedPub)
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	st, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore() error: %v", err)
	}
	defer func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("store.Close() error: %v", closeErr)
		}
	}()

	kt, err := verifier.VerifySignedKeyTable(st.Latest(), time.Now().UTC(), 2)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(100) error: %v", err)
	}
	if kt.Epoch != 100 || len(kt.Peers) != 2 {
		t.Fatalf("verified KeyTable = (epoch=%d, peers=%d), want (100, 2)", kt.Epoch, len(kt.Peers))
	}
}

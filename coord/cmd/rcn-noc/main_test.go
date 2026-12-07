package main

import (
	"bytes"
	"crypto/mlkem"
	"crypto/sha256"
	"crypto/sha512"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"retrocomp.network/coord/store"
	"retrocomp.network/endpoint/updater"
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
		{name: "enroll_all_zero_wg_key", args: []string{"enroll", "--wg-pubkey-b64", base64.StdEncoding.EncodeToString(make([]byte, keytable.WGKeySize))}},
		{name: "enroll_low_order_x25519_wg_key", args: []string{"enroll", "--wg-pubkey-b64", base64.StdEncoding.EncodeToString([]byte{
			0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
			0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
			0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
			0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		})}},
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
		{name: "sign_ota_missing_key", args: []string{"sign-ota", "--version", "v0.1.0", "--artifact", "/tmp/a.img.gz"}},
		{name: "sign_ota_missing_version", args: []string{"sign-ota", "--key-file", "/tmp/k.json", "--artifact", "/tmp/a.img.gz"}},
		{name: "sign_ota_missing_artifact", args: []string{"sign-ota", "--key-file", "/tmp/k.json", "--version", "v0.1.0"}},
		{name: "sign_ota_empty_out", args: []string{"sign-ota", "--key-file", "/tmp/k.json", "--version", "v0.1.0", "--artifact", "/tmp/a.img.gz", "--out", ""}},
		{name: "sign_ota_extra_arg", args: []string{"sign-ota", "--key-file", "/tmp/k.json", "--version", "v0.1.0", "--artifact", "/tmp/a.img.gz", "extra"}},
		{name: "sign_ota_bad_flag", args: []string{"sign-ota", "--unknown-flag"}},
		{name: "verify_ota_missing_pub", args: []string{"verify-ota", "--manifest", "/tmp/m.json", "--artifact", "/tmp/a.img.gz"}},
		{name: "verify_ota_missing_manifest", args: []string{"verify-ota", "--pub-file", "/tmp/p.json", "--artifact", "/tmp/a.img.gz"}},
		{name: "verify_ota_missing_artifact", args: []string{"verify-ota", "--pub-file", "/tmp/p.json", "--manifest", "/tmp/m.json"}},
		{name: "verify_ota_extra_arg", args: []string{"verify-ota", "--pub-file", "/tmp/p.json", "--manifest", "/tmp/m.json", "--artifact", "/tmp/a.img.gz", "extra"}},
		{name: "verify_ota_bad_flag", args: []string{"verify-ota", "--unknown-flag"}},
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

func TestNOCEnrollPrevalidatesDuplicateUsernameAndCommitment(t *testing.T) {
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

	execCLI(t, "gen-key", "--key-file", keyPath, "--pub-out", pubPath, "--key-id", "noc-atomic-v1")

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

	// Enroll node 1 with both ML-KEM commitment and username.
	execCLI(t, "enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "1",
		"--wg-pubkey-b64", testWGKeyB64(50),
		"--mgmt-ip", "10.253.5.1",
		"--mlkem-sha256-b64", commit1B64,
		"--username", "alice",
	)

	inspectState := func(t *testing.T) ([]*rcnpb.PeerRecord, uint64) {
		t.Helper()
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
		peers, err := st.ListPeers()
		if err != nil {
			t.Fatalf("ListPeers() error: %v", err)
		}
		epoch, err := extractSignedEpoch(st.Latest())
		if err != nil {
			t.Fatalf("extractSignedEpoch() error: %v", err)
		}
		return peers, epoch
	}

	peersBefore, epochBefore := inspectState(t)
	if len(peersBefore) != 1 || peersBefore[0].NodeId != 1 || epochBefore != 1 {
		t.Fatalf("initial state = (peers=%+v, epoch=%d), want only node 1 at single epoch 1", peersBefore, epochBefore)
	}

	// Attempt to enroll node 2 with duplicate username (and fresh commitment):
	// must fail cleanly WITHOUT committing node 2 or advancing epoch.
	err = run([]string{
		"enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "2",
		"--wg-pubkey-b64", testWGKeyB64(51),
		"--mgmt-ip", "10.253.5.2",
		"--mlkem-sha256-b64", commit2B64,
		"--username", "alice",
	}, &bytes.Buffer{}, &bytes.Buffer{})
	if !errors.Is(err, store.ErrUsernameInUse) {
		t.Fatalf("enroll(duplicate username) error = %v, want %v", err, store.ErrUsernameInUse)
	}
	peersAfterDupUser, epochAfterDupUser := inspectState(t)
	if len(peersAfterDupUser) != 1 || peersAfterDupUser[0].NodeId != 1 || epochAfterDupUser != epochBefore {
		t.Fatalf("state after duplicate username = (peers=%d epoch=%d), want unchanged (1, %d)",
			len(peersAfterDupUser), epochAfterDupUser, epochBefore)
	}

	// Attempt to enroll node 3 with duplicate ML-KEM commitment (and fresh username):
	// must fail cleanly WITHOUT committing node 3 or advancing epoch.
	err = run([]string{
		"enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "3",
		"--wg-pubkey-b64", testWGKeyB64(52),
		"--mgmt-ip", "10.253.5.3",
		"--mlkem-sha256-b64", commit1B64,
		"--username", "bob",
	}, &bytes.Buffer{}, &bytes.Buffer{})
	if !errors.Is(err, store.ErrCommitmentInUse) {
		t.Fatalf("enroll(duplicate commitment) error = %v, want %v", err, store.ErrCommitmentInUse)
	}
	peersAfterDupCommit, epochAfterDupCommit := inspectState(t)
	if len(peersAfterDupCommit) != 1 || peersAfterDupCommit[0].NodeId != 1 || epochAfterDupCommit != epochBefore {
		t.Fatalf("state after duplicate commitment = (peers=%d epoch=%d), want unchanged (1, %d)",
			len(peersAfterDupCommit), epochAfterDupCommit, epochBefore)
	}

	// Retrying node 2 with unique username and unique commitment succeeds cleanly in a single epoch.
	execCLI(t, "enroll",
		"--db", dbPath,
		"--key-file", keyPath,
		"--node-id", "2",
		"--wg-pubkey-b64", testWGKeyB64(51),
		"--mgmt-ip", "10.253.5.2",
		"--mlkem-sha256-b64", commit2B64,
		"--username", "bob",
	)
	peersFinal, epochFinal := inspectState(t)
	if epochFinal != 2 {
		t.Fatalf("final epoch = %d, want 2 (single atomic epoch per full enroll)", epochFinal)
	}
	if len(peersFinal) != 2 || peersFinal[1].NodeId != 2 || peersFinal[1].Username != "bob" || !bytes.Equal(peersFinal[1].MlkemPubkeySha256, commit2[:]) {
		t.Fatalf("final peers = %+v, want node 1 and node 2 (bob, commit2)", peersFinal)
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

func TestNOCSignAndVerifyOTARoundTrip(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	keyPath := filepath.Join(dir, "coord-v1.key")
	pubPath := filepath.Join(dir, "coord-v1.pub.json")
	artifactPath := filepath.Join(dir, "rcn_os_update.img.gz")
	manifestPath := filepath.Join(dir, "release-manifest.json")

	artifactBytes := []byte("synthetic rcn-os update image payload for OTA signing test")
	if err := os.WriteFile(artifactPath, artifactBytes, 0o644); err != nil {
		t.Fatalf("WriteFile(artifact) error: %v", err)
	}
	wantSum := sha512.Sum384(artifactBytes)
	wantHex := hex.EncodeToString(wantSum[:])

	execCLI := func(t *testing.T, args ...string) string {
		t.Helper()
		var stdout, stderr bytes.Buffer
		if err := run(args, &stdout, &stderr); err != nil {
			t.Fatalf("run(%v) error: %v (stderr=%q)", args, err, stderr.String())
		}
		return stdout.String()
	}

	// 1. Generate authority key pair.
	execCLI(t, "gen-key", "--key-file", keyPath, "--pub-out", pubPath, "--key-id", "ota-test-v1")

	// 2. Sign OTA artifact with default --artifact-name (filepath.Base).
	signOut := execCLI(t,
		"sign-ota",
		"--key-file", keyPath,
		"--version", "v0.1.0",
		"--artifact", artifactPath,
		"--out", manifestPath,
	)
	for _, want := range []string{
		`version="v0.1.0"`,
		`key_id="ota-test-v1"`,
		`artifact_name="rcn_os_update.img.gz"`,
		"size_bytes=58",
		"sha384_hex=" + wantHex,
		"out=" + manifestPath,
	} {
		if !strings.Contains(signOut, want) {
			t.Errorf("sign-ota output missing %q:\n%s", want, signOut)
		}
	}

	// Verify manifest file mode (0644) and trailing newline formatting.
	info, err := os.Stat(manifestPath)
	if err != nil {
		t.Fatalf("Stat(%q) error: %v", manifestPath, err)
	}
	if got := info.Mode().Perm(); got != 0o644 {
		t.Errorf("manifest permissions = %04o, want 0644", got)
	}
	rawManifest, err := os.ReadFile(manifestPath)
	if err != nil {
		t.Fatalf("ReadFile(%q) error: %v", manifestPath, err)
	}
	if len(rawManifest) == 0 || rawManifest[len(rawManifest)-1] != '\n' {
		t.Errorf("manifest JSON does not end with newline")
	}

	// 3. Verify OTA manifest and artifact round-trip.
	verifyOut := execCLI(t,
		"verify-ota",
		"--pub-file", pubPath,
		"--manifest", manifestPath,
		"--artifact", artifactPath,
	)
	for _, want := range []string{
		`version="v0.1.0"`,
		`key_id="ota-test-v1"`,
		`artifact_name="rcn_os_update.img.gz"`,
		"size_bytes=58",
		"sha384_hex=" + wantHex,
	} {
		if !strings.Contains(verifyOut, want) {
			t.Errorf("verify-ota output missing %q:\n%s", want, verifyOut)
		}
	}

	// 4. Sign with explicit --artifact-name override and verify.
	customManifestPath := filepath.Join(dir, "custom-manifest.json")
	customSignOut := execCLI(t,
		"sign-ota",
		"--key-file", keyPath,
		"--version", "v0.2.0",
		"--artifact", artifactPath,
		"--artifact-name", "rcn-os-rpi5-v0.2.0.img.gz",
		"--out", customManifestPath,
	)
	if !strings.Contains(customSignOut, `artifact_name="rcn-os-rpi5-v0.2.0.img.gz"`) {
		t.Errorf("sign-ota(custom artifact-name) output = %q, want custom artifact_name", customSignOut)
	}
	execCLI(t,
		"verify-ota",
		"--pub-file", pubPath,
		"--manifest", customManifestPath,
		"--artifact", artifactPath,
	)
}

func TestNOCVerifyOTATamperAndWrongKeyFailures(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	keyPath := filepath.Join(dir, "coord-v1.key")
	pubPath := filepath.Join(dir, "coord-v1.pub.json")
	wrongKeyIDKeyPath := filepath.Join(dir, "wrong-id.key")
	wrongKeyIDPubPath := filepath.Join(dir, "wrong-id.pub.json")
	sameIDWrongKeyPath := filepath.Join(dir, "same-id-wrong.key")
	sameIDWrongPubPath := filepath.Join(dir, "same-id-wrong.pub.json")
	artifactPath := filepath.Join(dir, "rcn_os_update.img.gz")
	manifestPath := filepath.Join(dir, "release-manifest.json")

	origArtifact := []byte("authentic rcn-os OTA image payload")
	if err := os.WriteFile(artifactPath, origArtifact, 0o644); err != nil {
		t.Fatalf("WriteFile(artifact) error: %v", err)
	}

	mustRun := func(args ...string) {
		t.Helper()
		var stdout, stderr bytes.Buffer
		if err := run(args, &stdout, &stderr); err != nil {
			t.Fatalf("run(%v) error: %v (stderr=%q)", args, err, stderr.String())
		}
	}

	mustRun("gen-key", "--key-file", keyPath, "--pub-out", pubPath, "--key-id", "ota-auth-v1")
	mustRun("gen-key", "--key-file", wrongKeyIDKeyPath, "--pub-out", wrongKeyIDPubPath, "--key-id", "other-authority-v1")
	mustRun("gen-key", "--key-file", sameIDWrongKeyPath, "--pub-out", sameIDWrongPubPath, "--key-id", "ota-auth-v1")
	mustRun("sign-ota", "--key-file", keyPath, "--version", "v1.0.0", "--artifact", artifactPath, "--out", manifestPath)

	rawManifest, err := os.ReadFile(manifestPath)
	if err != nil {
		t.Fatalf("ReadFile(manifest) error: %v", err)
	}

	writeModifiedManifest := func(t *testing.T, name string, mutate func(*updater.ReleaseManifest)) string {
		t.Helper()
		var m updater.ReleaseManifest
		if err := json.Unmarshal(rawManifest, &m); err != nil {
			t.Fatalf("json.Unmarshal(manifest) error: %v", err)
		}
		mutate(&m)
		outBytes, err := json.MarshalIndent(&m, "", "  ")
		if err != nil {
			t.Fatalf("json.MarshalIndent(manifest) error: %v", err)
		}
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, append(outBytes, '\n'), 0o644); err != nil {
			t.Fatalf("WriteFile(%q) error: %v", p, err)
		}
		return p
	}

	// Tampered artifact (same length, flipped byte).
	flippedBytes := append([]byte(nil), origArtifact...)
	flippedBytes[0] ^= 0xff
	flippedArtifactPath := filepath.Join(dir, "flipped.img.gz")
	if err := os.WriteFile(flippedArtifactPath, flippedBytes, 0o644); err != nil {
		t.Fatalf("WriteFile(flipped) error: %v", err)
	}

	// Tampered artifact (truncated).
	truncatedArtifactPath := filepath.Join(dir, "truncated.img.gz")
	if err := os.WriteFile(truncatedArtifactPath, origArtifact[:len(origArtifact)-1], 0o644); err != nil {
		t.Fatalf("WriteFile(truncated) error: %v", err)
	}

	// Tampered manifests.
	tamperedVersionPath := writeModifiedManifest(t, "tampered-version.json", func(m *updater.ReleaseManifest) {
		m.Version = "v1.0.1"
	})
	tamperedArtifactNamePath := writeModifiedManifest(t, "tampered-name.json", func(m *updater.ReleaseManifest) {
		m.ArtifactName = "evil.img.gz"
	})

	// Manifest with unknown JSON field (must be rejected strictly).
	unknownFieldPath := filepath.Join(dir, "unknown-field.json")
	unknownJSON := strings.Replace(string(rawManifest), "{", `{"unexpected": true,`, 1)
	if err := os.WriteFile(unknownFieldPath, []byte(unknownJSON), 0o644); err != nil {
		t.Fatalf("WriteFile(unknown-field) error: %v", err)
	}

	cases := []struct {
		name         string
		pubFile      string
		manifestFile string
		artifactFile string
		wantErr      error
	}{
		{
			name:         "tampered_artifact_hash",
			pubFile:      pubPath,
			manifestFile: manifestPath,
			artifactFile: flippedArtifactPath,
			wantErr:      updater.ErrHashMismatch,
		},
		{
			name:         "tampered_artifact_size",
			pubFile:      pubPath,
			manifestFile: manifestPath,
			artifactFile: truncatedArtifactPath,
			wantErr:      updater.ErrSizeMismatch,
		},
		{
			name:         "tampered_manifest_version",
			pubFile:      pubPath,
			manifestFile: tamperedVersionPath,
			artifactFile: artifactPath,
			wantErr:      keytable.ErrInvalidSignature,
		},
		{
			name:         "tampered_manifest_artifact_name",
			pubFile:      pubPath,
			manifestFile: tamperedArtifactNamePath,
			artifactFile: artifactPath,
			wantErr:      keytable.ErrInvalidSignature,
		},
		{
			name:         "manifest_unknown_field",
			pubFile:      pubPath,
			manifestFile: unknownFieldPath,
			artifactFile: artifactPath,
			wantErr:      updater.ErrInvalidManifest,
		},
		{
			name:         "wrong_pub_key_different_id",
			pubFile:      wrongKeyIDPubPath,
			manifestFile: manifestPath,
			artifactFile: artifactPath,
			wantErr:      keytable.ErrUnknownKeyID,
		},
		{
			name:         "wrong_pub_key_same_id",
			pubFile:      sameIDWrongPubPath,
			manifestFile: manifestPath,
			artifactFile: artifactPath,
			wantErr:      keytable.ErrInvalidSignature,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			var stdout, stderr bytes.Buffer
			err := run([]string{
				"verify-ota",
				"--pub-file", tc.pubFile,
				"--manifest", tc.manifestFile,
				"--artifact", tc.artifactFile,
			}, &stdout, &stderr)
			if err == nil {
				t.Fatalf("verify-ota(%s) = nil, want error %v", tc.name, tc.wantErr)
			}
			if !errors.Is(err, tc.wantErr) {
				t.Errorf("verify-ota(%s) error = %v, want errors.Is(_, %v)", tc.name, err, tc.wantErr)
			}
		})
	}
}

func TestNOCRejectsPositionalArguments(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name string
		args []string
	}{
		{
			name: "gen_key_extra",
			args: []string{"gen-key", "--key-file", "/tmp/k.json", "extra"},
		},
		{
			name: "enroll_trailing_extra",
			args: []string{"enroll", "--db", "/tmp/c.db", "--key-file", "/tmp/k.json", "--node-id", "1", "--wg-pubkey-b64", testWGKeyB64(1), "--mgmt-ip", "10.253.0.1", "extra"},
		},
		{
			name: "enroll_stray_token_hiding_flags",
			args: []string{"enroll", "--db", "/tmp/c.db", "-", "--username", "alice"},
		},
		{
			name: "set_mlkem_commit_extra",
			args: []string{"set-mlkem-commit", "--db", "/tmp/c.db", "--key-file", "/tmp/k.json", "--node-id", "1", "--mlkem-sha256-b64", testWGKeyB64(1), "extra"},
		},
		{
			name: "set_username_extra",
			args: []string{"set-username", "--db", "/tmp/c.db", "--key-file", "/tmp/k.json", "--node-id", "1", "--username", "alice", "extra"},
		},
		{
			name: "revoke_extra",
			args: []string{"revoke", "--db", "/tmp/c.db", "--key-file", "/tmp/k.json", "--node-id", "1", "extra"},
		},
		{
			name: "allocate_extra",
			args: []string{"allocate", "--db", "/tmp/c.db", "--key-file", "/tmp/k.json", "--node-id", "1", "extra"},
		},
		{
			name: "release_extra",
			args: []string{"release", "--db", "/tmp/c.db", "--key-file", "/tmp/k.json", "--node-id", "1", "--ip", "10.128.0.1", "extra"},
		},
		{
			name: "bump_epoch_extra",
			args: []string{"bump-epoch", "--db", "/tmp/c.db", "--key-file", "/tmp/k.json", "--to", "10", "extra"},
		},
		{
			name: "list_peers_extra",
			args: []string{"list-peers", "--db", "/tmp/c.db", "--key-file", "/tmp/k.json", "extra"},
		},
		{
			name: "list_revoked_extra",
			args: []string{"list-revoked", "--db", "/tmp/c.db", "--key-file", "/tmp/k.json", "extra"},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			var stdout, stderr bytes.Buffer
			err := run(tc.args, &stdout, &stderr)
			if err == nil || !strings.Contains(err.Error(), "unexpected positional arguments") {
				t.Fatalf("run(%v) err = %v, want unexpected positional arguments error", tc.args, err)
			}
		})
	}
}

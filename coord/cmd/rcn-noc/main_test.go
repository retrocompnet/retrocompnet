package main

import (
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/mlkem"
	"crypto/rand"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"database/sql"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"encoding/pem"
	"errors"
	"math/big"
	"net"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"syscall"
	"testing"
	"time"

	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/peer"

	"retrocomp.network/coord/auth"
	"retrocomp.network/coord/raft"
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
		{name: "backup_missing_db_path", args: []string{"backup", "--out", "/tmp/b.sqlite"}},
		{name: "backup_missing_out", args: []string{"backup", "--db-path", "/tmp/a.sqlite"}},
		{name: "backup_bad_flag", args: []string{"backup", "--unknown-flag"}},
		{name: "verify_db_missing_db_path", args: []string{"verify-db"}},
		{name: "verify_db_bad_flag", args: []string{"verify-db", "--unknown-flag"}},
		{name: "gen_ca_missing_cert_out", args: []string{"gen-ca", "--key-out", "/tmp/ca.key"}},
		{name: "gen_ca_missing_key_out", args: []string{"gen-ca", "--cert-out", "/tmp/ca.crt"}},
		{name: "gen_ca_same_out_paths", args: []string{"gen-ca", "--cert-out", "/tmp/ca.pem", "--key-out", "/tmp/ca.pem"}},
		{name: "gen_ca_zero_valid_days", args: []string{"gen-ca", "--valid-days", "0", "--cert-out", "/tmp/ca.crt", "--key-out", "/tmp/ca.key"}},
		{name: "gen_ca_negative_valid_days", args: []string{"gen-ca", "--valid-days", "-1", "--cert-out", "/tmp/ca.crt", "--key-out", "/tmp/ca.key"}},
		{name: "gen_ca_empty_common_name", args: []string{"gen-ca", "--common-name", "", "--cert-out", "/tmp/ca.crt", "--key-out", "/tmp/ca.key"}},
		{name: "gen_ca_bad_flag", args: []string{"gen-ca", "--unknown-flag"}},
		{name: "issue_cert_missing_ca_cert", args: []string{"issue-cert", "--ca-key", "/tmp/ca.key", "--role", "node", "--id", "1", "--cert-out", "/tmp/c.crt", "--key-out", "/tmp/c.key"}},
		{name: "issue_cert_missing_ca_key", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--role", "node", "--id", "1", "--cert-out", "/tmp/c.crt", "--key-out", "/tmp/c.key"}},
		{name: "issue_cert_bad_role", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "admin", "--id", "1", "--cert-out", "/tmp/c.crt", "--key-out", "/tmp/c.key"}},
		{name: "issue_cert_zero_id", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "node", "--id", "0", "--cert-out", "/tmp/c.crt", "--key-out", "/tmp/c.key"}},
		{name: "issue_cert_zero_valid_days", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "node", "--id", "1", "--valid-days", "0", "--cert-out", "/tmp/c.crt", "--key-out", "/tmp/c.key"}},
		{name: "issue_cert_missing_cert_out", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "node", "--id", "1", "--key-out", "/tmp/c.key"}},
		{name: "issue_cert_missing_key_out", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "node", "--id", "1", "--cert-out", "/tmp/c.crt"}},
		{name: "issue_cert_same_out_paths", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "node", "--id", "1", "--cert-out", "/tmp/c.pem", "--key-out", "/tmp/c.pem"}},
		{name: "issue_cert_node_with_dns", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "node", "--id", "1", "--dns-names", "node.example", "--cert-out", "/tmp/c.crt", "--key-out", "/tmp/c.key"}},
		{name: "issue_cert_node_with_ip", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "node", "--id", "1", "--ip-addrs", "127.0.0.1", "--cert-out", "/tmp/c.crt", "--key-out", "/tmp/c.key"}},
		{name: "issue_cert_coord_bad_ip", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "coord", "--id", "1", "--ip-addrs", "not-an-ip", "--cert-out", "/tmp/c.crt", "--key-out", "/tmp/c.key"}},
		{name: "issue_cert_coord_empty_dns_entry", args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "coord", "--id", "1", "--dns-names", "a.example,,b.example", "--cert-out", "/tmp/c.crt", "--key-out", "/tmp/c.key"}},
		{name: "issue_cert_bad_flag", args: []string{"issue-cert", "--unknown-flag"}},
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
		{
			name: "backup_extra",
			args: []string{"backup", "--db-path", "/tmp/c.db", "--out", "/tmp/b.db", "extra"},
		},
		{
			name: "verify_db_extra",
			args: []string{"verify-db", "--db-path", "/tmp/c.db", "extra"},
		},
		{
			name: "gen_ca_extra",
			args: []string{"gen-ca", "--cert-out", "/tmp/ca.crt", "--key-out", "/tmp/ca.key", "extra"},
		},
		{
			name: "issue_cert_extra",
			args: []string{"issue-cert", "--ca-cert", "/tmp/ca.crt", "--ca-key", "/tmp/ca.key", "--role", "node", "--id", "1", "--cert-out", "/tmp/c.crt", "--key-out", "/tmp/c.key", "extra"},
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

func assertNoBackupTempDirs(t *testing.T, dir string) {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatalf("os.ReadDir(%q) error: %v", dir, err)
	}
	for _, entry := range entries {
		if strings.HasPrefix(entry.Name(), ".rcn-noc-backup-") {
			t.Errorf("leftover backup temp dir %q in %q", entry.Name(), dir)
		}
	}
}

func TestNOCBackupFileAndStdoutStreaming(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	dbDir := filepath.Join(dir, "db")
	outDir := filepath.Join(dir, "backups")
	if err := os.MkdirAll(dbDir, 0o700); err != nil {
		t.Fatalf("MkdirAll(dbDir) error: %v", err)
	}
	if err := os.MkdirAll(outDir, 0o700); err != nil {
		t.Fatalf("MkdirAll(outDir) error: %v", err)
	}

	keyPath := filepath.Join(dir, "coord-v1.key.json")
	dbPath := filepath.Join(dbDir, "coord.sqlite")
	backupPath := filepath.Join(outDir, "coord-backup.sqlite")

	signer, err := keytable.GenerateSignerV1("backup-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	if err := keytable.SaveSignerV1(keyPath, signer); err != nil {
		t.Fatalf("SaveSignerV1() error: %v", err)
	}

	// Keep SQLiteStore open in WAL mode during backup to exercise online
	// consistent snapshots while coord holds the database open.
	liveStore, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(live) error: %v", err)
	}
	defer func() {
		if closeErr := liveStore.Close(); closeErr != nil {
			t.Errorf("liveStore.Close() error: %v", closeErr)
		}
	}()

	var wg1, wg2 [keytable.WGKeySize]byte
	for i := range wg1 {
		wg1[i] = byte(10 + i)
		wg2[i] = byte(50 + i)
	}
	if _, err := liveStore.EnrollNode(1, wg1, keytable.IPv4(10, 253, 0, 1), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := liveStore.EnrollNode(2, wg2, keytable.IPv4(10, 253, 0, 2), nil, "eu-central"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}
	if _, _, err := liveStore.AllocateNextClientIP(1, 0); err != nil {
		t.Fatalf("AllocateNextClientIP(1) error: %v", err)
	}

	// 1. Backup to file.
	var stdout, stderr bytes.Buffer
	if err := run([]string{"backup", "--db-path", dbPath, "--out", backupPath}, &stdout, &stderr); err != nil {
		t.Fatalf("run(backup file) error: %v (stderr=%q)", err, stderr.String())
	}
	if !strings.Contains(stdout.String(), "integrity=ok") {
		t.Errorf("backup file stdout = %q, want integrity=ok", stdout.String())
	}
	assertNoBackupTempDirs(t, outDir)

	info, err := os.Stat(backupPath)
	if err != nil {
		t.Fatalf("Stat(%q) error: %v", backupPath, err)
	}
	if got := info.Mode().Perm(); got != 0o600 {
		t.Errorf("backup permissions = %04o, want 0600", got)
	}

	// Verify backup refuses to overwrite existing file without --force.
	if err := run([]string{"backup", "--db-path", dbPath, "--out", backupPath}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("backup without --force on existing --out = nil, want error")
	}

	// Verify backup refuses overwriting the source DB itself even with --force.
	if err := run([]string{"backup", "--db-path", dbPath, "--out", dbPath, "--force"}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("backup with --out == --db-path = nil, want error")
	}

	// Advance live DB to epoch 4, then overwrite backup with --force.
	if _, _, err := liveStore.AllocateNextClientIP(2, 0); err != nil {
		t.Fatalf("AllocateNextClientIP(2) error: %v", err)
	}
	stdout.Reset()
	stderr.Reset()
	if err := run([]string{"backup", "--db-path", dbPath, "--out", backupPath, "--force"}, &stdout, &stderr); err != nil {
		t.Fatalf("run(backup --force) error: %v (stderr=%q)", err, stderr.String())
	}
	assertNoBackupTempDirs(t, outDir)

	// Reopen backed-up DB and confirm all peers and epoch 4 survived.
	restored, err := store.NewSQLiteStore(backupPath, signer, 24*time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(backup) error: %v", err)
	}
	peers, err := restored.ListPeers()
	if closeErr := restored.Close(); closeErr != nil {
		t.Errorf("restored.Close() error: %v", closeErr)
	}
	if err != nil {
		t.Fatalf("restored.ListPeers() error: %v", err)
	}
	if len(peers) != 2 {
		t.Fatalf("restored peers len = %d, want 2", len(peers))
	}

	// 2. Streaming backup (--out -) writes raw binary SQLite DB to stdout.
	var streamOut, streamErr bytes.Buffer
	if err := run([]string{"backup", "--db-path", dbPath, "--out", "-"}, &streamOut, &streamErr); err != nil {
		t.Fatalf("run(backup --out -) error: %v (stderr=%q)", err, streamErr.String())
	}
	assertNoBackupTempDirs(t, dbDir)

	rawDB := streamOut.Bytes()
	const sqliteHeader = "SQLite format 3\x00"
	if !bytes.HasPrefix(rawDB, []byte(sqliteHeader)) {
		t.Fatalf("streamed backup does not begin with SQLite header (len=%d)", len(rawDB))
	}

	streamedPath := filepath.Join(outDir, "streamed.sqlite")
	if err := os.WriteFile(streamedPath, rawDB, 0o600); err != nil {
		t.Fatalf("WriteFile(streamed) error: %v", err)
	}

	var verifyOut, verifyErr bytes.Buffer
	if err := run([]string{"verify-db", "--db-path", streamedPath}, &verifyOut, &verifyErr); err != nil {
		t.Fatalf("verify-db(streamed) error: %v (stderr=%q)", err, verifyErr.String())
	}
	if got, want := verifyOut.String(), "integrity=ok epoch=4\n"; got != want {
		t.Errorf("verify-db(streamed) stdout = %q, want %q", got, want)
	}

	// 3. Corrupted source database fails backup cleanly with zero stdout output.
	corruptPath := filepath.Join(dbDir, "corrupt.sqlite")
	if err := os.WriteFile(corruptPath, []byte("definitely not a sqlite database"), 0o600); err != nil {
		t.Fatalf("WriteFile(corrupt) error: %v", err)
	}
	var badStream bytes.Buffer
	if err := run([]string{"backup", "--db-path", corruptPath, "--out", "-"}, &badStream, &bytes.Buffer{}); err == nil {
		t.Error("backup on corrupt DB = nil, want error")
	}
	if badStream.Len() != 0 {
		t.Errorf("backup on corrupt DB wrote %d bytes to stdout, want 0", badStream.Len())
	}
	assertNoBackupTempDirs(t, dbDir)
}

func TestNOCVerifyDBValidReadOnlyAndCorrupt(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	signer, err := keytable.GenerateSignerV1("verify-db-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}

	// 1. Valid coord store DB with meta(id, epoch, latest_signed_pb).
	coordDBPath := filepath.Join(dir, "coord.sqlite")
	st, err := store.NewSQLiteStore(coordDBPath, signer, 24*time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore() error: %v", err)
	}
	var wgKey [keytable.WGKeySize]byte
	for i := range wgKey {
		wgKey[i] = byte(7 + i)
	}
	if _, err := st.EnrollNode(1, wgKey, keytable.IPv4(10, 253, 0, 1), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode() error: %v", err)
	}
	if err := st.Close(); err != nil {
		t.Fatalf("st.Close() error: %v", err)
	}

	var stdout, stderr bytes.Buffer
	if err := run([]string{"verify-db", "--db-path", coordDBPath}, &stdout, &stderr); err != nil {
		t.Fatalf("verify-db(coord) error: %v (stderr=%q)", err, stderr.String())
	}
	if got, want := stdout.String(), "integrity=ok epoch=1\n"; got != want {
		t.Errorf("verify-db(coord) = %q, want %q", got, want)
	}

	// 2. Verify backed-up DB inside a read-only directory (0555) with mode 0444.
	roDir := filepath.Join(dir, "readonly")
	if err := os.MkdirAll(roDir, 0o700); err != nil {
		t.Fatalf("MkdirAll(roDir) error: %v", err)
	}
	t.Cleanup(func() {
		_ = os.Chmod(roDir, 0o700) // Restore writable mode for t.TempDir cleanup.
	})
	roDBPath := filepath.Join(roDir, "snapshot.sqlite")
	if err := run([]string{"backup", "--db-path", coordDBPath, "--out", roDBPath}, &bytes.Buffer{}, &bytes.Buffer{}); err != nil {
		t.Fatalf("backup(to roDir) error: %v", err)
	}
	if err := os.Chmod(roDBPath, 0o444); err != nil {
		t.Fatalf("Chmod(roDBPath) error: %v", err)
	}
	if err := os.Chmod(roDir, 0o555); err != nil {
		t.Fatalf("Chmod(roDir) error: %v", err)
	}

	stdout.Reset()
	stderr.Reset()
	if err := run([]string{"verify-db", "--db-path", roDBPath}, &stdout, &stderr); err != nil {
		t.Fatalf("verify-db(read-only dir) error: %v (stderr=%q)", err, stderr.String())
	}
	if got, want := stdout.String(), "integrity=ok epoch=1\n"; got != want {
		t.Errorf("verify-db(read-only dir) = %q, want %q", got, want)
	}

	// 3. Valid SQLite DB without a meta table (e.g. Raft WAL DB).
	walDBPath := filepath.Join(dir, "raft-wal.sqlite")
	wal, err := raft.NewSQLiteWAL(walDBPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL() error: %v", err)
	}
	if err := wal.Close(); err != nil {
		t.Fatalf("wal.Close() error: %v", err)
	}
	stdout.Reset()
	stderr.Reset()
	if err := run([]string{"verify-db", "--db-path", walDBPath}, &stdout, &stderr); err != nil {
		t.Fatalf("verify-db(raft wal) error: %v (stderr=%q)", err, stderr.String())
	}
	if got, want := stdout.String(), "integrity=ok\n"; got != want {
		t.Errorf("verify-db(raft wal) = %q, want %q", got, want)
	}

	// 4. Valid SQLite DB with key/value meta(key, value) schema.
	kvDBPath := filepath.Join(dir, "kv-meta.sqlite")
	kvDB, err := sql.Open("sqlite", kvDBPath)
	if err != nil {
		t.Fatalf("sql.Open(kv) error: %v", err)
	}
	if _, err := kvDB.Exec("CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL); INSERT INTO meta (key, value) VALUES ('epoch', '42');"); err != nil {
		t.Fatalf("create kv meta table error: %v", err)
	}
	if err := kvDB.Close(); err != nil {
		t.Fatalf("kvDB.Close() error: %v", err)
	}
	stdout.Reset()
	stderr.Reset()
	if err := run([]string{"verify-db", "--db-path", kvDBPath}, &stdout, &stderr); err != nil {
		t.Fatalf("verify-db(kv meta) error: %v (stderr=%q)", err, stderr.String())
	}
	if got, want := stdout.String(), "integrity=ok epoch=42\n"; got != want {
		t.Errorf("verify-db(kv meta) = %q, want %q", got, want)
	}

	// 5. Corrupted DBs must fail.
	garbagePath := filepath.Join(dir, "garbage.sqlite")
	if err := os.WriteFile(garbagePath, []byte("not a valid sqlite file at all"), 0o600); err != nil {
		t.Fatalf("WriteFile(garbage) error: %v", err)
	}

	emptyPath := filepath.Join(dir, "empty.sqlite")
	if err := os.WriteFile(emptyPath, nil, 0o600); err != nil {
		t.Fatalf("WriteFile(empty) error: %v", err)
	}

	// Corrupt an actual SQLite database's B-tree payload bytes while keeping header intact.
	rawValid, err := os.ReadFile(roDBPath)
	if err != nil {
		t.Fatalf("ReadFile(roDBPath) error: %v", err)
	}
	corruptPage := bytes.Clone(rawValid)
	if len(corruptPage) < 4096 {
		t.Fatalf("snapshot size %d unexpectedly small", len(corruptPage))
	}
	for i := 4096; i < len(corruptPage); i++ {
		corruptPage[i] ^= 0xa5
	}
	corruptBTreePath := filepath.Join(dir, "corrupt-btree.sqlite")
	if err := os.WriteFile(corruptBTreePath, corruptPage, 0o600); err != nil {
		t.Fatalf("WriteFile(corrupt-btree) error: %v", err)
	}

	for _, bad := range []struct {
		name string
		path string
	}{
		{name: "garbage", path: garbagePath},
		{name: "empty", path: emptyPath},
		{name: "corrupt_btree", path: corruptBTreePath},
		{name: "missing", path: filepath.Join(dir, "does-not-exist.sqlite")},
	} {
		t.Run(bad.name, func(t *testing.T) {
			var out, errBuf bytes.Buffer
			if err := run([]string{"verify-db", "--db-path", bad.path}, &out, &errBuf); err == nil {
				t.Errorf("verify-db(%s) = nil, want error (stdout=%q)", bad.name, out.String())
			}
		})
	}
}

func parseLeafCertFile(t *testing.T, path string) *x509.Certificate {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("ReadFile(%q) error: %v", path, err)
	}
	block, _ := pem.Decode(raw)
	if block == nil {
		t.Fatalf("pem.Decode(%q) returned nil", path)
	}
	cert, err := x509.ParseCertificate(block.Bytes)
	if err != nil {
		t.Fatalf("ParseCertificate(%q) error: %v", path, err)
	}
	return cert
}

func runTLSHandshake(t *testing.T, serverCfg, clientCfg *tls.Config) (serverState, clientState tls.ConnectionState) {
	t.Helper()
	serverConn, clientConn := net.Pipe()
	t.Cleanup(func() {
		_ = serverConn.Close()
		_ = clientConn.Close()
	})

	tlsSrv := tls.Server(serverConn, serverCfg)
	tlsCli := tls.Client(clientConn, clientCfg)

	srvErrCh := make(chan error, 1)
	go func() {
		srvErrCh <- tlsSrv.Handshake()
	}()

	cliErr := tlsCli.Handshake()
	srvErr := <-srvErrCh
	if cliErr != nil {
		t.Fatalf("client TLS handshake error: %v (server err: %v)", cliErr, srvErr)
	}
	if srvErr != nil {
		t.Fatalf("server TLS handshake error: %v", srvErr)
	}
	return tlsSrv.ConnectionState(), tlsCli.ConnectionState()
}

func TestNOCGenCAAndIssueCertEndToEnd(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	caCertPath := filepath.Join(dir, "ca.crt")
	caKeyPath := filepath.Join(dir, "ca.key")
	nodeCertPath := filepath.Join(dir, "node-42.crt")
	nodeKeyPath := filepath.Join(dir, "node-42.key")
	coord1CertPath := filepath.Join(dir, "coord-1.crt")
	coord1KeyPath := filepath.Join(dir, "coord-1.key")
	coord2CertPath := filepath.Join(dir, "coord-2.crt")
	coord2KeyPath := filepath.Join(dir, "coord-2.key")

	execCLI := func(t *testing.T, args ...string) string {
		t.Helper()
		var stdout, stderr bytes.Buffer
		if err := run(args, &stdout, &stderr); err != nil {
			t.Fatalf("run(%v) error: %v (stderr=%q)", args, err, stderr.String())
		}
		return stdout.String()
	}

	// 1. gen-ca with default CommonName and custom valid-days.
	genOut := execCLI(t, "gen-ca", "--cert-out", caCertPath, "--key-out", caKeyPath, "--valid-days", "3650")
	if !strings.Contains(genOut, "Retrocomp Network CA") {
		t.Errorf("gen-ca stdout = %q, want default CN", genOut)
	}

	// Verify file permissions: 0644 cert, 0600 key.
	if info, err := os.Stat(caCertPath); err != nil || info.Mode().Perm() != 0o644 {
		t.Fatalf("caCert stat = (%v, %v), want mode 0644", info, err)
	}
	if info, err := os.Stat(caKeyPath); err != nil || info.Mode().Perm() != 0o600 {
		t.Fatalf("caKey stat = (%v, %v), want mode 0600", info, err)
	}

	caCert := parseLeafCertFile(t, caCertPath)
	if !caCert.IsCA || !caCert.BasicConstraintsValid {
		t.Fatalf("CA cert IsCA=%v BasicConstraintsValid=%v, want true/true", caCert.IsCA, caCert.BasicConstraintsValid)
	}
	if caCert.Subject.CommonName != "Retrocomp Network CA" {
		t.Errorf("CA CN = %q, want Retrocomp Network CA", caCert.Subject.CommonName)
	}
	ecPub, ok := caCert.PublicKey.(*ecdsa.PublicKey)
	if !ok || ecPub.Curve != elliptic.P384() {
		t.Fatalf("CA public key = %T, want ECDSA P-384", caCert.PublicKey)
	}

	// Refuse overwrite without --force (both cert and key).
	if err := run([]string{"gen-ca", "--cert-out", caCertPath, "--key-out", filepath.Join(dir, "new.key")}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("gen-ca without --force on existing --cert-out = nil, want error")
	}
	if err := run([]string{"gen-ca", "--cert-out", filepath.Join(dir, "new.crt"), "--key-out", caKeyPath}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("gen-ca without --force on existing --key-out = nil, want error")
	}

	// Overwrite with --force succeeds with custom CN.
	execCLI(t, "gen-ca", "--common-name", "RCN Prod CA", "--valid-days", "1825", "--cert-out", caCertPath, "--key-out", caKeyPath, "--force")
	caCert = parseLeafCertFile(t, caCertPath)
	if caCert.Subject.CommonName != "RCN Prod CA" {
		t.Errorf("CA CN after --force = %q, want RCN Prod CA", caCert.Subject.CommonName)
	}

	// 2. issue-cert for --role=node.
	nodeOut := execCLI(t,
		"issue-cert",
		"--ca-cert", caCertPath,
		"--ca-key", caKeyPath,
		"--role", "node",
		"--id", "42",
		"--valid-days", "90",
		"--cert-out", nodeCertPath,
		"--key-out", nodeKeyPath,
	)
	if !strings.Contains(nodeOut, "issued node cert id=42") {
		t.Errorf("issue-cert(node) stdout = %q, want 'issued node cert id=42'", nodeOut)
	}
	if info, err := os.Stat(nodeCertPath); err != nil || info.Mode().Perm() != 0o644 {
		t.Fatalf("nodeCert stat = (%v, %v), want mode 0644", info, err)
	}
	if info, err := os.Stat(nodeKeyPath); err != nil || info.Mode().Perm() != 0o600 {
		t.Fatalf("nodeKey stat = (%v, %v), want mode 0600", info, err)
	}

	nodeCert := parseLeafCertFile(t, nodeCertPath)
	if nodeCert.IsCA {
		t.Error("node cert must not be a CA")
	}
	if nodeCert.Subject.CommonName != "node-42" {
		t.Errorf("node cert CN = %q, want node-42", nodeCert.Subject.CommonName)
	}
	if len(nodeCert.URIs) != 1 || nodeCert.URIs[0].String() != "spiffe://retrocomp.network/node/42" {
		t.Errorf("node cert URIs = %v, want [spiffe://retrocomp.network/node/42]", nodeCert.URIs)
	}
	if !slices.Equal(nodeCert.ExtKeyUsage, []x509.ExtKeyUsage{x509.ExtKeyUsageClientAuth}) {
		t.Errorf("node cert ExtKeyUsage = %v, want [ClientAuth]", nodeCert.ExtKeyUsage)
	}

	// Refuse overwrite without --force, succeed with --force.
	if err := run([]string{
		"issue-cert",
		"--ca-cert", caCertPath,
		"--ca-key", caKeyPath,
		"--role", "node",
		"--id", "42",
		"--cert-out", nodeCertPath,
		"--key-out", nodeKeyPath,
	}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("issue-cert without --force on existing files = nil, want error")
	}
	execCLI(t,
		"issue-cert",
		"--ca-cert", caCertPath,
		"--ca-key", caKeyPath,
		"--role", "node",
		"--id", "42",
		"--cert-out", nodeCertPath,
		"--key-out", nodeKeyPath,
		"--force",
	)

	// 3. issue-cert for --role=coord (ids 1 and 2).
	execCLI(t,
		"issue-cert",
		"--ca-cert", caCertPath,
		"--ca-key", caKeyPath,
		"--role", "coord",
		"--id", "1",
		"--dns-names", "coord-0.coord.rcn.svc.cluster.local, localhost",
		"--ip-addrs", "127.0.0.1, ::1",
		"--valid-days", "365",
		"--cert-out", coord1CertPath,
		"--key-out", coord1KeyPath,
	)
	execCLI(t,
		"issue-cert",
		"--ca-cert", caCertPath,
		"--ca-key", caKeyPath,
		"--role", "coord",
		"--id", "2",
		"--dns-names", "coord-1.coord.rcn.svc.cluster.local",
		"--ip-addrs", "127.0.0.1",
		"--cert-out", coord2CertPath,
		"--key-out", coord2KeyPath,
	)

	coord1Cert := parseLeafCertFile(t, coord1CertPath)
	if coord1Cert.IsCA {
		t.Error("coord cert must not be a CA")
	}
	if coord1Cert.Subject.CommonName != "coord-0" {
		t.Errorf("coord 1 CN = %q, want coord-0", coord1Cert.Subject.CommonName)
	}
	if len(coord1Cert.URIs) != 1 || coord1Cert.URIs[0].String() != "spiffe://retrocomp.network/coord/1" {
		t.Errorf("coord 1 URIs = %v, want [spiffe://retrocomp.network/coord/1]", coord1Cert.URIs)
	}
	if !slices.Equal(coord1Cert.DNSNames, []string{"coord-0.coord.rcn.svc.cluster.local", "localhost"}) {
		t.Errorf("coord 1 DNSNames = %v, want [coord-0.coord.rcn.svc.cluster.local localhost]", coord1Cert.DNSNames)
	}
	if len(coord1Cert.IPAddresses) != 2 || !coord1Cert.IPAddresses[0].Equal(net.ParseIP("127.0.0.1")) || !coord1Cert.IPAddresses[1].Equal(net.ParseIP("::1")) {
		t.Errorf("coord 1 IPAddresses = %v, want [127.0.0.1 ::1]", coord1Cert.IPAddresses)
	}
	if !slices.Contains(coord1Cert.ExtKeyUsage, x509.ExtKeyUsageServerAuth) || !slices.Contains(coord1Cert.ExtKeyUsage, x509.ExtKeyUsageClientAuth) {
		t.Errorf("coord 1 ExtKeyUsage = %v, want ServerAuth and ClientAuth", coord1Cert.ExtKeyUsage)
	}
	if err := raft.VerifyCoordPeerCert(coord1Cert, 1); err != nil {
		t.Errorf("raft.VerifyCoordPeerCert(coord 1, 1) error = %v", err)
	}
	if err := raft.VerifyCoordPeerCert(coord1Cert, 2); err == nil {
		t.Error("raft.VerifyCoordPeerCert(coord 1, 2) = nil, want mismatch error")
	}

	// 4. Verify real TLS 1.3 mTLS handshake with auth.NewServerTLSConfig + auth.NewMTLSAuthenticator!
	srvTLS, err := auth.NewServerTLSConfig(coord1CertPath, coord1KeyPath, caCertPath)
	if err != nil {
		t.Fatalf("auth.NewServerTLSConfig() error: %v", err)
	}
	nodeCliTLS, err := auth.NewClientTLSConfig(nodeCertPath, nodeKeyPath, caCertPath, "coord-0.coord.rcn.svc.cluster.local")
	if err != nil {
		t.Fatalf("auth.NewClientTLSConfig(node) error: %v", err)
	}
	srvState, _ := runTLSHandshake(t, srvTLS, nodeCliTLS)

	signer, err := keytable.GenerateSignerV1("mtls-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	memStore, err := store.NewMemoryStore(signer, 24*time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	defer func() {
		if closeErr := memStore.Close(); closeErr != nil {
			t.Errorf("memStore.Close() error: %v", closeErr)
		}
	}()
	var nodeWG [keytable.WGKeySize]byte
	for i := range nodeWG {
		nodeWG[i] = byte(1 + i)
	}
	if _, err := memStore.EnrollNode(42, nodeWG, keytable.IPv4(10, 253, 0, 42), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(42) error: %v", err)
	}

	authn, err := auth.NewMTLSAuthenticator(memStore)
	if err != nil {
		t.Fatalf("NewMTLSAuthenticator() error: %v", err)
	}
	nodeCtx := peer.NewContext(t.Context(), &peer.Peer{
		AuthInfo: credentials.TLSInfo{State: srvState},
	})
	gotNodeID, err := authn.AuthenticateNode(nodeCtx)
	if err != nil || gotNodeID != 42 {
		t.Fatalf("AuthenticateNode(node 42) = (%d, %v), want (42, nil)", gotNodeID, err)
	}

	// 5. Verify Raft coordinator-to-coordinator mTLS handshake (coord 2 dialing coord 1)
	// AND verify coord cert is rejected by node MTLSAuthenticator!
	coord2CliTLS, err := auth.NewClientTLSConfig(coord2CertPath, coord2KeyPath, caCertPath, "coord-0.coord.rcn.svc.cluster.local")
	if err != nil {
		t.Fatalf("auth.NewClientTLSConfig(coord 2) error: %v", err)
	}
	raftSrvState, raftCliState := runTLSHandshake(t, srvTLS, coord2CliTLS)
	if err := raft.VerifyCoordPeerCert(raftSrvState.VerifiedChains[0][0], 2); err != nil {
		t.Errorf("raft.VerifyCoordPeerCert(server verified coord 2) error: %v", err)
	}
	if err := raft.VerifyCoordPeerCert(raftCliState.VerifiedChains[0][0], 1); err != nil {
		t.Errorf("raft.VerifyCoordPeerCert(client verified coord 1) error: %v", err)
	}
	coordAsNodeCtx := peer.NewContext(t.Context(), &peer.Peer{
		AuthInfo: credentials.TLSInfo{State: raftSrvState},
	})
	if id, err := authn.AuthenticateNode(coordAsNodeCtx); err == nil {
		t.Errorf("AuthenticateNode(coord cert) = (%d, nil), want rejection", id)
	}

	// 6. Reject non-CA cert passed as --ca-cert.
	if err := run([]string{
		"issue-cert",
		"--ca-cert", nodeCertPath,
		"--ca-key", nodeKeyPath,
		"--role", "node",
		"--id", "99",
		"--cert-out", filepath.Join(dir, "bad1.crt"),
		"--key-out", filepath.Join(dir, "bad1.key"),
	}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("issue-cert with non-CA leaf cert = nil, want error")
	}

	// 7. Reject mismatched --ca-cert and --ca-key.
	ca2CertPath := filepath.Join(dir, "ca2.crt")
	ca2KeyPath := filepath.Join(dir, "ca2.key")
	execCLI(t, "gen-ca", "--common-name", "Other CA", "--cert-out", ca2CertPath, "--key-out", ca2KeyPath)
	if err := run([]string{
		"issue-cert",
		"--ca-cert", caCertPath,
		"--ca-key", ca2KeyPath,
		"--role", "node",
		"--id", "99",
		"--cert-out", filepath.Join(dir, "bad2.crt"),
		"--key-out", filepath.Join(dir, "bad2.key"),
	}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("issue-cert with mismatched CA cert and key = nil, want error")
	}

	// 8. Verify PKCS#8 ECDSA CA key is accepted as well.
	caRawKey, err := os.ReadFile(caKeyPath)
	if err != nil {
		t.Fatalf("ReadFile(caKeyPath) error: %v", err)
	}
	caKeyBlock, _ := pem.Decode(caRawKey)
	ecCAKey, err := x509.ParseECPrivateKey(caKeyBlock.Bytes)
	if err != nil {
		t.Fatalf("ParseECPrivateKey() error: %v", err)
	}
	pkcs8DER, err := x509.MarshalPKCS8PrivateKey(ecCAKey)
	if err != nil {
		t.Fatalf("MarshalPKCS8PrivateKey() error: %v", err)
	}
	pkcs8KeyPath := filepath.Join(dir, "ca-pkcs8.key")
	if err := os.WriteFile(pkcs8KeyPath, pem.EncodeToMemory(&pem.Block{Type: "PRIVATE KEY", Bytes: pkcs8DER}), 0o600); err != nil {
		t.Fatalf("WriteFile(pkcs8) error: %v", err)
	}
	execCLI(t,
		"issue-cert",
		"--ca-cert", caCertPath,
		"--ca-key", pkcs8KeyPath,
		"--role", "node",
		"--id", "77",
		"--cert-out", filepath.Join(dir, "node-77.crt"),
		"--key-out", filepath.Join(dir, "node-77.key"),
	)
}

func TestNOCSamePathAndCAAliasingRejection(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)

	realDir := filepath.Join(dir, "real")
	if err := os.MkdirAll(realDir, 0o700); err != nil {
		t.Fatalf("MkdirAll(realDir) error: %v", err)
	}
	linkDir := filepath.Join(dir, "link")
	if err := os.Symlink(realDir, linkDir); err != nil {
		t.Fatalf("Symlink(linkDir) error: %v", err)
	}

	caCertPath := filepath.Join(realDir, "ca.crt")
	caKeyPath := filepath.Join(realDir, "ca.key")

	// gen-ca must reject relative vs absolute and symlinked parent dir aliasing.
	for _, tc := range []struct {
		name    string
		certOut string
		keyOut  string
	}{
		{
			name:    "relative_vs_absolute",
			certOut: filepath.Join("real", "ca.crt"),
			keyOut:  caCertPath,
		},
		{
			name:    "symlinked_parent_dir",
			certOut: caCertPath,
			keyOut:  filepath.Join(linkDir, "ca.crt"),
		},
	} {
		t.Run("gen_ca_"+tc.name, func(t *testing.T) {
			if err := run([]string{
				"gen-ca",
				"--cert-out", tc.certOut,
				"--key-out", tc.keyOut,
			}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
				t.Fatalf("gen-ca(%s) = nil, want aliasing rejection", tc.name)
			}
		})
	}

	// Generate a valid CA to test existing-file symlinks, hard links, and issue-cert CA aliasing.
	if err := run([]string{
		"gen-ca",
		"--cert-out", caCertPath,
		"--key-out", caKeyPath,
	}, &bytes.Buffer{}, &bytes.Buffer{}); err != nil {
		t.Fatalf("gen-ca valid error: %v", err)
	}

	origCACert, err := os.ReadFile(caCertPath)
	if err != nil {
		t.Fatalf("ReadFile(caCertPath) error: %v", err)
	}
	origCAKey, err := os.ReadFile(caKeyPath)
	if err != nil {
		t.Fatalf("ReadFile(caKeyPath) error: %v", err)
	}

	certSymlink := filepath.Join(realDir, "ca-symlink.crt")
	if err := os.Symlink(caCertPath, certSymlink); err != nil {
		t.Fatalf("Symlink(certSymlink) error: %v", err)
	}
	certHardlink := filepath.Join(realDir, "ca-hardlink.crt")
	if err := os.Link(caCertPath, certHardlink); err != nil {
		t.Fatalf("Link(certHardlink) error: %v", err)
	}

	if err := run([]string{
		"gen-ca",
		"--cert-out", certSymlink,
		"--key-out", caCertPath,
		"--force",
	}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("gen-ca with symlinked target aliasing --key-out = nil, want error")
	}
	if err := run([]string{
		"gen-ca",
		"--cert-out", caCertPath,
		"--key-out", certHardlink,
		"--force",
	}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Error("gen-ca with hard-linked target aliasing --key-out = nil, want error")
	}

	// issue-cert must reject --cert-out == --key-out and any output aliasing --ca-cert or --ca-key (even with --force).
	for _, tc := range []struct {
		name    string
		certOut string
		keyOut  string
		force   bool
	}{
		{
			name:    "out_relative_vs_absolute",
			certOut: filepath.Join("real", "node.crt"),
			keyOut:  filepath.Join(realDir, "node.crt"),
		},
		{
			name:    "out_symlinked_parent_dir",
			certOut: filepath.Join(realDir, "node.crt"),
			keyOut:  filepath.Join(linkDir, "node.crt"),
		},
		{
			name:    "cert_out_aliases_ca_cert_direct_force",
			certOut: caCertPath,
			keyOut:  filepath.Join(realDir, "node.key"),
			force:   true,
		},
		{
			name:    "cert_out_aliases_ca_cert_relative_force",
			certOut: filepath.Join("real", "ca.crt"),
			keyOut:  filepath.Join(realDir, "node.key"),
			force:   true,
		},
		{
			name:    "cert_out_aliases_ca_cert_symlink_dir_force",
			certOut: filepath.Join(linkDir, "ca.crt"),
			keyOut:  filepath.Join(realDir, "node.key"),
			force:   true,
		},
		{
			name:    "cert_out_aliases_ca_cert_symlink_file_force",
			certOut: certSymlink,
			keyOut:  filepath.Join(realDir, "node.key"),
			force:   true,
		},
		{
			name:    "cert_out_aliases_ca_cert_hardlink_force",
			certOut: certHardlink,
			keyOut:  filepath.Join(realDir, "node.key"),
			force:   true,
		},
		{
			name:    "cert_out_aliases_ca_key_force",
			certOut: caKeyPath,
			keyOut:  filepath.Join(realDir, "node.key"),
			force:   true,
		},
		{
			name:    "key_out_aliases_ca_cert_symlink_dir_force",
			certOut: filepath.Join(realDir, "node.crt"),
			keyOut:  filepath.Join(linkDir, "ca.crt"),
			force:   true,
		},
		{
			name:    "key_out_aliases_ca_key_relative_force",
			certOut: filepath.Join(realDir, "node.crt"),
			keyOut:  filepath.Join("real", "ca.key"),
			force:   true,
		},
	} {
		t.Run("issue_cert_"+tc.name, func(t *testing.T) {
			args := []string{
				"issue-cert",
				"--ca-cert", caCertPath,
				"--ca-key", caKeyPath,
				"--role", "node",
				"--id", "10",
				"--cert-out", tc.certOut,
				"--key-out", tc.keyOut,
			}
			if tc.force {
				args = append(args, "--force")
			}
			if err := run(args, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
				t.Fatalf("issue-cert(%s) = nil, want aliasing rejection", tc.name)
			}
		})
	}

	// Confirm original CA files were never modified.
	afterCACert, err := os.ReadFile(caCertPath)
	if err != nil {
		t.Fatalf("ReadFile(caCertPath after) error: %v", err)
	}
	afterCAKey, err := os.ReadFile(caKeyPath)
	if err != nil {
		t.Fatalf("ReadFile(caKeyPath after) error: %v", err)
	}
	if !bytes.Equal(origCACert, afterCACert) {
		t.Error("CA certificate was modified despite aliasing rejection")
	}
	if !bytes.Equal(origCAKey, afterCAKey) {
		t.Error("CA private key was modified despite aliasing rejection")
	}
}

func TestNOCIssueCertCoordRequiresSAN(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	caCertPath := filepath.Join(dir, "ca.crt")
	caKeyPath := filepath.Join(dir, "ca.key")
	if err := run([]string{"gen-ca", "--cert-out", caCertPath, "--key-out", caKeyPath}, &bytes.Buffer{}, &bytes.Buffer{}); err != nil {
		t.Fatalf("gen-ca error: %v", err)
	}

	// Empty --dns-names and --ip-addrs must be rejected for --role=coord.
	if err := run([]string{
		"issue-cert",
		"--ca-cert", caCertPath,
		"--ca-key", caKeyPath,
		"--role", "coord",
		"--id", "1",
		"--cert-out", filepath.Join(dir, "coord-nosan.crt"),
		"--key-out", filepath.Join(dir, "coord-nosan.key"),
	}, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
		t.Fatal("issue-cert --role=coord with no SANs = nil, want error")
	}

	// Providing only --dns-names succeeds.
	if err := run([]string{
		"issue-cert",
		"--ca-cert", caCertPath,
		"--ca-key", caKeyPath,
		"--role", "coord",
		"--id", "1",
		"--dns-names", "coord-0.internal",
		"--cert-out", filepath.Join(dir, "coord-dns.crt"),
		"--key-out", filepath.Join(dir, "coord-dns.key"),
	}, &bytes.Buffer{}, &bytes.Buffer{}); err != nil {
		t.Fatalf("issue-cert --role=coord with DNS SAN error: %v", err)
	}

	// Providing only --ip-addrs succeeds.
	if err := run([]string{
		"issue-cert",
		"--ca-cert", caCertPath,
		"--ca-key", caKeyPath,
		"--role", "coord",
		"--id", "2",
		"--ip-addrs", "127.0.0.1",
		"--cert-out", filepath.Join(dir, "coord-ip.crt"),
		"--key-out", filepath.Join(dir, "coord-ip.key"),
	}, &bytes.Buffer{}, &bytes.Buffer{}); err != nil {
		t.Fatalf("issue-cert --role=coord with IP SAN error: %v", err)
	}
}

func writeTestCAWithWindow(t *testing.T, dir, prefix string, notBefore, notAfter time.Time) (certPath, keyPath string) {
	t.Helper()
	key, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	if err != nil {
		t.Fatalf("ecdsa.GenerateKey error: %v", err)
	}
	tmpl := &x509.Certificate{
		SerialNumber:          big.NewInt(1),
		Subject:               pkix.Name{CommonName: "Test Window CA " + prefix},
		NotBefore:             notBefore,
		NotAfter:              notAfter,
		KeyUsage:              x509.KeyUsageCertSign | x509.KeyUsageCRLSign,
		BasicConstraintsValid: true,
		IsCA:                  true,
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &key.PublicKey, key)
	if err != nil {
		t.Fatalf("x509.CreateCertificate error: %v", err)
	}
	keyDER, err := x509.MarshalECPrivateKey(key)
	if err != nil {
		t.Fatalf("x509.MarshalECPrivateKey error: %v", err)
	}
	certPath = filepath.Join(dir, prefix+".crt")
	keyPath = filepath.Join(dir, prefix+".key")
	if err := os.WriteFile(certPath, pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der}), 0o644); err != nil {
		t.Fatalf("WriteFile(cert) error: %v", err)
	}
	if err := os.WriteFile(keyPath, pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: keyDER}), 0o600); err != nil {
		t.Fatalf("WriteFile(key) error: %v", err)
	}
	return certPath, keyPath
}

func TestNOCIssueCertCAValidityWindow(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	now := time.Now().UTC()

	expiredCert, expiredKey := writeTestCAWithWindow(t, dir, "expired-ca", now.Add(-48*time.Hour), now.Add(-1*time.Hour))
	futureCert, futureKey := writeTestCAWithWindow(t, dir, "future-ca", now.Add(1*time.Hour), now.Add(48*time.Hour))
	shortCert, shortKey := writeTestCAWithWindow(t, dir, "short-ca", now.Add(-1*time.Minute), now.Add(10*24*time.Hour))

	for _, tc := range []struct {
		name      string
		caCert    string
		caKey     string
		role      string
		validDays string
		extra     []string
	}{
		{
			name:      "expired_ca_node",
			caCert:    expiredCert,
			caKey:     expiredKey,
			role:      "node",
			validDays: "1",
		},
		{
			name:      "expired_ca_coord",
			caCert:    expiredCert,
			caKey:     expiredKey,
			role:      "coord",
			validDays: "1",
			extra:     []string{"--dns-names", "coord.local"},
		},
		{
			name:      "not_yet_valid_ca_node",
			caCert:    futureCert,
			caKey:     futureKey,
			role:      "node",
			validDays: "1",
		},
		{
			name:      "not_yet_valid_ca_coord",
			caCert:    futureCert,
			caKey:     futureKey,
			role:      "coord",
			validDays: "1",
			extra:     []string{"--dns-names", "coord.local"},
		},
		{
			name:      "valid_days_exceeds_ca_not_after_node",
			caCert:    shortCert,
			caKey:     shortKey,
			role:      "node",
			validDays: "11",
		},
		{
			name:      "valid_days_exceeds_ca_not_after_coord",
			caCert:    shortCert,
			caKey:     shortKey,
			role:      "coord",
			validDays: "11",
			extra:     []string{"--dns-names", "coord.local"},
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			args := []string{
				"issue-cert",
				"--ca-cert", tc.caCert,
				"--ca-key", tc.caKey,
				"--role", tc.role,
				"--id", "1",
				"--valid-days", tc.validDays,
				"--cert-out", filepath.Join(dir, tc.name+".crt"),
				"--key-out", filepath.Join(dir, tc.name+".key"),
			}
			args = append(args, tc.extra...)
			if err := run(args, &bytes.Buffer{}, &bytes.Buffer{}); err == nil {
				t.Fatalf("issue-cert(%s) = nil, want validity-window rejection", tc.name)
			}
		})
	}

	// Valid --valid-days strictly within CA NotAfter must succeed for both roles.
	if err := run([]string{
		"issue-cert",
		"--ca-cert", shortCert,
		"--ca-key", shortKey,
		"--role", "node",
		"--id", "1",
		"--valid-days", "5",
		"--cert-out", filepath.Join(dir, "ok-node.crt"),
		"--key-out", filepath.Join(dir, "ok-node.key"),
	}, &bytes.Buffer{}, &bytes.Buffer{}); err != nil {
		t.Fatalf("issue-cert(node within CA window) error: %v", err)
	}
	if err := run([]string{
		"issue-cert",
		"--ca-cert", shortCert,
		"--ca-key", shortKey,
		"--role", "coord",
		"--id", "1",
		"--dns-names", "coord.local",
		"--valid-days", "5",
		"--cert-out", filepath.Join(dir, "ok-coord.crt"),
		"--key-out", filepath.Join(dir, "ok-coord.key"),
	}, &bytes.Buffer{}, &bytes.Buffer{}); err != nil {
		t.Fatalf("issue-cert(coord within CA window) error: %v", err)
	}
}

func TestNOCAtomicCommitAndFilePrefixBackup(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)

	// 1. Atomic !force commit fails with EEXIST / os.ErrExist without overwriting existing destination.
	dstPath := filepath.Join(dir, "existing.txt")
	if err := os.WriteFile(dstPath, []byte("original-contents"), 0o600); err != nil {
		t.Fatalf("WriteFile(dstPath) error: %v", err)
	}
	tmpPath, err := writeTempFile(dstPath, []byte("replacement-contents"), 0o600)
	if err != nil {
		t.Fatalf("writeTempFile error: %v", err)
	}
	t.Cleanup(func() {
		_ = os.Remove(tmpPath)
	})

	commitErr := commitFile(tmpPath, dstPath, false)
	if commitErr == nil {
		t.Fatal("commitFile(!force) onto existing file = nil, want EEXIST error")
	}
	if !errors.Is(commitErr, os.ErrExist) {
		t.Errorf("commitFile(!force) error = %v, want errors.Is(_, os.ErrExist)", commitErr)
	}
	if !errors.Is(commitErr, syscall.EEXIST) {
		t.Errorf("commitFile(!force) error = %v, want errors.Is(_, syscall.EEXIST)", commitErr)
	}
	gotContent, err := os.ReadFile(dstPath)
	if err != nil {
		t.Fatalf("ReadFile(dstPath) error: %v", err)
	}
	if string(gotContent) != "original-contents" {
		t.Errorf("dstPath content = %q, want %q", gotContent, "original-contents")
	}

	// 2. writeCertAndKey rejects existing directories up front (even with --force) without leaving sibling files.
	existingDir := filepath.Join(dir, "existing-dir")
	if err := os.MkdirAll(existingDir, 0o700); err != nil {
		t.Fatalf("MkdirAll(existingDir) error: %v", err)
	}
	siblingKey := filepath.Join(dir, "orphan.key")
	if err := writeCertAndKey(existingDir, siblingKey, []byte("cert"), []byte("key"), true); err == nil {
		t.Fatal("writeCertAndKey(certOut=dir, force=true) = nil, want error")
	}
	if _, err := os.Lstat(siblingKey); !errors.Is(err, os.ErrNotExist) {
		t.Errorf("siblingKey stat err = %v, want os.ErrNotExist", err)
	}

	// 3. backup works cleanly when relative --out starts with "file:".
	dbPath := filepath.Join(dir, "coord.sqlite")
	signer, err := keytable.GenerateSignerV1("file-prefix-backup-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	st, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore() error: %v", err)
	}
	var wgKey [keytable.WGKeySize]byte
	for i := range wgKey {
		wgKey[i] = byte(3 + i)
	}
	if _, err := st.EnrollNode(1, wgKey, keytable.IPv4(10, 253, 0, 1), nil, "us-west"); err != nil {
		_ = st.Close()
		t.Fatalf("EnrollNode() error: %v", err)
	}
	if err := st.Close(); err != nil {
		t.Fatalf("st.Close() error: %v", err)
	}

	filePrefixDir := "file:backups"
	if err := os.MkdirAll(filePrefixDir, 0o700); err != nil {
		t.Fatalf("MkdirAll(%q) error: %v", filePrefixDir, err)
	}
	relOut := filepath.Join(filePrefixDir, "snapshot.sqlite")

	var stdout, stderr bytes.Buffer
	if err := run([]string{"backup", "--db-path", dbPath, "--out", relOut}, &stdout, &stderr); err != nil {
		t.Fatalf("run(backup to %q) error: %v (stderr=%q)", relOut, err, stderr.String())
	}
	if !strings.Contains(stdout.String(), "integrity=ok") {
		t.Errorf("backup stdout = %q, want integrity=ok", stdout.String())
	}
	assertNoBackupTempDirs(t, filePrefixDir)

	info, err := os.Stat(relOut)
	if err != nil {
		t.Fatalf("Stat(%q) error: %v", relOut, err)
	}
	if got := info.Mode().Perm(); got != 0o600 {
		t.Errorf("backup mode = %04o, want 0600", got)
	}

	var verifyOut, verifyErr bytes.Buffer
	if err := run([]string{"verify-db", "--db-path", relOut}, &verifyOut, &verifyErr); err != nil {
		t.Fatalf("verify-db(%q) error: %v (stderr=%q)", relOut, err, verifyErr.String())
	}
	if got, want := verifyOut.String(), "integrity=ok epoch=1\n"; got != want {
		t.Errorf("verify-db(%q) = %q, want %q", relOut, got, want)
	}

	// Second backup without --force must fail with os.ErrExist.
	if err := run([]string{"backup", "--db-path", dbPath, "--out", relOut}, &bytes.Buffer{}, &bytes.Buffer{}); !errors.Is(err, os.ErrExist) {
		t.Errorf("second backup without --force err = %v, want errors.Is(_, os.ErrExist)", err)
	}
}

func TestNOCSymlinkParentTraversalResolution(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)

	realDir := filepath.Join(dir, "real")
	realSubDir := filepath.Join(realDir, "sub")
	if err := os.MkdirAll(realSubDir, 0o700); err != nil {
		t.Fatalf("MkdirAll(real/sub) error: %v", err)
	}
	if err := os.Symlink(filepath.Join("real", "sub"), filepath.Join(dir, "link")); err != nil {
		t.Fatalf("Symlink(link -> real/sub) error: %v", err)
	}

	// 1. Non-existent target: link/../ca.pem resolves via kernel symlink-first
	// semantics to real/ca.pem and must be rejected as an alias of real/ca.pem.
	err := run([]string{
		"gen-ca",
		"--cert-out", "link/../ca.pem",
		"--key-out", "real/ca.pem",
		"--force",
	}, &bytes.Buffer{}, &bytes.Buffer{})
	if err == nil || !strings.Contains(err.Error(), "distinct paths") {
		t.Fatalf("gen-ca(link/../ca.pem vs real/ca.pem, nonexistent) err = %v, want distinct paths error", err)
	}
	for _, p := range []string{filepath.Join(realDir, "ca.pem"), filepath.Join(dir, "ca.pem")} {
		if _, statErr := os.Lstat(p); !errors.Is(statErr, os.ErrNotExist) {
			t.Errorf("unexpected file at %q after rejected gen-ca (stat err=%v)", p, statErr)
		}
	}

	// 2. Existing sentinel at real/ca.pem: must be rejected without clobbering.
	sentinelPath := filepath.Join(realDir, "ca.pem")
	sentinel := []byte("sentinel-do-not-clobber")
	if err := os.WriteFile(sentinelPath, sentinel, 0o600); err != nil {
		t.Fatalf("WriteFile(sentinel) error: %v", err)
	}
	err = run([]string{
		"gen-ca",
		"--cert-out", "link/../ca.pem",
		"--key-out", "real/ca.pem",
		"--force",
	}, &bytes.Buffer{}, &bytes.Buffer{})
	if err == nil || !strings.Contains(err.Error(), "distinct paths") {
		t.Fatalf("gen-ca(link/../ca.pem vs real/ca.pem, existing) err = %v, want distinct paths error", err)
	}
	gotSentinel, err := os.ReadFile(sentinelPath)
	if err != nil {
		t.Fatalf("ReadFile(sentinel) error: %v", err)
	}
	if !bytes.Equal(gotSentinel, sentinel) {
		t.Errorf("sentinel at %q was clobbered: got %q, want %q", sentinelPath, gotSentinel, sentinel)
	}
	if _, statErr := os.Lstat(filepath.Join(dir, "ca.pem")); !errors.Is(statErr, os.ErrNotExist) {
		t.Errorf("unexpected file at root ca.pem (stat err=%v)", statErr)
	}

	// 3. Distinct outputs through link/.. must write cleanly into real/ (not dir/).
	var stdout, stderr bytes.Buffer
	if err := run([]string{
		"gen-ca",
		"--cert-out", "link/../ca.crt",
		"--key-out", "link/../ca.key",
	}, &stdout, &stderr); err != nil {
		t.Fatalf("gen-ca(link/../ca.crt, link/../ca.key) error: %v (stderr=%q)", err, stderr.String())
	}

	realCertPath := filepath.Join(realDir, "ca.crt")
	realKeyPath := filepath.Join(realDir, "ca.key")
	if info, err := os.Stat(realCertPath); err != nil || info.Mode().Perm() != 0o644 {
		t.Fatalf("real/ca.crt stat = (%v, %v), want mode 0644", info, err)
	}
	if info, err := os.Stat(realKeyPath); err != nil || info.Mode().Perm() != 0o600 {
		t.Fatalf("real/ca.key stat = (%v, %v), want mode 0600", info, err)
	}
	caCert := parseLeafCertFile(t, realCertPath)
	if !caCert.IsCA {
		t.Error("real/ca.crt is not a CA certificate")
	}
	for _, stray := range []string{filepath.Join(dir, "ca.crt"), filepath.Join(dir, "ca.key")} {
		if _, statErr := os.Lstat(stray); !errors.Is(statErr, os.ErrNotExist) {
			t.Errorf("unexpected stray output at %q (stat err=%v)", stray, statErr)
		}
	}

	// 4. Temp staging via link/.. must land in the real kernel parent dir (real/), not dir/.
	realDirEval, err := filepath.EvalSymlinks(realDir)
	if err != nil {
		t.Fatalf("EvalSymlinks(realDir) error: %v", err)
	}
	tmpPath, err := writeTempFile("link/../staged.pem", []byte("staged"), 0o600)
	if err != nil {
		t.Fatalf("writeTempFile(link/../staged.pem) error: %v", err)
	}
	t.Cleanup(func() {
		_ = os.Remove(tmpPath)
	})
	if gotDir := filepath.Dir(tmpPath); gotDir != realDirEval {
		t.Errorf("writeTempFile(link/../staged.pem) staged in %q, want real parent %q", gotDir, realDirEval)
	}

	// 5. Invalid non-file output paths are rejected cleanly.
	for _, bad := range []string{"", "nonexistent/.", "nonexistent/..", "nonexistent/"} {
		if got, err := canonicalOutputPath(bad); err == nil {
			t.Errorf("canonicalOutputPath(%q) = %q, want error", bad, got)
		}
	}
}

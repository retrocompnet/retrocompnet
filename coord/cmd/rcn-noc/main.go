// The rcn-noc command is the NOC administration CLI for the Retrocomp Network
// (RCN) Central Coordination Server, operating directly on the persistent
// SQLite coordination database and CRYPTO_SUITE_VERSION_V1 authority key files.
package main

import (
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/x509"
	"crypto/x509/pkix"
	"database/sql"
	"encoding/base64"
	"encoding/json"
	"encoding/pem"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"math/big"
	"net"
	"net/netip"
	"net/url"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"time"

	"google.golang.org/protobuf/proto"
	_ "modernc.org/sqlite"

	"retrocomp.network/coord/auth"
	"retrocomp.network/coord/store"
	"retrocomp.network/endpoint/updater"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

const (
	maxPEMFileBytes      = 1 << 20 // 1 MiB cap for PEM cert/key inputs.
	maxIntegrityMessages = 16
	maxCertValidDays     = math.MaxInt64 / int64(24*time.Hour)
)

type stringSliceFlag []string

func (s *stringSliceFlag) String() string {
	return strings.Join(*s, ",")
}

func (s *stringSliceFlag) Set(val string) error {
	*s = append(*s, val)
	return nil
}

func main() {
	if err := run(os.Args[1:], os.Stdout, os.Stderr); err != nil {
		_, _ = fmt.Fprintf(os.Stderr, "rcn-noc: %v\n", err) // Best-effort stderr reporting on exit.
		os.Exit(1)
	}
}

func run(args []string, stdout, stderr io.Writer) error {
	if len(args) == 0 {
		return errors.New("subcommand required (gen-key, enroll, set-mlkem-commit, set-username, revoke, allocate, release, bump-epoch, list-peers, list-revoked, sign-ota, verify-ota, backup, verify-db, gen-ca, issue-cert)")
	}

	subcmd := args[0]
	subArgs := args[1:]

	switch subcmd {
	case "gen-key":
		return runGenKey(subArgs, stdout, stderr)
	case "enroll":
		return runEnroll(subArgs, stdout, stderr)
	case "set-mlkem-commit":
		return runSetMLKEMCommit(subArgs, stdout, stderr)
	case "set-username":
		return runSetUsername(subArgs, stdout, stderr)
	case "revoke":
		return runRevoke(subArgs, stdout, stderr)
	case "allocate":
		return runAllocate(subArgs, stdout, stderr)
	case "release":
		return runRelease(subArgs, stdout, stderr)
	case "bump-epoch":
		return runBumpEpoch(subArgs, stdout, stderr)
	case "list-peers":
		return runListPeers(subArgs, stdout, stderr)
	case "list-revoked":
		return runListRevoked(subArgs, stdout, stderr)
	case "sign-ota":
		return runSignOTA(subArgs, stdout, stderr)
	case "verify-ota":
		return runVerifyOTA(subArgs, stdout, stderr)
	case "backup":
		return runBackup(subArgs, stdout, stderr)
	case "verify-db":
		return runVerifyDB(subArgs, stdout, stderr)
	case "gen-ca":
		return runGenCA(subArgs, stdout, stderr)
	case "issue-cert":
		return runIssueCert(subArgs, stdout, stderr)
	default:
		return fmt.Errorf("unknown subcommand %q", subcmd)
	}
}

func runGenKey(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("gen-key", flag.ContinueOnError)
	fs.SetOutput(stderr)
	keyFile := fs.String("key-file", "", "path to write the private CRYPTO_SUITE_VERSION_V1 signing key (mode 0600)")
	pubOut := fs.String("pub-out", "", "optional path to write the pinned public key bundle (mode 0644)")
	keyID := fs.String("key-id", "coord-v1", "signing key identifier")
	force := fs.Bool("force", false, "overwrite an existing key file")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *keyFile == "" {
		return errors.New("--key-file is required")
	}
	if !*force {
		if _, err := os.Stat(*keyFile); err == nil {
			return fmt.Errorf("key file %q already exists (pass --force to overwrite)", *keyFile)
		} else if !errors.Is(err, os.ErrNotExist) {
			return fmt.Errorf("stat key file %q: %w", *keyFile, err)
		}
	}

	signer, err := keytable.GenerateSignerV1(*keyID)
	if err != nil {
		return fmt.Errorf("generate signer: %w", err)
	}
	if err := keytable.SaveSignerV1(*keyFile, signer); err != nil {
		return fmt.Errorf("save signer: %w", err)
	}
	if *pubOut != "" {
		if err := keytable.SavePublicKeyV1(*pubOut, signer.PublicKeyV1()); err != nil {
			return fmt.Errorf("save public key: %w", err)
		}
	}

	if _, err := fmt.Fprintf(stdout, "generated key %q at %s\n", signer.KeyID(), *keyFile); err != nil {
		return err
	}
	if *pubOut != "" {
		if _, err := fmt.Fprintf(stdout, "exported public key to %s\n", *pubOut); err != nil {
			return err
		}
	}
	return nil
}

func runEnroll(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("enroll", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db", "", "path to the coordination SQLite database")
	keyFile := fs.String("key-file", "", "path to the signing key file")
	leaseTTL := fs.Duration("lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	nodeID := fs.Uint64("node-id", 0, "unique non-zero node ID")
	wgPubKeyB64 := fs.String("wg-pubkey-b64", "", "base64-encoded 32-byte WireGuard static public key")
	mlkemSHA256B64 := fs.String("mlkem-sha256-b64", "", "optional base64-encoded 32-byte SHA-256 ML-KEM-1024 public key commitment")
	mgmtIPStr := fs.String("mgmt-ip", "", "management overlay IPv4 address in 10.253.0.0/16")
	relayRegion := fs.String("relay-region", "", "preferred fallback relay region")
	username := fs.String("username", "", "optional lowercase DNS username label under user.i.retrocomp.network.")
	var underlaysFlag stringSliceFlag
	fs.Var(&underlaysFlag, "underlay", "underlay UDP endpoint host:port (repeatable)")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}

	wgKey, err := parseWGPubKey(*wgPubKeyB64)
	if err != nil {
		return fmt.Errorf("invalid --wg-pubkey-b64: %w", err)
	}
	var hasCommitment bool
	var mlkemCommitment [keytable.MLKEMCommitmentSize]byte
	if *mlkemSHA256B64 != "" {
		mlkemCommitment, err = parseSHA256B64(*mlkemSHA256B64)
		if err != nil {
			return fmt.Errorf("invalid --mlkem-sha256-b64: %w", err)
		}
		hasCommitment = true
	}
	if *username != "" {
		if err := keytable.ValidateUsername(*username); err != nil {
			return fmt.Errorf("invalid --username: %w", err)
		}
	}
	mgmtIP, err := parseIPv4(*mgmtIPStr)
	if err != nil {
		return fmt.Errorf("invalid --mgmt-ip: %w", err)
	}
	underlays, err := parseUnderlays(underlaysFlag)
	if err != nil {
		return fmt.Errorf("invalid --underlay: %w", err)
	}

	st, err := openStore(*dbPath, *keyFile, *leaseTTL)
	if err != nil {
		return err
	}
	var commitBytes []byte
	if hasCommitment {
		commitBytes = mlkemCommitment[:]
	}
	signed, opErr := st.EnrollNodeFull(*nodeID, wgKey, mgmtIP, underlays, nil, *relayRegion, commitBytes, *username)
	closeErr := st.Close()
	if opErr != nil {
		return opErr
	}
	if closeErr != nil {
		return fmt.Errorf("close store: %w", closeErr)
	}

	epoch, err := extractSignedEpoch(signed)
	if err != nil {
		return err
	}
	_, err = fmt.Fprintf(stdout, "enrolled node %d (mgmt=%s, epoch=%d)\n", *nodeID, keytable.FormatIPv4(mgmtIP), epoch)
	return err
}

func runSetMLKEMCommit(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("set-mlkem-commit", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db", "", "path to the coordination SQLite database")
	keyFile := fs.String("key-file", "", "path to the signing key file")
	leaseTTL := fs.Duration("lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	nodeID := fs.Uint64("node-id", 0, "enrolled non-zero node ID")
	mlkemSHA256B64 := fs.String("mlkem-sha256-b64", "", "base64-encoded 32-byte SHA-256 ML-KEM-1024 public key commitment")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *nodeID == 0 {
		return errors.New("--node-id must be non-zero")
	}
	commitment, err := parseSHA256B64(*mlkemSHA256B64)
	if err != nil {
		return fmt.Errorf("invalid --mlkem-sha256-b64: %w", err)
	}

	st, err := openStore(*dbPath, *keyFile, *leaseTTL)
	if err != nil {
		return err
	}
	signed, opErr := st.SetMLKEMCommitment(*nodeID, commitment)
	closeErr := st.Close()
	if opErr != nil {
		return opErr
	}
	if closeErr != nil {
		return fmt.Errorf("close store: %w", closeErr)
	}

	epoch, err := extractSignedEpoch(signed)
	if err != nil {
		return err
	}
	_, err = fmt.Fprintf(stdout, "set mlkem commitment for node %d (sha256=%s, epoch=%d)\n",
		*nodeID, base64.StdEncoding.EncodeToString(commitment[:]), epoch)
	return err
}

func runSetUsername(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("set-username", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db", "", "path to the coordination SQLite database")
	keyFile := fs.String("key-file", "", "path to the signing key file")
	leaseTTL := fs.Duration("lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	nodeID := fs.Uint64("node-id", 0, "enrolled non-zero node ID")
	username := fs.String("username", "", "lowercase DNS username label under user.i.retrocomp.network. (empty clears delegation)")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *nodeID == 0 {
		return errors.New("--node-id must be non-zero")
	}
	if *username != "" {
		if err := keytable.ValidateUsername(*username); err != nil {
			return fmt.Errorf("invalid --username: %w", err)
		}
	}

	st, err := openStore(*dbPath, *keyFile, *leaseTTL)
	if err != nil {
		return err
	}
	signed, opErr := st.SetUsername(*nodeID, *username)
	closeErr := st.Close()
	if opErr != nil {
		return opErr
	}
	if closeErr != nil {
		return fmt.Errorf("close store: %w", closeErr)
	}

	epoch, err := extractSignedEpoch(signed)
	if err != nil {
		return err
	}
	_, err = fmt.Fprintf(stdout, "set username for node %d (username=%q, epoch=%d)\n", *nodeID, *username, epoch)
	return err
}

func runRevoke(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("revoke", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db", "", "path to the coordination SQLite database")
	keyFile := fs.String("key-file", "", "path to the signing key file")
	leaseTTL := fs.Duration("lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	nodeID := fs.Uint64("node-id", 0, "node ID to revoke")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *nodeID == 0 {
		return errors.New("--node-id must be non-zero")
	}

	st, err := openStore(*dbPath, *keyFile, *leaseTTL)
	if err != nil {
		return err
	}
	signed, opErr := st.RevokeNode(*nodeID)
	closeErr := st.Close()
	if opErr != nil {
		return opErr
	}
	if closeErr != nil {
		return fmt.Errorf("close store: %w", closeErr)
	}

	epoch, err := extractSignedEpoch(signed)
	if err != nil {
		return err
	}
	_, err = fmt.Fprintf(stdout, "revoked node %d (epoch=%d)\n", *nodeID, epoch)
	return err
}

func runAllocate(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("allocate", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db", "", "path to the coordination SQLite database")
	keyFile := fs.String("key-file", "", "path to the signing key file")
	leaseTTL := fs.Duration("lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	nodeID := fs.Uint64("node-id", 0, "enrolled node ID")
	ipStr := fs.String("ip", "", "optional explicit client IP in 10.128.0.0/10 (omit to allocate next available)")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *nodeID == 0 {
		return errors.New("--node-id must be non-zero")
	}

	st, err := openStore(*dbPath, *keyFile, *leaseTTL)
	if err != nil {
		return err
	}

	var allocIP uint32
	var signed *rcnpb.SignedKeyTable
	var opErr error
	if *ipStr != "" {
		allocIP, err = parseIPv4(*ipStr)
		if err != nil {
			_ = st.Close() // Best-effort cleanup on flag parse error.
			return fmt.Errorf("invalid --ip: %w", err)
		}
		signed, opErr = st.AllocateClientIP(*nodeID, allocIP)
	} else {
		var info store.AllocationInfo
		info, signed, opErr = st.AllocateNextClientIP(*nodeID, 0)
		allocIP = info.Address
	}
	closeErr := st.Close()
	if opErr != nil {
		return opErr
	}
	if closeErr != nil {
		return fmt.Errorf("close store: %w", closeErr)
	}

	epoch, err := extractSignedEpoch(signed)
	if err != nil {
		return err
	}
	_, err = fmt.Fprintf(stdout, "allocated %s to node %d (epoch=%d)\n", keytable.FormatIPv4(allocIP), *nodeID, epoch)
	return err
}

func runRelease(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("release", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db", "", "path to the coordination SQLite database")
	keyFile := fs.String("key-file", "", "path to the signing key file")
	leaseTTL := fs.Duration("lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	nodeID := fs.Uint64("node-id", 0, "enrolled node ID")
	ipStr := fs.String("ip", "", "client overlay IP in 10.128.0.0/10 to release")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *nodeID == 0 {
		return errors.New("--node-id must be non-zero")
	}
	clientIP, err := parseIPv4(*ipStr)
	if err != nil {
		return fmt.Errorf("invalid --ip: %w", err)
	}

	st, err := openStore(*dbPath, *keyFile, *leaseTTL)
	if err != nil {
		return err
	}
	signed, opErr := st.ReleaseClientIP(*nodeID, clientIP)
	closeErr := st.Close()
	if opErr != nil {
		return opErr
	}
	if closeErr != nil {
		return fmt.Errorf("close store: %w", closeErr)
	}

	epoch, err := extractSignedEpoch(signed)
	if err != nil {
		return err
	}
	_, err = fmt.Fprintf(stdout, "released %s from node %d (epoch=%d)\n", keytable.FormatIPv4(clientIP), *nodeID, epoch)
	return err
}

func runBumpEpoch(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("bump-epoch", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db", "", "path to the coordination SQLite database")
	keyFile := fs.String("key-file", "", "path to the signing key file")
	leaseTTL := fs.Duration("lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	targetEpoch := fs.Uint64("to", 0, "target epoch strictly greater than the database's current epoch")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *targetEpoch == 0 {
		return errors.New("--to must be greater than zero")
	}

	st, err := openStore(*dbPath, *keyFile, *leaseTTL)
	if err != nil {
		return err
	}
	signed, opErr := st.BumpEpoch(*targetEpoch)
	closeErr := st.Close()
	if opErr != nil {
		return opErr
	}
	if closeErr != nil {
		return fmt.Errorf("close store: %w", closeErr)
	}

	epoch, err := extractSignedEpoch(signed)
	if err != nil {
		return err
	}
	_, err = fmt.Fprintf(stdout, "bumped epoch to %d\n", epoch)
	return err
}

func runListPeers(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("list-peers", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db", "", "path to the coordination SQLite database")
	keyFile := fs.String("key-file", "", "path to the signing key file")
	leaseTTL := fs.Duration("lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}

	st, err := openStore(*dbPath, *keyFile, *leaseTTL)
	if err != nil {
		return err
	}
	peers, opErr := st.ListPeers()
	closeErr := st.Close()
	if opErr != nil {
		return opErr
	}
	if closeErr != nil {
		return fmt.Errorf("close store: %w", closeErr)
	}

	for _, p := range peers {
		cips := make([]string, len(p.ClientIps))
		for i, cip := range p.ClientIps {
			cips[i] = keytable.FormatIPv4(cip.Address)
		}
		underlays := make([]string, len(p.UnderlayEndpoints))
		for i, u := range p.UnderlayEndpoints {
			underlays[i] = net.JoinHostPort(u.Host, strconv.FormatUint(uint64(u.Port), 10))
		}
		if _, err := fmt.Fprintf(
			stdout,
			"node=%d mgmt=%s wg_pubkey=%s client_ips=[%s] underlays=[%s] region=%q username=%q\n",
			p.NodeId,
			keytable.FormatIPv4(p.MgmtIp.Address),
			base64.StdEncoding.EncodeToString(p.WgPublicKey),
			strings.Join(cips, ","),
			strings.Join(underlays, ","),
			p.RelayRegion,
			p.Username,
		); err != nil {
			return err
		}
	}
	return nil
}

func runListRevoked(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("list-revoked", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db", "", "path to the coordination SQLite database")
	keyFile := fs.String("key-file", "", "path to the signing key file")
	leaseTTL := fs.Duration("lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}

	st, err := openStore(*dbPath, *keyFile, *leaseTTL)
	if err != nil {
		return err
	}
	revoked, opErr := st.ListRevoked()
	closeErr := st.Close()
	if opErr != nil {
		return opErr
	}
	if closeErr != nil {
		return fmt.Errorf("close store: %w", closeErr)
	}

	for _, r := range revoked {
		if _, err := fmt.Fprintf(
			stdout,
			"wg_pubkey=%s epoch=%d revoked_at=%s\n",
			base64.StdEncoding.EncodeToString(r.WGPublicKey[:]),
			r.Epoch,
			r.RevokedAt.UTC().Format(time.RFC3339),
		); err != nil {
			return err
		}
	}
	return nil
}

func runSignOTA(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("sign-ota", flag.ContinueOnError)
	fs.SetOutput(stderr)
	keyFile := fs.String("key-file", "", "path to the CRYPTO_SUITE_VERSION_V1 authority private key JSON")
	version := fs.String("version", "", "release version or tag (e.g., v0.1.0)")
	artifactPath := fs.String("artifact", "", "path to the release artifact file to sign")
	artifactName := fs.String("artifact-name", "", "manifest artifact_name (defaults to base name of --artifact)")
	outPath := fs.String("out", "release-manifest.json", "output path for the signed release manifest JSON")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *keyFile == "" {
		return errors.New("--key-file is required")
	}
	if *version == "" {
		return errors.New("--version is required")
	}
	if *artifactPath == "" {
		return errors.New("--artifact is required")
	}
	if *outPath == "" {
		return errors.New("--out must be non-empty")
	}

	name := *artifactName
	if name == "" {
		name = filepath.Base(*artifactPath)
	}

	signer, err := keytable.LoadSignerV1(*keyFile)
	if err != nil {
		return fmt.Errorf("load signer %q: %w", *keyFile, err)
	}
	artifactFile, err := openArtifactFile(*artifactPath)
	if err != nil {
		return fmt.Errorf("open artifact %q: %w", *artifactPath, err)
	}
	defer func() {
		// Read-only file; close error cannot affect bytes already hashed.
		_ = artifactFile.Close()
	}()

	manifest, err := updater.SignReleaseManifestReader(signer, *version, name, artifactFile, updater.MaxArtifactBytes)
	if err != nil {
		return fmt.Errorf("sign OTA manifest: %w", err)
	}

	raw, err := json.MarshalIndent(manifest, "", "  ")
	if err != nil {
		return fmt.Errorf("marshal OTA manifest: %w", err)
	}
	raw = append(raw, '\n')

	if err := atomicWriteFile(*outPath, raw, 0o644); err != nil {
		return fmt.Errorf("write OTA manifest %q: %w", *outPath, err)
	}

	_, err = fmt.Fprintf(
		stdout,
		"signed OTA manifest version=%q key_id=%q artifact_name=%q size_bytes=%d sha384_hex=%s out=%s\n",
		manifest.Version,
		manifest.KeyID,
		manifest.ArtifactName,
		manifest.SizeBytes,
		manifest.SHA384Hex,
		*outPath,
	)
	return err
}

func runVerifyOTA(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("verify-ota", flag.ContinueOnError)
	fs.SetOutput(stderr)
	pubFile := fs.String("pub-file", "", "path to the CRYPTO_SUITE_VERSION_V1 authority public key JSON")
	manifestPath := fs.String("manifest", "", "path to the signed release manifest JSON")
	artifactPath := fs.String("artifact", "", "path to the release artifact file to verify")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *pubFile == "" {
		return errors.New("--pub-file is required")
	}
	if *manifestPath == "" {
		return errors.New("--manifest is required")
	}
	if *artifactPath == "" {
		return errors.New("--artifact is required")
	}

	pubKey, err := keytable.LoadPublicKeyV1(*pubFile)
	if err != nil {
		return fmt.Errorf("load public key %q: %w", *pubFile, err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pubKey)
	if err != nil {
		return fmt.Errorf("create verifier: %w", err)
	}

	rawManifest, err := readFileCapped(*manifestPath, updater.MaxManifestBytes, updater.ErrManifestTooLarge)
	if err != nil {
		return fmt.Errorf("read manifest %q: %w", *manifestPath, err)
	}
	manifest, err := updater.ParseReleaseManifest(rawManifest)
	if err != nil {
		return fmt.Errorf("parse manifest %q: %w", *manifestPath, err)
	}

	artifactFile, err := openArtifactFile(*artifactPath)
	if err != nil {
		return fmt.Errorf("open artifact %q: %w", *artifactPath, err)
	}
	defer func() {
		// Read-only file; close error cannot affect bytes already verified.
		_ = artifactFile.Close()
	}()

	if err := updater.VerifyReleaseManifestReader(verifier, manifest, artifactFile); err != nil {
		return fmt.Errorf("verify OTA manifest: %w", err)
	}

	_, err = fmt.Fprintf(
		stdout,
		"verified OTA manifest version=%q key_id=%q artifact_name=%q size_bytes=%d sha384_hex=%s\n",
		manifest.Version,
		manifest.KeyID,
		manifest.ArtifactName,
		manifest.SizeBytes,
		manifest.SHA384Hex,
	)
	return err
}

func runBackup(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("backup", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db-path", "", "path to the SQLite database to back up")
	outPath := fs.String("out", "", "output file path, or '-' to stream binary SQLite database to stdout")
	force := fs.Bool("force", false, "overwrite an existing output file")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *dbPath == "" {
		return errors.New("--db-path is required")
	}
	if *outPath == "" {
		return errors.New("--out is required")
	}

	dbInfo, err := statRegularNonEmptyFile(*dbPath)
	if err != nil {
		return fmt.Errorf("source database %q: %w", *dbPath, err)
	}

	streamStdout := *outPath == "-"
	var canonOutPath string
	var tmpParentDir string
	if streamStdout {
		tmpParentDir = filepath.Dir(*dbPath)
	} else {
		canonOutPath, err = canonicalOutputPath(*outPath)
		if err != nil {
			return err
		}
		if err := rejectExistingDir(canonOutPath); err != nil {
			return err
		}
		if err := checkNoOverwrite(canonOutPath, *force); err != nil {
			return err
		}
		if outInfo, statErr := os.Stat(canonOutPath); statErr == nil && os.SameFile(dbInfo, outInfo) {
			return fmt.Errorf("--out %q refers to the same file as --db-path", *outPath)
		}
		tmpParentDir = filepath.Dir(canonOutPath)
	}

	// Create an owner-only (0700) staging directory inside tmpParentDir so
	// VACUUM INTO can create a fresh file without /tmp and without exposing the
	// backup to other local users before chmod 0600 + commit.
	tmpDir, err := os.MkdirTemp(tmpParentDir, ".rcn-noc-backup-*")
	if err != nil {
		return fmt.Errorf("create backup staging directory in %q: %w", tmpParentDir, err)
	}
	defer func() {
		_ = os.RemoveAll(tmpDir) // Best-effort cleanup of staging directory.
	}()
	tmpBackupPath, err := filepath.Abs(filepath.Join(tmpDir, "backup.sqlite"))
	if err != nil {
		return fmt.Errorf("resolve backup staging path: %w", err)
	}

	srcDB, err := openSQLiteForBackup(*dbPath)
	if err != nil {
		return fmt.Errorf("open source database %q: %w", *dbPath, err)
	}
	_, vacuumErr := srcDB.Exec("VACUUM INTO ?", tmpBackupPath)
	closeErr := srcDB.Close()
	if vacuumErr != nil {
		return fmt.Errorf("vacuum database %q: %w", *dbPath, vacuumErr)
	}
	if closeErr != nil {
		return fmt.Errorf("close source database %q: %w", *dbPath, closeErr)
	}

	if err := os.Chmod(tmpBackupPath, 0o600); err != nil {
		return fmt.Errorf("chmod backup temp file: %w", err)
	}

	if _, _, err := verifySQLiteIntegrity(tmpBackupPath); err != nil {
		return fmt.Errorf("verify backup integrity: %w", err)
	}

	if streamStdout {
		f, err := os.Open(tmpBackupPath)
		if err != nil {
			return fmt.Errorf("open verified backup: %w", err)
		}
		defer func() {
			// Read-only file; close error cannot affect bytes already streamed.
			_ = f.Close()
		}()
		if _, err := io.Copy(stdout, f); err != nil {
			return fmt.Errorf("stream backup to stdout: %w", err)
		}
		return nil
	}

	if err := syncFile(tmpBackupPath); err != nil {
		return fmt.Errorf("sync backup file: %w", err)
	}
	backupInfo, err := os.Stat(tmpBackupPath)
	if err != nil {
		return fmt.Errorf("stat verified backup: %w", err)
	}
	if err := commitFile(tmpBackupPath, canonOutPath, *force); err != nil {
		return fmt.Errorf("commit backup to %q: %w", *outPath, err)
	}

	_, err = fmt.Fprintf(stdout, "backed up %s to %s (%d bytes, integrity=ok)\n", *dbPath, *outPath, backupInfo.Size())
	return err
}

func runVerifyDB(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("verify-db", flag.ContinueOnError)
	fs.SetOutput(stderr)
	dbPath := fs.String("db-path", "", "path to the SQLite database to verify")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *dbPath == "" {
		return errors.New("--db-path is required")
	}

	if _, err := statRegularNonEmptyFile(*dbPath); err != nil {
		return fmt.Errorf("database %q: %w", *dbPath, err)
	}

	epoch, hasEpoch, err := verifySQLiteIntegrity(*dbPath)
	if err != nil {
		return err
	}
	if hasEpoch {
		_, err = fmt.Fprintf(stdout, "integrity=ok epoch=%s\n", epoch)
		return err
	}
	_, err = fmt.Fprintln(stdout, "integrity=ok")
	return err
}

func runGenCA(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("gen-ca", flag.ContinueOnError)
	fs.SetOutput(stderr)
	commonName := fs.String("common-name", "Retrocomp Network CA", "CA certificate CommonName")
	validDays := fs.Int("valid-days", 3650, "CA certificate validity period in days (> 0)")
	certOut := fs.String("cert-out", "", "output path for CA PEM certificate (mode 0644)")
	keyOut := fs.String("key-out", "", "output path for CA PEM private key (mode 0600)")
	force := fs.Bool("force", false, "overwrite existing output files")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *commonName == "" {
		return errors.New("--common-name must be non-empty")
	}
	validFor, err := parseValidDays(*validDays)
	if err != nil {
		return err
	}
	if *certOut == "" {
		return errors.New("--cert-out is required")
	}
	if *keyOut == "" {
		return errors.New("--key-out is required")
	}
	if same, err := pathsAlias(*certOut, *keyOut); err != nil {
		return err
	} else if same {
		return errors.New("--cert-out and --key-out must be distinct paths")
	}
	if err := rejectExistingDir(*certOut); err != nil {
		return err
	}
	if err := rejectExistingDir(*keyOut); err != nil {
		return err
	}
	if err := checkNoOverwrite(*certOut, *force); err != nil {
		return err
	}
	if err := checkNoOverwrite(*keyOut, *force); err != nil {
		return err
	}

	ca, err := auth.GenerateCA(*commonName, validFor)
	if err != nil {
		return fmt.Errorf("generate CA: %w", err)
	}
	defer zeroECDSAKey(ca.Key)

	keyDER, err := x509.MarshalECPrivateKey(ca.Key)
	if err != nil {
		return fmt.Errorf("marshal CA private key: %w", err)
	}
	defer clear(keyDER)

	keyPEM := pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: keyDER})
	defer clear(keyPEM)

	if err := writeCertAndKey(*certOut, *keyOut, ca.CertPEM, keyPEM, *force); err != nil {
		return err
	}

	_, err = fmt.Fprintf(
		stdout,
		"generated CA %q (not_after=%s, cert=%s, key=%s)\n",
		ca.Cert.Subject.CommonName,
		ca.Cert.NotAfter.UTC().Format(time.RFC3339),
		*certOut,
		*keyOut,
	)
	return err
}

func runIssueCert(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("issue-cert", flag.ContinueOnError)
	fs.SetOutput(stderr)
	caCertPath := fs.String("ca-cert", "", "path to CA PEM certificate")
	caKeyPath := fs.String("ca-key", "", "path to CA PEM private key")
	role := fs.String("role", "", "certificate role: node or coord")
	id := fs.Uint64("id", 0, "positive non-zero node or coordinator ID")
	dnsNamesRaw := fs.String("dns-names", "", "comma-separated DNS SANs (coord role only)")
	ipAddrsRaw := fs.String("ip-addrs", "", "comma-separated IP SANs (coord role only)")
	validDays := fs.Int("valid-days", 365, "certificate validity period in days (> 0)")
	certOut := fs.String("cert-out", "", "output path for issued PEM certificate (mode 0644)")
	keyOut := fs.String("key-out", "", "output path for issued PEM private key (mode 0600)")
	force := fs.Bool("force", false, "overwrite existing output files")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if *caCertPath == "" {
		return errors.New("--ca-cert is required")
	}
	if *caKeyPath == "" {
		return errors.New("--ca-key is required")
	}
	if *role != "node" && *role != "coord" {
		return fmt.Errorf("--role must be %q or %q, got %q", "node", "coord", *role)
	}
	if *id == 0 {
		return errors.New("--id must be greater than zero")
	}
	validFor, err := parseValidDays(*validDays)
	if err != nil {
		return err
	}
	if *certOut == "" {
		return errors.New("--cert-out is required")
	}
	if *keyOut == "" {
		return errors.New("--key-out is required")
	}
	if same, err := pathsAlias(*certOut, *keyOut); err != nil {
		return err
	} else if same {
		return errors.New("--cert-out and --key-out must be distinct paths")
	}
	for _, check := range []struct {
		outFlag, outPath string
		caFlag, caPath   string
	}{
		{"--cert-out", *certOut, "--ca-cert", *caCertPath},
		{"--cert-out", *certOut, "--ca-key", *caKeyPath},
		{"--key-out", *keyOut, "--ca-cert", *caCertPath},
		{"--key-out", *keyOut, "--ca-key", *caKeyPath},
	} {
		same, err := pathsAlias(check.outPath, check.caPath)
		if err != nil {
			return err
		}
		if same {
			return fmt.Errorf("%s %q must not alias %s %q", check.outFlag, check.outPath, check.caFlag, check.caPath)
		}
	}

	var dnsNames []string
	var ipAddrs []net.IP
	if *role == "node" {
		if *dnsNamesRaw != "" {
			return errors.New("--dns-names is not allowed for --role=node")
		}
		if *ipAddrsRaw != "" {
			return errors.New("--ip-addrs is not allowed for --role=node")
		}
	} else {
		dnsNames, err = parseCommaList(*dnsNamesRaw)
		if err != nil {
			return fmt.Errorf("invalid --dns-names: %w", err)
		}
		ipAddrs, err = parseCommaIPList(*ipAddrsRaw)
		if err != nil {
			return fmt.Errorf("invalid --ip-addrs: %w", err)
		}
		if len(dnsNames) == 0 && len(ipAddrs) == 0 {
			return errors.New("--role=coord requires at least one --dns-names or --ip-addrs SAN")
		}
	}

	if err := rejectExistingDir(*certOut); err != nil {
		return err
	}
	if err := rejectExistingDir(*keyOut); err != nil {
		return err
	}
	if err := checkNoOverwrite(*certOut, *force); err != nil {
		return err
	}
	if err := checkNoOverwrite(*keyOut, *force); err != nil {
		return err
	}

	ca, err := loadCAFromPEMFiles(*caCertPath, *caKeyPath)
	if err != nil {
		return err
	}
	defer zeroECDSAKey(ca.Key)

	now := time.Now().UTC()
	if now.Before(ca.Cert.NotBefore) {
		return fmt.Errorf("CA certificate %q is not yet valid (not_before=%s)", *caCertPath, ca.Cert.NotBefore.UTC().Format(time.RFC3339))
	}
	if now.After(ca.Cert.NotAfter) {
		return fmt.Errorf("CA certificate %q has expired (not_after=%s)", *caCertPath, ca.Cert.NotAfter.UTC().Format(time.RFC3339))
	}
	if now.Add(validFor).After(ca.Cert.NotAfter) {
		return fmt.Errorf("--valid-days %d extends beyond CA certificate expiration (%s)", *validDays, ca.Cert.NotAfter.UTC().Format(time.RFC3339))
	}

	var certPEM, keyPEM []byte
	if *role == "node" {
		certPEM, keyPEM, err = ca.IssueNodeCert(*id, validFor)
	} else {
		certPEM, keyPEM, err = issueCoordCert(ca, *id, dnsNames, ipAddrs, validFor)
	}
	if err != nil {
		return fmt.Errorf("issue %s certificate: %w", *role, err)
	}
	defer clear(keyPEM)

	if err := writeCertAndKey(*certOut, *keyOut, certPEM, keyPEM, *force); err != nil {
		return err
	}

	_, err = fmt.Fprintf(
		stdout,
		"issued %s cert id=%d (cert=%s, key=%s)\n",
		*role,
		*id,
		*certOut,
		*keyOut,
	)
	return err
}

func statRegularNonEmptyFile(path string) (os.FileInfo, error) {
	info, err := os.Stat(path)
	if err != nil {
		return nil, err
	}
	if info.IsDir() {
		return nil, fmt.Errorf("%q is a directory", path)
	}
	if info.Size() == 0 {
		return nil, fmt.Errorf("%q is empty", path)
	}
	return info, nil
}

func sqliteReadOnlyDSN(dbPath string) (string, error) {
	absPath, err := filepath.Abs(dbPath)
	if err != nil {
		return "", fmt.Errorf("resolve path %q: %w", dbPath, err)
	}
	u := url.URL{
		Scheme:   "file",
		Path:     filepath.ToSlash(absPath),
		RawQuery: "mode=ro",
	}
	return u.String(), nil
}

func openSQLiteForBackup(dbPath string) (*sql.DB, error) {
	dsn, err := sqliteReadOnlyDSN(dbPath)
	if err != nil {
		return nil, err
	}
	db, err := sql.Open("sqlite", dsn)
	if err != nil {
		return nil, err
	}
	db.SetMaxOpenConns(1)
	// Use MEMORY temp_store so VACUUM INTO works under readOnlyRootFilesystem
	// with no /tmp mount. Do not set query_only=ON because SQLite checks it
	// before executing VACUUM INTO even though only the destination is written.
	pragmas := []string{
		"PRAGMA busy_timeout = 5000;",
		"PRAGMA temp_store = MEMORY;",
	}
	for _, p := range pragmas {
		if _, err := db.Exec(p); err != nil {
			_ = db.Close() // Best-effort cleanup on pragma failure.
			return nil, fmt.Errorf("apply pragma %q: %w", p, err)
		}
	}
	return db, nil
}

func openSQLiteReadOnly(dbPath string) (*sql.DB, error) {
	dsn, err := sqliteReadOnlyDSN(dbPath)
	if err != nil {
		return nil, err
	}
	db, err := sql.Open("sqlite", dsn)
	if err != nil {
		return nil, err
	}
	db.SetMaxOpenConns(1)
	// Use MEMORY temp_store so operations work under readOnlyRootFilesystem
	// with no /tmp mount.
	pragmas := []string{
		"PRAGMA query_only = ON;",
		"PRAGMA busy_timeout = 5000;",
		"PRAGMA temp_store = MEMORY;",
	}
	for _, p := range pragmas {
		if _, err := db.Exec(p); err != nil {
			_ = db.Close() // Best-effort cleanup on pragma failure.
			return nil, fmt.Errorf("apply pragma %q: %w", p, err)
		}
	}
	return db, nil
}

func verifySQLiteIntegrity(dbPath string) (epoch string, hasEpoch bool, err error) {
	db, err := openSQLiteReadOnly(dbPath)
	if err != nil {
		return "", false, fmt.Errorf("open database %q read-only: %w", dbPath, err)
	}
	defer func() {
		// Read-only connection; close error cannot alter verification results.
		_ = db.Close()
	}()

	rows, err := db.Query("PRAGMA integrity_check;")
	if err != nil {
		return "", false, fmt.Errorf("run PRAGMA integrity_check: %w", err)
	}
	var results []string
	for rows.Next() {
		var msg string
		if scanErr := rows.Scan(&msg); scanErr != nil {
			_ = rows.Close() // Best-effort close on scan error.
			return "", false, fmt.Errorf("scan PRAGMA integrity_check: %w", scanErr)
		}
		if len(results) < maxIntegrityMessages {
			results = append(results, msg)
		}
	}
	iterErr := rows.Err()
	_ = rows.Close() // Read-only rows close before optional meta lookup.
	if iterErr != nil {
		return "", false, fmt.Errorf("iterate PRAGMA integrity_check: %w", iterErr)
	}
	if len(results) != 1 || results[0] != "ok" {
		return "", false, fmt.Errorf("integrity_check failed: %s", strings.Join(results, "; "))
	}

	epoch, hasEpoch, err = queryOptionalMetaEpoch(db)
	if err != nil {
		return "", false, err
	}
	return epoch, hasEpoch, nil
}

func queryOptionalMetaEpoch(db *sql.DB) (string, bool, error) {
	rows, err := db.Query("PRAGMA table_info(meta);")
	if err != nil {
		return "", false, fmt.Errorf("inspect meta table schema: %w", err)
	}
	cols := make(map[string]bool)
	for rows.Next() {
		var cid int
		var name, colType string
		var notNull, pk int
		var dflt sql.NullString
		if scanErr := rows.Scan(&cid, &name, &colType, &notNull, &dflt, &pk); scanErr != nil {
			_ = rows.Close() // Best-effort close on scan error.
			return "", false, fmt.Errorf("scan meta table_info: %w", scanErr)
		}
		cols[strings.ToLower(name)] = true
	}
	iterErr := rows.Err()
	_ = rows.Close() // Read-only rows close before querying meta.
	if iterErr != nil {
		return "", false, fmt.Errorf("iterate meta table_info: %w", iterErr)
	}
	if len(cols) == 0 {
		return "", false, nil
	}

	// Primary coord/store schema: meta(id INTEGER PRIMARY KEY CHECK (id = 1), epoch INTEGER NOT NULL, latest_signed_pb BLOB NOT NULL).
	if cols["epoch"] {
		var ep int64
		query := "SELECT epoch FROM meta LIMIT 1"
		if cols["id"] {
			query = "SELECT epoch FROM meta WHERE id = 1"
		}
		err := db.QueryRow(query).Scan(&ep)
		if errors.Is(err, sql.ErrNoRows) {
			return "", false, nil
		}
		if err != nil {
			return "", false, fmt.Errorf("query meta epoch: %w", err)
		}
		if ep < 0 {
			return "", false, fmt.Errorf("corrupt negative meta epoch %d", ep)
		}
		return strconv.FormatInt(ep, 10), true, nil
	}

	// Fallback key/value meta schema: meta(key, value) with key = 'epoch'.
	if cols["key"] && cols["value"] {
		var val string
		err := db.QueryRow("SELECT value FROM meta WHERE key = 'epoch'").Scan(&val)
		if errors.Is(err, sql.ErrNoRows) {
			return "", false, nil
		}
		if err != nil {
			return "", false, fmt.Errorf("query meta epoch key: %w", err)
		}
		return val, true, nil
	}

	return "", false, nil
}

func syncFile(path string) error {
	f, err := os.Open(path)
	if err != nil {
		return err
	}
	syncErr := f.Sync()
	closeErr := f.Close()
	if syncErr != nil {
		return syncErr
	}
	return closeErr
}

func parseValidDays(days int) (time.Duration, error) {
	if days <= 0 {
		return 0, fmt.Errorf("--valid-days must be positive, got %d", days)
	}
	if int64(days) > maxCertValidDays {
		return 0, fmt.Errorf("--valid-days %d exceeds maximum supported duration", days)
	}
	return time.Duration(days) * 24 * time.Hour, nil
}

func parseCommaList(raw string) ([]string, error) {
	if raw == "" {
		return nil, nil
	}
	parts := strings.Split(raw, ",")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		trimmed := strings.TrimSpace(p)
		if trimmed == "" {
			return nil, fmt.Errorf("empty entry in %q", raw)
		}
		out = append(out, trimmed)
	}
	return out, nil
}

func parseCommaIPList(raw string) ([]net.IP, error) {
	entries, err := parseCommaList(raw)
	if err != nil {
		return nil, err
	}
	if len(entries) == 0 {
		return nil, nil
	}
	ips := make([]net.IP, 0, len(entries))
	for _, entry := range entries {
		addr, err := netip.ParseAddr(entry)
		if err != nil || addr.Zone() != "" {
			return nil, fmt.Errorf("%q is not a valid IP address", entry)
		}
		if addr.Is4() {
			b := addr.As4()
			ips = append(ips, net.IP(b[:]))
		} else {
			b := addr.As16()
			ips = append(ips, net.IP(b[:]))
		}
	}
	return ips, nil
}

func loadCAFromPEMFiles(certPath, keyPath string) (*auth.CA, error) {
	certPEM, err := readFileCapped(certPath, maxPEMFileBytes, errors.New("CA certificate file too large"))
	if err != nil {
		return nil, fmt.Errorf("read CA cert %q: %w", certPath, err)
	}
	certBlock, certRest := pem.Decode(certPEM)
	if certBlock == nil || certBlock.Type != "CERTIFICATE" || len(bytes.TrimSpace(certRest)) != 0 {
		return nil, fmt.Errorf("parse CA cert %q: expected a single PEM CERTIFICATE block", certPath)
	}
	caCert, err := x509.ParseCertificate(certBlock.Bytes)
	if err != nil {
		return nil, fmt.Errorf("parse CA cert %q: %w", certPath, err)
	}
	if !caCert.BasicConstraintsValid || !caCert.IsCA {
		return nil, fmt.Errorf("certificate %q is not a CA certificate", certPath)
	}
	if caCert.KeyUsage != 0 && caCert.KeyUsage&x509.KeyUsageCertSign == 0 {
		return nil, fmt.Errorf("certificate %q lacks keyCertSign usage", certPath)
	}
	now := time.Now().UTC()
	if now.Before(caCert.NotBefore) {
		return nil, fmt.Errorf("CA certificate %q is not yet valid (not_before=%s)", certPath, caCert.NotBefore.UTC().Format(time.RFC3339))
	}
	if now.After(caCert.NotAfter) {
		return nil, fmt.Errorf("CA certificate %q has expired (not_after=%s)", certPath, caCert.NotAfter.UTC().Format(time.RFC3339))
	}

	keyPEM, err := readFileCapped(keyPath, maxPEMFileBytes, errors.New("CA private key file too large"))
	if err != nil {
		return nil, fmt.Errorf("read CA key %q: %w", keyPath, err)
	}
	defer clear(keyPEM)

	keyBlock, keyRest := pem.Decode(keyPEM)
	if keyBlock == nil || len(bytes.TrimSpace(keyRest)) != 0 {
		return nil, fmt.Errorf("parse CA key %q: expected a single PEM private key block", keyPath)
	}
	defer clear(keyBlock.Bytes)

	var caKey *ecdsa.PrivateKey
	switch keyBlock.Type {
	case "EC PRIVATE KEY":
		caKey, err = x509.ParseECPrivateKey(keyBlock.Bytes)
		if err != nil {
			return nil, fmt.Errorf("parse EC CA private key %q: %w", keyPath, err)
		}
	case "PRIVATE KEY":
		parsed, parseErr := x509.ParsePKCS8PrivateKey(keyBlock.Bytes)
		if parseErr != nil {
			return nil, fmt.Errorf("parse PKCS#8 CA private key %q: %w", keyPath, parseErr)
		}
		var ok bool
		caKey, ok = parsed.(*ecdsa.PrivateKey)
		if !ok {
			return nil, fmt.Errorf("CA private key %q is not an ECDSA key", keyPath)
		}
	default:
		return nil, fmt.Errorf("parse CA key %q: unsupported PEM block type %q", keyPath, keyBlock.Type)
	}

	if !caKey.PublicKey.Equal(caCert.PublicKey) {
		zeroECDSAKey(caKey)
		return nil, fmt.Errorf("CA private key %q does not match CA certificate %q", keyPath, certPath)
	}

	return &auth.CA{
		Cert:    caCert,
		CertPEM: certPEM,
		Key:     caKey,
	}, nil
}

func issueCoordCert(ca *auth.CA, id uint64, dnsNames []string, ips []net.IP, validFor time.Duration) (certPEM, keyPEM []byte, err error) {
	if id == 0 {
		return nil, nil, errors.New("coord ID must be non-zero")
	}
	if len(dnsNames) == 0 && len(ips) == 0 {
		return nil, nil, errors.New("at least one DNS name or IP address SAN is required for coord cert")
	}
	if validFor <= 0 {
		return nil, nil, fmt.Errorf("validFor must be positive, got %v", validFor)
	}

	serial, err := randomCertSerial()
	if err != nil {
		return nil, nil, err
	}
	leafKey, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	if err != nil {
		return nil, nil, fmt.Errorf("generate P-384 leaf key: %w", err)
	}
	defer zeroECDSAKey(leafKey)

	now := time.Now().UTC()
	if now.Before(ca.Cert.NotBefore) {
		return nil, nil, fmt.Errorf("CA certificate is not yet valid (not_before=%s)", ca.Cert.NotBefore.UTC().Format(time.RFC3339))
	}
	if now.After(ca.Cert.NotAfter) {
		return nil, nil, fmt.Errorf("CA certificate has expired (not_after=%s)", ca.Cert.NotAfter.UTC().Format(time.RFC3339))
	}
	if now.Add(validFor).After(ca.Cert.NotAfter) {
		return nil, nil, fmt.Errorf("requested certificate validity (%v) extends beyond CA expiration (%s)", validFor, ca.Cert.NotAfter.UTC().Format(time.RFC3339))
	}
	tmpl := &x509.Certificate{
		SerialNumber: serial,
		Subject: pkix.Name{
			CommonName: fmt.Sprintf("coord-%d", id-1),
		},
		NotBefore:             now.Add(-time.Minute),
		NotAfter:              now.Add(validFor),
		KeyUsage:              x509.KeyUsageDigitalSignature,
		ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth, x509.ExtKeyUsageClientAuth},
		BasicConstraintsValid: true,
		DNSNames:              append([]string(nil), dnsNames...),
		IPAddresses:           append([]net.IP(nil), ips...),
		URIs: []*url.URL{
			{
				Scheme: "spiffe",
				Host:   auth.SPIFFETrustDomain,
				Path:   "/coord/" + strconv.FormatUint(id, 10),
			},
		},
	}

	der, err := x509.CreateCertificate(rand.Reader, tmpl, ca.Cert, &leafKey.PublicKey, ca.Key)
	if err != nil {
		return nil, nil, fmt.Errorf("sign coord certificate: %w", err)
	}
	keyDER, err := x509.MarshalECPrivateKey(leafKey)
	if err != nil {
		return nil, nil, fmt.Errorf("marshal coord private key: %w", err)
	}
	defer clear(keyDER)

	certPEM = pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der})
	keyPEM = pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: keyDER})
	return certPEM, keyPEM, nil
}

func randomCertSerial() (*big.Int, error) {
	limit := new(big.Int).Lsh(big.NewInt(1), 128)
	n, err := rand.Int(rand.Reader, limit)
	if err != nil {
		return nil, fmt.Errorf("generate certificate serial: %w", err)
	}
	if n.Sign() == 0 {
		n.SetInt64(1)
	}
	return n, nil
}

func zeroECDSAKey(key *ecdsa.PrivateKey) {
	if key == nil || key.D == nil {
		return
	}
	clear(key.D.Bits())
}

func canonicalOutputPath(p string) (string, error) {
	if p == "" {
		return "", errors.New("output path must be non-empty")
	}
	if realPath, err := filepath.EvalSymlinks(p); err == nil {
		return absResolvedPath(realPath, p)
	}

	if strings.HasSuffix(p, string(os.PathSeparator)) {
		return "", fmt.Errorf("invalid file output path %q", p)
	}
	rawParent, base := splitRawPath(p)
	if base == "" || base == "." || base == ".." {
		return "", fmt.Errorf("invalid file output path %q", p)
	}

	realParent, err := filepath.EvalSymlinks(rawParent)
	if err != nil {
		return "", fmt.Errorf("resolve directory for %q: %w", p, err)
	}
	absParent, err := absResolvedPath(realParent, p)
	if err != nil {
		return "", err
	}
	return filepath.Join(absParent, base), nil
}

func absResolvedPath(resolved, orig string) (string, error) {
	abs, err := filepath.Abs(resolved)
	if err != nil {
		return "", fmt.Errorf("resolve path %q: %w", orig, err)
	}
	if !filepath.IsAbs(resolved) {
		if evalAbs, evalErr := filepath.EvalSymlinks(abs); evalErr == nil {
			return evalAbs, nil
		}
	}
	return abs, nil
}

func splitRawPath(p string) (parent, base string) {
	trimmed := p
	for len(trimmed) > 1 && trimmed[len(trimmed)-1] == os.PathSeparator {
		trimmed = trimmed[:len(trimmed)-1]
	}
	idx := strings.LastIndexByte(trimmed, os.PathSeparator)
	switch {
	case idx < 0:
		return ".", trimmed
	case idx == 0:
		return string(os.PathSeparator), trimmed[1:]
	default:
		return trimmed[:idx], trimmed[idx+1:]
	}
}

func canonicalPathsAlias(canonA, canonB string) bool {
	if canonA == canonB {
		return true
	}
	infoA, errA := os.Stat(canonA)
	infoB, errB := os.Stat(canonB)
	return errA == nil && errB == nil && os.SameFile(infoA, infoB)
}

func pathsAlias(a, b string) (bool, error) {
	canonA, err := canonicalOutputPath(a)
	if err != nil {
		return false, err
	}
	canonB, err := canonicalOutputPath(b)
	if err != nil {
		return false, err
	}
	return canonicalPathsAlias(canonA, canonB), nil
}

func rejectExistingDir(path string) error {
	if info, err := os.Stat(path); err == nil && info.IsDir() {
		return fmt.Errorf("output path %q is a directory", path)
	}
	return nil
}

func checkNoOverwrite(path string, force bool) error {
	if force {
		return nil
	}
	if _, err := os.Lstat(path); err == nil {
		return fmt.Errorf("output file %q already exists (pass --force to overwrite): %w", path, os.ErrExist)
	} else if !errors.Is(err, os.ErrNotExist) {
		return fmt.Errorf("stat output file %q: %w", path, err)
	}
	return nil
}

func commitFile(tmpPath, dstPath string, force bool) error {
	if !force {
		if err := os.Link(tmpPath, dstPath); err != nil {
			if errors.Is(err, os.ErrExist) {
				return fmt.Errorf("output file %q already exists (pass --force to overwrite): %w", dstPath, err)
			}
			return fmt.Errorf("link %q: %w", dstPath, err)
		}
		_ = os.Remove(tmpPath) // Best-effort cleanup of staging path; dstPath holds the link.
		return nil
	}
	if err := rejectExistingDir(dstPath); err != nil {
		return err
	}
	if err := os.Rename(tmpPath, dstPath); err != nil {
		return fmt.Errorf("rename %q: %w", dstPath, err)
	}
	return nil
}

func writeCertAndKey(certOut, keyOut string, certPEM, keyPEM []byte, force bool) error {
	canonCertOut, err := canonicalOutputPath(certOut)
	if err != nil {
		return err
	}
	canonKeyOut, err := canonicalOutputPath(keyOut)
	if err != nil {
		return err
	}
	if canonicalPathsAlias(canonCertOut, canonKeyOut) {
		return errors.New("--cert-out and --key-out must be distinct paths")
	}
	if err := rejectExistingDir(canonCertOut); err != nil {
		return err
	}
	if err := rejectExistingDir(canonKeyOut); err != nil {
		return err
	}
	if err := checkNoOverwrite(canonCertOut, force); err != nil {
		return err
	}
	if err := checkNoOverwrite(canonKeyOut, force); err != nil {
		return err
	}

	keyTmp, err := writeTempFile(canonKeyOut, keyPEM, 0o600)
	if err != nil {
		return fmt.Errorf("stage private key %q: %w", keyOut, err)
	}
	keyCommitted := false
	defer func() {
		if !keyCommitted {
			_ = os.Remove(keyTmp) // Best-effort cleanup of uncommitted key temp file.
		}
	}()

	certTmp, err := writeTempFile(canonCertOut, certPEM, 0o644)
	if err != nil {
		return fmt.Errorf("stage certificate %q: %w", certOut, err)
	}
	certCommitted := false
	defer func() {
		if !certCommitted {
			_ = os.Remove(certTmp) // Best-effort cleanup of uncommitted cert temp file.
		}
	}()

	if err := commitFile(keyTmp, canonKeyOut, force); err != nil {
		return fmt.Errorf("commit private key %q: %w", keyOut, err)
	}
	keyCommitted = true

	if err := commitFile(certTmp, canonCertOut, force); err != nil {
		if !force {
			_ = os.Remove(canonKeyOut) // Best-effort rollback so failed commit never leaves an orphaned key.
		}
		return fmt.Errorf("commit certificate %q: %w", certOut, err)
	}
	certCommitted = true
	return nil
}

func openArtifactFile(path string) (*os.File, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	info, err := f.Stat()
	if err != nil {
		_ = f.Close() // Best-effort cleanup on stat error.
		return nil, err
	}
	if info.IsDir() {
		_ = f.Close() // Best-effort cleanup on directory error.
		return nil, fmt.Errorf("%q is a directory", path)
	}
	if info.Mode().IsRegular() && info.Size() > updater.MaxArtifactBytes {
		_ = f.Close() // Best-effort cleanup on oversized artifact.
		return nil, fmt.Errorf("%w: %d bytes > %d", updater.ErrArtifactTooLarge, info.Size(), updater.MaxArtifactBytes)
	}
	return f, nil
}

func readFileCapped(path string, maxBytes int64, tooLargeErr error) ([]byte, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer func() {
		// Read-only file; close error cannot affect bytes already read.
		_ = f.Close()
	}()

	info, err := f.Stat()
	if err != nil {
		return nil, err
	}
	if info.IsDir() {
		return nil, fmt.Errorf("%q is a directory", path)
	}
	if info.Size() > maxBytes {
		return nil, fmt.Errorf("%w: %d bytes > %d", tooLargeErr, info.Size(), maxBytes)
	}

	data, err := io.ReadAll(io.LimitReader(f, maxBytes+1))
	if err != nil {
		return nil, err
	}
	if int64(len(data)) > maxBytes {
		return nil, fmt.Errorf("%w: file exceeded %d bytes", tooLargeErr, maxBytes)
	}
	return data, nil
}

func writeTempFile(path string, data []byte, perm os.FileMode) (string, error) {
	canonPath, err := canonicalOutputPath(path)
	if err != nil {
		return "", err
	}
	dir := filepath.Dir(canonPath)
	tmp, err := os.CreateTemp(dir, ".rcn-noc-*.tmp")
	if err != nil {
		return "", fmt.Errorf("create temp file: %w", err)
	}
	tmpPath := tmp.Name()
	keep := false
	closed := false
	defer func() {
		if !closed {
			_ = tmp.Close() // Best-effort cleanup on error path.
		}
		if !keep {
			_ = os.Remove(tmpPath) // Best-effort cleanup of failed temp file.
		}
	}()

	if err := tmp.Chmod(perm); err != nil {
		return "", fmt.Errorf("chmod temp file: %w", err)
	}
	if _, err := tmp.Write(data); err != nil {
		return "", fmt.Errorf("write temp file: %w", err)
	}
	if err := tmp.Sync(); err != nil {
		return "", fmt.Errorf("sync temp file: %w", err)
	}
	if err := tmp.Close(); err != nil {
		closed = true
		return "", fmt.Errorf("close temp file: %w", err)
	}
	closed = true
	keep = true
	return tmpPath, nil
}

func atomicWriteFile(path string, data []byte, perm os.FileMode) error {
	canonPath, err := canonicalOutputPath(path)
	if err != nil {
		return err
	}
	tmpPath, err := writeTempFile(canonPath, data, perm)
	if err != nil {
		return err
	}
	if err := os.Rename(tmpPath, canonPath); err != nil {
		_ = os.Remove(tmpPath) // Best-effort cleanup of uncommitted temp file.
		return fmt.Errorf("rename temp file: %w", err)
	}
	return nil
}

func openStore(dbPath, keyFile string, leaseTTL time.Duration) (*store.SQLiteStore, error) {
	if dbPath == "" {
		return nil, errors.New("--db is required")
	}
	if keyFile == "" {
		return nil, errors.New("--key-file is required")
	}
	signer, err := keytable.LoadSignerV1(keyFile)
	if err != nil {
		return nil, fmt.Errorf("load signer %q: %w", keyFile, err)
	}
	st, err := store.NewSQLiteStore(dbPath, signer, leaseTTL, time.Now)
	if err != nil {
		return nil, fmt.Errorf("open store %q: %w", dbPath, err)
	}
	return st, nil
}

func parseIPv4(s string) (uint32, error) {
	if s == "" {
		return 0, errors.New("IPv4 address is required")
	}
	addr, err := netip.ParseAddr(s)
	if err != nil || !addr.Is4() {
		return 0, fmt.Errorf("%q is not a valid IPv4 address", s)
	}
	b := addr.As4()
	return keytable.IPv4(b[0], b[1], b[2], b[3]), nil
}

func parseWGPubKey(b64 string) ([keytable.WGKeySize]byte, error) {
	var out [keytable.WGKeySize]byte
	if b64 == "" {
		return out, errors.New("base64 WireGuard public key is required")
	}
	raw, err := base64.StdEncoding.DecodeString(b64)
	if err != nil {
		return out, fmt.Errorf("decode base64: %w", err)
	}
	if err := keytable.ValidateWGPublicKey(raw); err != nil {
		return out, err
	}
	copy(out[:], raw)
	return out, nil
}

func parseSHA256B64(b64 string) ([keytable.MLKEMCommitmentSize]byte, error) {
	var out [keytable.MLKEMCommitmentSize]byte
	if b64 == "" {
		return out, errors.New("base64 SHA-256 commitment is required")
	}
	raw, err := base64.StdEncoding.DecodeString(b64)
	if err != nil {
		return out, fmt.Errorf("decode base64: %w", err)
	}
	if len(raw) != keytable.MLKEMCommitmentSize {
		return out, fmt.Errorf("expected %d bytes, got %d", keytable.MLKEMCommitmentSize, len(raw))
	}
	copy(out[:], raw)
	if out == ([keytable.MLKEMCommitmentSize]byte{}) {
		return out, errors.New("SHA-256 commitment must be non-zero")
	}
	return out, nil
}

func parseUnderlays(vals []string) ([]*rcnpb.UnderlayEndpoint, error) {
	if len(vals) == 0 {
		return nil, nil
	}
	out := make([]*rcnpb.UnderlayEndpoint, 0, len(vals))
	for _, entry := range vals {
		host, portStr, err := net.SplitHostPort(entry)
		if err != nil {
			return nil, fmt.Errorf("parse %q as host:port: %w", entry, err)
		}
		port, err := strconv.ParseUint(portStr, 10, 16)
		if err != nil || port == 0 {
			return nil, fmt.Errorf("invalid port in %q", entry)
		}
		out = append(out, &rcnpb.UnderlayEndpoint{Host: host, Port: uint32(port)})
	}
	return out, nil
}

func extractSignedEpoch(skt *rcnpb.SignedKeyTable) (uint64, error) {
	kt := &rcnpb.KeyTable{}
	if err := proto.Unmarshal(skt.CanonicalPayload, kt); err != nil {
		return 0, fmt.Errorf("decode signed key table: %w", err)
	}
	return kt.Epoch, nil
}

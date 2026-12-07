// The rcn-noc command is the NOC administration CLI for the Retrocomp Network
// (RCN) Central Coordination Server, operating directly on the persistent
// SQLite coordination database and CRYPTO_SUITE_VERSION_V1 authority key files.
package main

import (
	"encoding/base64"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"net"
	"net/netip"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"time"

	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/store"
	"retrocomp.network/endpoint/updater"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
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
		return errors.New("subcommand required (gen-key, enroll, set-mlkem-commit, set-username, revoke, allocate, release, bump-epoch, list-peers, list-revoked, sign-ota, verify-ota)")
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

func atomicWriteFile(path string, data []byte, perm os.FileMode) error {
	dir := filepath.Dir(path)
	tmp, err := os.CreateTemp(dir, ".release-manifest-*.tmp")
	if err != nil {
		return fmt.Errorf("create temp file: %w", err)
	}
	tmpPath := tmp.Name()
	committed := false
	closed := false
	defer func() {
		if !closed {
			_ = tmp.Close() // Best-effort cleanup on error path.
		}
		if !committed {
			_ = os.Remove(tmpPath) // Best-effort cleanup of uncommitted temp file.
		}
	}()

	if err := tmp.Chmod(perm); err != nil {
		return fmt.Errorf("chmod temp file: %w", err)
	}
	if _, err := tmp.Write(data); err != nil {
		return fmt.Errorf("write temp file: %w", err)
	}
	if err := tmp.Sync(); err != nil {
		return fmt.Errorf("sync temp file: %w", err)
	}
	if err := tmp.Close(); err != nil {
		closed = true
		return fmt.Errorf("close temp file: %w", err)
	}
	closed = true

	if err := os.Rename(tmpPath, path); err != nil {
		return fmt.Errorf("rename temp file: %w", err)
	}
	committed = true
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

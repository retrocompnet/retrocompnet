package merkle_test

import (
	"bytes"
	"crypto/sha512"
	"encoding/binary"
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"slices"
	"strconv"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/pkg/merkle"
)

func genSeed(t *testing.T) uint64 {
	t.Helper()
	var seed uint64
	if raw := os.Getenv("RCN_GEN_SEED"); raw != "" {
		parsed, err := strconv.ParseUint(raw, 0, 64)
		if err != nil {
			t.Fatalf("parse RCN_GEN_SEED=%q: %v", raw, err)
		}
		seed = parsed
	} else {
		seed = uint64(time.Now().UnixNano())
	}
	t.Logf("generative seed=%d (reproduce with RCN_GEN_SEED=%d)", seed, seed)
	return seed
}

func testSignerAndVerifier(t *testing.T, keyID string) (*keytable.SignerV1, *keytable.Verifier) {
	t.Helper()
	signer, err := keytable.GenerateSignerV1(keyID)
	if err != nil {
		t.Fatalf("GenerateSignerV1(%q) error: %v", keyID, err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	return signer, verifier
}

func makePeer(nodeID uint64, region string) *rcnpb.PeerRecord {
	var wgKey [keytable.WGKeySize]byte
	binary.BigEndian.PutUint64(wgKey[0:8], nodeID)
	binary.BigEndian.PutUint64(wgKey[8:16], nodeID^0x5a5a5a5a5a5a5a5a)
	binary.BigEndian.PutUint64(wgKey[16:24], nodeID*1315423911)
	binary.BigEndian.PutUint64(wgKey[24:32], ^nodeID)
	wgKey[keytable.WGKeySize-1] &= 0x7f

	hi := byte((nodeID >> 8) & 0xff)
	lo := byte(nodeID & 0xff)
	if hi == 0 && lo == 0 {
		lo = 1
	}
	return &rcnpb.PeerRecord{
		NodeId:      nodeID,
		WgPublicKey: wgKey[:],
		MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, hi, lo)},
		ClientIps: []*rcnpb.Ipv4Address{
			{Address: keytable.IPv4(10, byte(128+((nodeID>>16)&0x3f)), hi, lo)},
		},
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{
			{Host: fmt.Sprintf("198.51.100.%d", 1+(nodeID%250)), Port: uint32(51820 + (nodeID % 1000))},
		},
		RelayRegion: region,
	}
}

func makeKeyTable(epoch uint64, issued, expires int64, count int) *rcnpb.KeyTable {
	peers := make([]*rcnpb.PeerRecord, 0, count)
	for i := 1; i <= count; i++ {
		peers = append(peers, makePeer(uint64(i), "us-east"))
	}
	return &rcnpb.KeyTable{
		Epoch:         epoch,
		IssuedAtUnix:  issued,
		ExpiresAtUnix: expires,
		Peers:         peers,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}
}

func remotePeerFetcher(kt *rcnpb.KeyTable, tree *merkle.Tree) (func(uint64) (*rcnpb.PeerRecord, *merkle.Proof, error), *int) {
	byID := make(map[uint64]*rcnpb.PeerRecord, len(kt.Peers))
	for _, p := range kt.Peers {
		byID[p.NodeId] = p
	}
	calls := new(int)
	fn := func(nodeID uint64) (*rcnpb.PeerRecord, *merkle.Proof, error) {
		*calls++
		p, ok := byID[nodeID]
		if !ok {
			return nil, nil, merkle.ErrPeerNotFound
		}
		proof, err := tree.InclusionProof(nodeID)
		if err != nil {
			return nil, nil, err
		}
		return proto.Clone(p).(*rcnpb.PeerRecord), proof, nil
	}
	return fn, calls
}

func TestMerkleDeterminismAndValidation(t *testing.T) {
	t.Parallel()

	// Empty KeyTable produces deterministic non-zero root hash.
	emptyKT := makeKeyTable(1, 100, 200, 0)
	emptyTree, err := merkle.BuildFromKeyTable(emptyKT)
	if err != nil {
		t.Fatalf("BuildFromKeyTable(empty) error: %v", err)
	}
	if emptyTree.LeafCount() != 0 || emptyTree.Epoch() != 1 {
		t.Fatalf("emptyTree metadata = (leaves=%d epoch=%d), want (0, 1)", emptyTree.LeafCount(), emptyTree.Epoch())
	}
	if emptyTree.Root() == ([sha512.Size384]byte{}) {
		t.Fatal("emptyTree.Root() is all zeros, want domain-separated SHA-384(0x02)")
	}

	// Single-leaf tree.
	singleKT := makeKeyTable(2, 100, 200, 1)
	singleTree, err := merkle.BuildFromKeyTable(singleKT)
	if err != nil {
		t.Fatalf("BuildFromKeyTable(single) error: %v", err)
	}
	if singleTree.Root() == emptyTree.Root() {
		t.Fatal("singleTree.Root() unexpectedly equals emptyTree.Root()")
	}

	// Canonical KeyTable builds deterministically, while unsorted peers are rejected.
	kt1 := makeKeyTable(3, 100, 200, 25)
	kt1Clone := proto.Clone(kt1).(*rcnpb.KeyTable)

	tree1, err := merkle.BuildFromKeyTable(kt1)
	if err != nil {
		t.Fatalf("BuildFromKeyTable(kt1) error: %v", err)
	}
	tree1Clone, err := merkle.BuildFromKeyTable(kt1Clone)
	if err != nil {
		t.Fatalf("BuildFromKeyTable(kt1Clone) error: %v", err)
	}
	if tree1.Root() != tree1Clone.Root() {
		t.Fatalf("Merkle roots differed across identical canonical KeyTables: %x != %x", tree1.Root(), tree1Clone.Root())
	}

	ktUnsorted := proto.Clone(kt1).(*rcnpb.KeyTable)
	slices.Reverse(ktUnsorted.Peers)
	if _, err := merkle.BuildFromKeyTable(ktUnsorted); !errors.Is(err, keytable.ErrUnsortedPeers) {
		t.Errorf("BuildFromKeyTable(unsorted peers) error = %v, want %v", err, keytable.ErrUnsortedPeers)
	}

	// Invalid KeyTable must be rejected.
	badKT := proto.Clone(kt1).(*rcnpb.KeyTable)
	badKT.Peers[0].NodeId = 0
	if _, err := merkle.BuildFromKeyTable(badKT); !errors.Is(err, keytable.ErrInvalidNodeID) {
		t.Errorf("BuildFromKeyTable(invalid) error = %v, want %v", err, keytable.ErrInvalidNodeID)
	}
}

func TestMerkleInclusionProofAndTamperRejection(t *testing.T) {
	t.Parallel()

	kt := makeKeyTable(5, 100, 200, 19)
	tree, err := merkle.BuildFromKeyTable(kt)
	if err != nil {
		t.Fatalf("BuildFromKeyTable() error: %v", err)
	}

	for _, p := range kt.Peers {
		proof, err := tree.InclusionProof(p.NodeId)
		if err != nil {
			t.Fatalf("InclusionProof(%d) error: %v", p.NodeId, err)
		}
		if err := merkle.VerifyInclusionProof(tree.Root(), p, proof); err != nil {
			t.Fatalf("VerifyInclusionProof(%d) error: %v", p.NodeId, err)
		}
	}

	if _, err := tree.InclusionProof(9999); !errors.Is(err, merkle.ErrPeerNotFound) {
		t.Errorf("InclusionProof(missing) error = %v, want %v", err, merkle.ErrPeerNotFound)
	}

	target := kt.Peers[7]
	validProof, err := tree.InclusionProof(target.NodeId)
	if err != nil {
		t.Fatalf("InclusionProof(target) error: %v", err)
	}

	cloneProof := func(pr *merkle.Proof) *merkle.Proof {
		return &merkle.Proof{
			NodeID:    pr.NodeID,
			LeafIndex: pr.LeafIndex,
			LeafCount: pr.LeafCount,
			Steps:     append([]merkle.ProofStep(nil), pr.Steps...),
		}
	}

	cases := []struct {
		name    string
		root    [sha512.Size384]byte
		peer    *rcnpb.PeerRecord
		proof   *merkle.Proof
		wantErr error
	}{
		{
			name:    "nil_proof",
			root:    tree.Root(),
			peer:    target,
			proof:   nil,
			wantErr: merkle.ErrNilProof,
		},
		{
			name: "tampered_peer_region",
			root: tree.Root(),
			peer: func() *rcnpb.PeerRecord {
				c := proto.Clone(target).(*rcnpb.PeerRecord)
				c.RelayRegion = "tampered"
				return c
			}(),
			proof:   cloneProof(validProof),
			wantErr: merkle.ErrInvalidProof,
		},
		{
			name: "tampered_sibling_hash",
			root: tree.Root(),
			peer: target,
			proof: func() *merkle.Proof {
				c := cloneProof(validProof)
				c.Steps[0].SiblingHash[0] ^= 0x80
				return c
			}(),
			wantErr: merkle.ErrInvalidProof,
		},
		{
			name: "flipped_sibling_direction",
			root: tree.Root(),
			peer: target,
			proof: func() *merkle.Proof {
				c := cloneProof(validProof)
				c.Steps[0].SiblingIsLeft = !c.Steps[0].SiblingIsLeft
				return c
			}(),
			wantErr: merkle.ErrInvalidProof,
		},
		{
			name: "truncated_steps",
			root: tree.Root(),
			peer: target,
			proof: func() *merkle.Proof {
				c := cloneProof(validProof)
				c.Steps = c.Steps[:len(c.Steps)-1]
				return c
			}(),
			wantErr: merkle.ErrInvalidProof,
		},
		{
			name: "wrong_root",
			root: func() [sha512.Size384]byte {
				r := tree.Root()
				r[0] ^= 0x01
				return r
			}(),
			peer:    target,
			proof:   cloneProof(validProof),
			wantErr: merkle.ErrInvalidProof,
		},
		{
			name:    "wrong_peer_for_proof",
			root:    tree.Root(),
			peer:    kt.Peers[0],
			proof:   cloneProof(validProof),
			wantErr: merkle.ErrInvalidProof,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			err := merkle.VerifyInclusionProof(tc.root, tc.peer, tc.proof)
			if !errors.Is(err, tc.wantErr) {
				t.Errorf("VerifyInclusionProof(%s) error = %v, want %v", tc.name, err, tc.wantErr)
			}
		})
	}
}

func TestVerifyInclusionProofWithLeafCountAndReconcileRejectsForgedLeafCount(t *testing.T) {
	t.Parallel()

	// Build a 3-leaf tree:
	//   leaf 0 has path [SiblingIsLeft=false] (identical shape to leaf 0 of a 2-leaf tree)
	//   leaf 1 has path [SiblingIsLeft=false, SiblingIsLeft=true] (identical shape to leaf 2 of a 4-leaf tree)
	//   leaf 2 has path [SiblingIsLeft=true, SiblingIsLeft=true] (identical shape to leaf 3 of a 4-leaf tree)
	now := time.Unix(1_700_000_000, 0).UTC()
	kt3 := makeKeyTable(2, now.Unix(), now.Add(time.Hour).Unix(), 3)
	tree3, err := merkle.BuildFromKeyTable(kt3)
	if err != nil {
		t.Fatalf("BuildFromKeyTable(3) error: %v", err)
	}

	proof0, err := tree3.InclusionProof(kt3.Peers[0].NodeId)
	if err != nil {
		t.Fatalf("InclusionProof(leaf 0) error: %v", err)
	}
	proof1, err := tree3.InclusionProof(kt3.Peers[1].NodeId)
	if err != nil {
		t.Fatalf("InclusionProof(leaf 1) error: %v", err)
	}
	proof2, err := tree3.InclusionProof(kt3.Peers[2].NodeId)
	if err != nil {
		t.Fatalf("InclusionProof(leaf 2) error: %v", err)
	}

	// Valid proofs with matching expectedLeafCount=3 succeed.
	for i, pr := range []*merkle.Proof{proof0, proof1, proof2} {
		if err := merkle.VerifyInclusionProof(tree3.Root(), kt3.Peers[i], pr); err != nil {
			t.Fatalf("VerifyInclusionProof(valid leaf %d) error: %v", i, err)
		}
		if err := merkle.VerifyInclusionProofWithLeafCount(tree3.Root(), 3, kt3.Peers[i], pr); err != nil {
			t.Fatalf("VerifyInclusionProofWithLeafCount(valid leaf %d) error: %v", i, err)
		}
	}

	// Forged proof claiming LeafCount=2 (same LeafIndex=0 and Steps as 3-leaf tree leaf 0).
	forgedLeafCount2 := &merkle.Proof{
		NodeID:    proof0.NodeID,
		LeafIndex: 0,
		LeafCount: 2,
		Steps:     append([]merkle.ProofStep(nil), proof0.Steps...),
	}
	if err := merkle.VerifyInclusionProof(tree3.Root(), kt3.Peers[0], forgedLeafCount2); !errors.Is(err, merkle.ErrInvalidProof) {
		t.Errorf("VerifyInclusionProof(forged LeafCount=2) error = %v, want %v", err, merkle.ErrInvalidProof)
	}
	if err := merkle.VerifyInclusionProofWithLeafCount(tree3.Root(), 3, kt3.Peers[0], forgedLeafCount2); !errors.Is(err, merkle.ErrInvalidProof) || !errors.Is(err, merkle.ErrLeafCountMismatch) {
		t.Errorf("VerifyInclusionProofWithLeafCount(forged LeafCount=2) error = %v, want ErrInvalidProof & ErrLeafCountMismatch", err)
	}

	// Forged proof claiming LeafCount=4 (same Steps as 3-leaf tree leaf 1 at LeafIndex=2).
	forgedLeafCount4 := &merkle.Proof{
		NodeID:    proof1.NodeID,
		LeafIndex: 2,
		LeafCount: 4,
		Steps:     append([]merkle.ProofStep(nil), proof1.Steps...),
	}
	if err := merkle.VerifyInclusionProof(tree3.Root(), kt3.Peers[1], forgedLeafCount4); !errors.Is(err, merkle.ErrInvalidProof) {
		t.Errorf("VerifyInclusionProof(forged LeafCount=4, idx=2) error = %v, want %v", err, merkle.ErrInvalidProof)
	}
	if err := merkle.VerifyInclusionProofWithLeafCount(tree3.Root(), 3, kt3.Peers[1], forgedLeafCount4); !errors.Is(err, merkle.ErrInvalidProof) || !errors.Is(err, merkle.ErrLeafCountMismatch) {
		t.Errorf("VerifyInclusionProofWithLeafCount(forged LeafCount=4, idx=2) error = %v, want ErrInvalidProof & ErrLeafCountMismatch", err)
	}

	// Forged proof claiming LeafCount=4 (same Steps as 3-leaf tree leaf 2 at LeafIndex=3).
	forgedLeafCount4Leaf3 := &merkle.Proof{
		NodeID:    proof2.NodeID,
		LeafIndex: 3,
		LeafCount: 4,
		Steps:     append([]merkle.ProofStep(nil), proof2.Steps...),
	}
	if err := merkle.VerifyInclusionProof(tree3.Root(), kt3.Peers[2], forgedLeafCount4Leaf3); !errors.Is(err, merkle.ErrInvalidProof) {
		t.Errorf("VerifyInclusionProof(forged LeafCount=4, idx=3) error = %v, want %v", err, merkle.ErrInvalidProof)
	}
	if err := merkle.VerifyInclusionProofWithLeafCount(tree3.Root(), 3, kt3.Peers[2], forgedLeafCount4Leaf3); !errors.Is(err, merkle.ErrInvalidProof) || !errors.Is(err, merkle.ErrLeafCountMismatch) {
		t.Errorf("VerifyInclusionProofWithLeafCount(forged LeafCount=4, idx=3) error = %v, want ErrInvalidProof & ErrLeafCountMismatch", err)
	}

	// Nil proof rejected with ErrNilProof.
	if err := merkle.VerifyInclusionProofWithLeafCount(tree3.Root(), 3, kt3.Peers[0], nil); !errors.Is(err, merkle.ErrNilProof) {
		t.Errorf("VerifyInclusionProofWithLeafCount(nil) error = %v, want %v", err, merkle.ErrNilProof)
	}

	// ReconcileAntiEntropy must reject forged LeafCount proofs in both diff-mode and full-mode.
	signer, verifier := testSignerAndVerifier(t, "coord-leafcount-v1")
	smr, err := merkle.SignMerkleRoot(signer, tree3, kt3.IssuedAtUnix, kt3.ExpiresAtUnix)
	if err != nil {
		t.Fatalf("SignMerkleRoot() error: %v", err)
	}
	ihave := &merkle.IHaveMsg{Root: *smr}

	localKT := proto.Clone(kt3).(*rcnpb.KeyTable)
	localKT.Epoch = 1
	localKT.Peers[0].RelayRegion = "old-region"

	t.Run("reconcile_diff_rejects_forged_leafcount_2", func(t *testing.T) {
		t.Parallel()
		fetch := func(nodeID uint64) (*rcnpb.PeerRecord, *merkle.Proof, error) {
			if nodeID == kt3.Peers[0].NodeId {
				return proto.Clone(kt3.Peers[0]).(*rcnpb.PeerRecord), forgedLeafCount2, nil
			}
			return nil, nil, merkle.ErrPeerNotFound
		}
		_, _, err := merkle.ReconcileAntiEntropy(verifier, localKT, ihave, fetch, []uint64{kt3.Peers[0].NodeId}, now)
		if !errors.Is(err, merkle.ErrInvalidProof) || !errors.Is(err, merkle.ErrLeafCountMismatch) {
			t.Errorf("ReconcileAntiEntropy(diff, forged LeafCount=2) error = %v, want ErrInvalidProof & ErrLeafCountMismatch", err)
		}
	})

	t.Run("reconcile_diff_rejects_forged_leafcount_4", func(t *testing.T) {
		t.Parallel()
		localDiff1 := proto.Clone(kt3).(*rcnpb.KeyTable)
		localDiff1.Epoch = 1
		localDiff1.Peers[1].RelayRegion = "old-region"
		fetch := func(nodeID uint64) (*rcnpb.PeerRecord, *merkle.Proof, error) {
			if nodeID == kt3.Peers[1].NodeId {
				return proto.Clone(kt3.Peers[1]).(*rcnpb.PeerRecord), forgedLeafCount4, nil
			}
			return nil, nil, merkle.ErrPeerNotFound
		}
		_, _, err := merkle.ReconcileAntiEntropy(verifier, localDiff1, ihave, fetch, []uint64{kt3.Peers[1].NodeId}, now)
		if !errors.Is(err, merkle.ErrInvalidProof) || !errors.Is(err, merkle.ErrLeafCountMismatch) {
			t.Errorf("ReconcileAntiEntropy(diff, forged LeafCount=4) error = %v, want ErrInvalidProof & ErrLeafCountMismatch", err)
		}
	})

	t.Run("reconcile_full_rejects_forged_leafcount_2", func(t *testing.T) {
		t.Parallel()
		baseFetch, _ := remotePeerFetcher(kt3, tree3)
		forgedFetch := func(nodeID uint64) (*rcnpb.PeerRecord, *merkle.Proof, error) {
			if nodeID == kt3.Peers[0].NodeId {
				return proto.Clone(kt3.Peers[0]).(*rcnpb.PeerRecord), forgedLeafCount2, nil
			}
			return baseFetch(nodeID)
		}
		_, _, err := merkle.ReconcileAntiEntropy(verifier, nil, ihave, forgedFetch, []uint64{1, 2, 3}, now)
		if !errors.Is(err, merkle.ErrInvalidProof) || !errors.Is(err, merkle.ErrLeafCountMismatch) {
			t.Errorf("ReconcileAntiEntropy(full, forged LeafCount=2) error = %v, want ErrInvalidProof & ErrLeafCountMismatch", err)
		}
	})
}

func TestSubtreeHashesAndDiffNodeIDs(t *testing.T) {
	t.Parallel()

	ktA := makeKeyTable(1, 100, 200, 64)
	ktB := proto.Clone(ktA).(*rcnpb.KeyTable)
	ktB.Epoch = 2
	// Modify 2 peers out of 64.
	ktB.Peers[4].RelayRegion = "eu-central"
	ktB.Peers[51].RelayRegion = "ap-northeast"

	treeA, err := merkle.BuildFromKeyTable(ktA)
	if err != nil {
		t.Fatalf("BuildFromKeyTable(A) error: %v", err)
	}
	treeB, err := merkle.BuildFromKeyTable(ktB)
	if err != nil {
		t.Fatalf("BuildFromKeyTable(B) error: %v", err)
	}

	if diff := treeA.DiffNodeIDs(treeA); len(diff) != 0 {
		t.Fatalf("DiffNodeIDs(self) = %v, want empty", diff)
	}

	diff := treeA.DiffNodeIDs(treeB)
	want := []uint64{5, 52}
	if !slices.Equal(diff, want) {
		t.Fatalf("DiffNodeIDs(A, B) = %v, want %v", diff, want)
	}

	hashesA := treeA.SubtreeHashes(2)
	hashesB := treeB.SubtreeHashes(2)
	if hashesA[""] == hashesB[""] {
		t.Fatal("root subtree hash should differ")
	}
	// Subtree "01" covers indices [16..32) (NodeIDs 17..32), untouched -> identical hash!
	if hashesA["01"] != hashesB["01"] {
		t.Fatal("untouched subtree \"01\" hash should match between A and B")
	}
	// Subtree "10" covers indices [32..48) (NodeIDs 33..48), untouched -> identical hash!
	if hashesA["10"] != hashesB["10"] {
		t.Fatal("untouched subtree \"10\" hash should match between A and B")
	}
}

func TestSignedMerkleRootSignAndVerify(t *testing.T) {
	t.Parallel()

	signer, verifier := testSignerAndVerifier(t, "coord-merkle-v1")
	now := time.Unix(1_700_000_000, 0).UTC()

	kt := makeKeyTable(10, now.Unix(), now.Add(time.Hour).Unix(), 12)
	tree, err := merkle.BuildFromKeyTable(kt)
	if err != nil {
		t.Fatalf("BuildFromKeyTable() error: %v", err)
	}

	smr, err := merkle.SignMerkleRoot(signer, tree, kt.IssuedAtUnix, kt.ExpiresAtUnix)
	if err != nil {
		t.Fatalf("SignMerkleRoot() error: %v", err)
	}
	if err := merkle.VerifyMerkleRoot(verifier, smr, now); err != nil {
		t.Fatalf("VerifyMerkleRoot(valid) error: %v", err)
	}

	// Zero-duration and inverted leases must be rejected by both signing and verification.
	if _, err := merkle.SignMerkleRoot(signer, tree, now.Unix(), now.Unix()); !errors.Is(err, keytable.ErrInvalidLease) {
		t.Errorf("SignMerkleRoot(zero duration) error = %v, want %v", err, keytable.ErrInvalidLease)
	}
	if _, err := merkle.SignMerkleRoot(signer, tree, now.Unix(), now.Unix()-1); !errors.Is(err, keytable.ErrInvalidLease) {
		t.Errorf("SignMerkleRoot(inverted) error = %v, want %v", err, keytable.ErrInvalidLease)
	}

	// Expired lease must be rejected.
	if err := merkle.VerifyMerkleRoot(verifier, smr, now.Add(time.Hour+time.Second)); !errors.Is(err, keytable.ErrLeaseExpired) {
		t.Errorf("VerifyMerkleRoot(expired) error = %v, want %v", err, keytable.ErrLeaseExpired)
	}

	// Tampering with any field must fail verification.
	cloneSMR := func(s *merkle.SignedMerkleRoot) *merkle.SignedMerkleRoot {
		c := *s
		c.ECDSASig = bytes.Clone(s.ECDSASig)
		c.MLDSASig = bytes.Clone(s.MLDSASig)
		return &c
	}

	zeroLeaseSMR := cloneSMR(smr)
	zeroLeaseSMR.ExpiresAtUnix = zeroLeaseSMR.IssuedAtUnix
	if err := merkle.VerifyMerkleRoot(verifier, zeroLeaseSMR, now); !errors.Is(err, keytable.ErrInvalidLease) {
		t.Errorf("VerifyMerkleRoot(zero duration) error = %v, want %v", err, keytable.ErrInvalidLease)
	}
	invertedLeaseSMR := cloneSMR(smr)
	invertedLeaseSMR.ExpiresAtUnix = invertedLeaseSMR.IssuedAtUnix - 1
	if err := merkle.VerifyMerkleRoot(verifier, invertedLeaseSMR, now); !errors.Is(err, keytable.ErrInvalidLease) {
		t.Errorf("VerifyMerkleRoot(inverted) error = %v, want %v", err, keytable.ErrInvalidLease)
	}

	tamperedEpoch := cloneSMR(smr)
	tamperedEpoch.Epoch++
	if err := merkle.VerifyMerkleRoot(verifier, tamperedEpoch, now); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("VerifyMerkleRoot(tamperedEpoch) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}

	tamperedRoot := cloneSMR(smr)
	tamperedRoot.Root[0] ^= 0x01
	if err := merkle.VerifyMerkleRoot(verifier, tamperedRoot, now); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("VerifyMerkleRoot(tamperedRoot) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}

	tamperedCount := cloneSMR(smr)
	tamperedCount.LeafCount++
	if err := merkle.VerifyMerkleRoot(verifier, tamperedCount, now); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("VerifyMerkleRoot(tamperedCount) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}

	tamperedECDSA := cloneSMR(smr)
	tamperedECDSA.ECDSASig[0] ^= 0xff
	if err := merkle.VerifyMerkleRoot(verifier, tamperedECDSA, now); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("VerifyMerkleRoot(tamperedECDSA) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}

	tamperedMLDSA := cloneSMR(smr)
	tamperedMLDSA.MLDSASig[0] ^= 0xff
	if err := merkle.VerifyMerkleRoot(verifier, tamperedMLDSA, now); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("VerifyMerkleRoot(tamperedMLDSA) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}
}

func TestReconcileAntiEntropyFetchesOnlyChangedLeaves(t *testing.T) {
	t.Parallel()

	signer, verifier := testSignerAndVerifier(t, "coord-reconcile-v1")
	now := time.Unix(1_700_000_000, 0).UTC()

	localKT := makeKeyTable(1, now.Unix(), now.Add(time.Hour).Unix(), 100)
	remoteKT := proto.Clone(localKT).(*rcnpb.KeyTable)
	remoteKT.Epoch = 2
	// Mutate exactly 2 out of 100 peers.
	remoteKT.Peers[16].RelayRegion = "eu-west"
	remoteKT.Peers[82].UnderlayEndpoints = []*rcnpb.UnderlayEndpoint{{Host: "203.0.113.83", Port: 51999}}

	localTree, err := merkle.BuildFromKeyTable(localKT)
	if err != nil {
		t.Fatalf("BuildFromKeyTable(local) error: %v", err)
	}
	remoteTree, err := merkle.BuildFromKeyTable(remoteKT)
	if err != nil {
		t.Fatalf("BuildFromKeyTable(remote) error: %v", err)
	}
	smr, err := merkle.SignMerkleRoot(signer, remoteTree, remoteKT.IssuedAtUnix, remoteKT.ExpiresAtUnix)
	if err != nil {
		t.Fatalf("SignMerkleRoot() error: %v", err)
	}
	ihave := &merkle.IHaveMsg{Root: *smr}

	// Subtest 1: Using DiffNodeIDs fetches literally 2 out of 100 peers.
	t.Run("diff_ids_exact_2_of_100", func(t *testing.T) {
		t.Parallel()
		diffIDs := localTree.DiffNodeIDs(remoteTree)
		if !slices.Equal(diffIDs, []uint64{17, 83}) {
			t.Fatalf("DiffNodeIDs() = %v, want [17 83]", diffIDs)
		}

		fetch, calls := remotePeerFetcher(remoteKT, remoteTree)
		reconciled, fetched, err := merkle.ReconcileAntiEntropy(verifier, localKT, ihave, fetch, diffIDs, now)
		if err != nil {
			t.Fatalf("ReconcileAntiEntropy() error: %v", err)
		}
		if fetched != 2 || *calls != 2 {
			t.Fatalf("fetched=%d calls=%d, want 2", fetched, *calls)
		}
		if !proto.Equal(reconciled, remoteKT) {
			t.Fatal("reconciled KeyTable does not equal remoteKT")
		}
	})

	// Subtest 2: Using full remotePeerIDs prunes untouched subtrees and fetches far fewer than 100 peers.
	t.Run("full_ids_pruned_subtrees", func(t *testing.T) {
		t.Parallel()
		allRemoteIDs := make([]uint64, len(remoteKT.Peers))
		for i, p := range remoteKT.Peers {
			allRemoteIDs[i] = p.NodeId
		}

		fetch, calls := remotePeerFetcher(remoteKT, remoteTree)
		reconciled, fetched, err := merkle.ReconcileAntiEntropy(verifier, localKT, ihave, fetch, allRemoteIDs, now)
		if err != nil {
			t.Fatalf("ReconcileAntiEntropy(full IDs) error: %v", err)
		}
		if fetched != *calls || fetched >= 25 {
			t.Fatalf("fetched=%d calls=%d, want sub-linear pruned fetch count (< 25 out of 100)", fetched, *calls)
		}
		if !proto.Equal(reconciled, remoteKT) {
			t.Fatal("reconciled KeyTable does not equal remoteKT")
		}
	})

	// Subtest 3: Adding 2 new peers to 98 existing peers via full remotePeerIDs fetches literally 2 peers.
	t.Run("full_ids_2_added_of_100", func(t *testing.T) {
		t.Parallel()
		kt98 := makeKeyTable(1, now.Unix(), now.Add(time.Hour).Unix(), 98)
		kt100 := makeKeyTable(2, now.Unix(), now.Add(time.Hour).Unix(), 100)
		tree100, err := merkle.BuildFromKeyTable(kt100)
		if err != nil {
			t.Fatalf("BuildFromKeyTable(100) error: %v", err)
		}
		smr100, err := merkle.SignMerkleRoot(signer, tree100, kt100.IssuedAtUnix, kt100.ExpiresAtUnix)
		if err != nil {
			t.Fatalf("SignMerkleRoot(100) error: %v", err)
		}
		allIDs := make([]uint64, len(kt100.Peers))
		for i, p := range kt100.Peers {
			allIDs[i] = p.NodeId
		}

		fetch, calls := remotePeerFetcher(kt100, tree100)
		reconciled, fetched, err := merkle.ReconcileAntiEntropy(verifier, kt98, &merkle.IHaveMsg{Root: *smr100}, fetch, allIDs, now)
		if err != nil {
			t.Fatalf("ReconcileAntiEntropy(2 added) error: %v", err)
		}
		if fetched != 2 || *calls != 2 {
			t.Fatalf("fetched=%d calls=%d, want 2", fetched, *calls)
		}
		if !proto.Equal(reconciled, kt100) {
			t.Fatal("reconciled KeyTable does not equal kt100")
		}
	})

	// Subtest 4: Tampered fetched peer fails closed against signed root.
	t.Run("tampered_fetched_peer_rejected", func(t *testing.T) {
		t.Parallel()
		diffIDs := localTree.DiffNodeIDs(remoteTree)
		baseFetch, _ := remotePeerFetcher(remoteKT, remoteTree)
		tamperedFetch := func(id uint64) (*rcnpb.PeerRecord, *merkle.Proof, error) {
			p, pr, err := baseFetch(id)
			if err != nil {
				return nil, nil, err
			}
			p.RelayRegion = "evil-mitm"
			return p, pr, nil
		}
		if _, _, err := merkle.ReconcileAntiEntropy(verifier, localKT, ihave, tamperedFetch, diffIDs, now); !errors.Is(err, merkle.ErrInvalidProof) {
			t.Errorf("ReconcileAntiEntropy(tampered) error = %v, want %v", err, merkle.ErrInvalidProof)
		}
	})
}

func TestReconcileAntiEntropyStrictEpochMonotonicity(t *testing.T) {
	t.Parallel()

	signer, verifier := testSignerAndVerifier(t, "coord-epoch-mono-v1")
	now := time.Unix(1_700_000_000, 0).UTC()

	signKT := func(t *testing.T, kt *rcnpb.KeyTable) (*merkle.Tree, *merkle.IHaveMsg) {
		t.Helper()
		tree, err := merkle.BuildFromKeyTable(kt)
		if err != nil {
			t.Fatalf("BuildFromKeyTable(epoch=%d) error: %v", kt.Epoch, err)
		}
		smr, err := merkle.SignMerkleRoot(signer, tree, kt.IssuedAtUnix, kt.ExpiresAtUnix)
		if err != nil {
			t.Fatalf("SignMerkleRoot(epoch=%d) error: %v", kt.Epoch, err)
		}
		return tree, &merkle.IHaveMsg{Root: *smr}
	}

	t.Run("rejects_epoch_zero_with_nil_local", func(t *testing.T) {
		t.Parallel()
		kt0 := makeKeyTable(0, now.Unix(), now.Add(time.Hour).Unix(), 3)
		tree0, ihave0 := signKT(t, kt0)
		fetch, calls := remotePeerFetcher(kt0, tree0)
		_, _, err := merkle.ReconcileAntiEntropy(verifier, nil, ihave0, fetch, []uint64{1, 2, 3}, now)
		if !errors.Is(err, keytable.ErrEpochRollback) {
			t.Fatalf("ReconcileAntiEntropy(nil local, epoch=0) error = %v, want %v", err, keytable.ErrEpochRollback)
		}
		if *calls != 0 {
			t.Errorf("fetch calls = %d, want 0", *calls)
		}
	})

	t.Run("rejects_same_epoch_even_with_identical_root_or_mutated_lease", func(t *testing.T) {
		t.Parallel()
		localKT := makeKeyTable(5, now.Unix(), now.Add(time.Hour).Unix(), 4)
		sameKT := proto.Clone(localKT).(*rcnpb.KeyTable)
		sameKT.ExpiresAtUnix = now.Add(2 * time.Hour).Unix()
		sameTree, sameIHave := signKT(t, sameKT)
		fetch, calls := remotePeerFetcher(sameKT, sameTree)

		_, _, err := merkle.ReconcileAntiEntropy(verifier, localKT, sameIHave, fetch, []uint64{1, 2, 3, 4}, now)
		if !errors.Is(err, keytable.ErrEpochRollback) {
			t.Fatalf("ReconcileAntiEntropy(same epoch=5) error = %v, want %v", err, keytable.ErrEpochRollback)
		}
		if *calls != 0 {
			t.Errorf("fetch calls = %d, want 0", *calls)
		}
	})

	t.Run("rejects_older_epoch_rollback", func(t *testing.T) {
		t.Parallel()
		localKT := makeKeyTable(5, now.Unix(), now.Add(time.Hour).Unix(), 4)
		oldKT := makeKeyTable(4, now.Unix(), now.Add(time.Hour).Unix(), 4)
		oldTree, oldIHave := signKT(t, oldKT)
		fetch, calls := remotePeerFetcher(oldKT, oldTree)

		_, _, err := merkle.ReconcileAntiEntropy(verifier, localKT, oldIHave, fetch, []uint64{1, 2, 3, 4}, now)
		if !errors.Is(err, keytable.ErrEpochRollback) {
			t.Fatalf("ReconcileAntiEntropy(older epoch 4 < 5) error = %v, want %v", err, keytable.ErrEpochRollback)
		}
		if *calls != 0 {
			t.Errorf("fetch calls = %d, want 0", *calls)
		}
	})

	t.Run("accepts_strict_increase_from_nil_and_existing_local", func(t *testing.T) {
		t.Parallel()
		kt1 := makeKeyTable(1, now.Unix(), now.Add(time.Hour).Unix(), 4)
		tree1, ihave1 := signKT(t, kt1)
		fetch1, _ := remotePeerFetcher(kt1, tree1)
		got1, _, err := merkle.ReconcileAntiEntropy(verifier, nil, ihave1, fetch1, []uint64{1, 2, 3, 4}, now)
		if err != nil {
			t.Fatalf("ReconcileAntiEntropy(nil local, epoch=1) error: %v", err)
		}
		if !proto.Equal(got1, kt1) {
			t.Fatal("reconciled epoch=1 KeyTable mismatch")
		}

		kt2 := proto.Clone(kt1).(*rcnpb.KeyTable)
		kt2.Epoch = 2
		kt2.ExpiresAtUnix = now.Add(2 * time.Hour).Unix()
		tree2, ihave2 := signKT(t, kt2)
		fetch2, calls2 := remotePeerFetcher(kt2, tree2)
		got2, fetched2, err := merkle.ReconcileAntiEntropy(verifier, got1, ihave2, fetch2, []uint64{1, 2, 3, 4}, now)
		if err != nil {
			t.Fatalf("ReconcileAntiEntropy(epoch 1 -> 2) error: %v", err)
		}
		if fetched2 != 0 || *calls2 != 0 {
			t.Errorf("fetched=%d calls=%d, want 0 for identical peer set at higher epoch", fetched2, *calls2)
		}
		if !proto.Equal(got2, kt2) {
			t.Fatal("reconciled epoch=2 KeyTable mismatch")
		}
	})
}

func TestGenerativeMerkleAntiEntropyConvergence(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x3e4c_1e01))

	signer, verifier := testSignerAndVerifier(t, "coord-gen-merkle-v1")
	now := time.Unix(1_700_000_000, 0).UTC()
	regions := []string{"us-east", "us-west", "eu-central", "ap-northeast"}

	const trials = 100
	for i := range trials {
		// Create a universe of candidate peers with disjoint keys/IPs, then
		// build two diverging KeyTables (localKT and remoteKT) with additions,
		// removals, and modifications.
		universeSize := 1 + rng.IntN(32)
		universe := make([]*rcnpb.PeerRecord, universeSize)
		for idx := range universeSize {
			universe[idx] = makePeer(uint64(idx+1), regions[rng.IntN(len(regions))])
		}

		var localPeers, remotePeers []*rcnpb.PeerRecord
		for _, p := range universe {
			mode := rng.IntN(5)
			switch mode {
			case 0:
				// Present identically in both.
				localPeers = append(localPeers, proto.Clone(p).(*rcnpb.PeerRecord))
				remotePeers = append(remotePeers, proto.Clone(p).(*rcnpb.PeerRecord))
			case 1:
				// Present in both, modified on remote.
				localPeers = append(localPeers, proto.Clone(p).(*rcnpb.PeerRecord))
				mod := proto.Clone(p).(*rcnpb.PeerRecord)
				mod.RelayRegion = regions[(rng.IntN(len(regions)-1)+1)%len(regions)]
				mod.UnderlayEndpoints = []*rcnpb.UnderlayEndpoint{
					{Host: fmt.Sprintf("203.0.113.%d", 1+rng.IntN(250)), Port: uint32(20000 + rng.IntN(30000))},
				}
				remotePeers = append(remotePeers, mod)
			case 2:
				// Removed on remote (local only).
				localPeers = append(localPeers, proto.Clone(p).(*rcnpb.PeerRecord))
			case 3:
				// Added on remote (remote only).
				remotePeers = append(remotePeers, proto.Clone(p).(*rcnpb.PeerRecord))
			default:
				// Absent from both.
			}
		}

		localKT := &rcnpb.KeyTable{
			Epoch:         uint64(2*i + 1),
			IssuedAtUnix:  now.Unix(),
			ExpiresAtUnix: now.Add(time.Hour).Unix(),
			Peers:         localPeers,
			SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		}
		remoteKT := &rcnpb.KeyTable{
			Epoch:         uint64(2*i + 2),
			IssuedAtUnix:  now.Unix(),
			ExpiresAtUnix: now.Add(time.Hour).Unix(),
			Peers:         remotePeers,
			SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		}

		localTree, err := merkle.BuildFromKeyTable(localKT)
		if err != nil {
			t.Fatalf("seed=%d iter=%d BuildFromKeyTable(local) error: %v", seed, i, err)
		}
		remoteTree, err := merkle.BuildFromKeyTable(remoteKT)
		if err != nil {
			t.Fatalf("seed=%d iter=%d BuildFromKeyTable(remote) error: %v", seed, i, err)
		}
		smr, err := merkle.SignMerkleRoot(signer, remoteTree, remoteKT.IssuedAtUnix, remoteKT.ExpiresAtUnix)
		if err != nil {
			t.Fatalf("seed=%d iter=%d SignMerkleRoot() error: %v", seed, i, err)
		}
		ihave := &merkle.IHaveMsg{Root: *smr}

		// Mode A: Reconcile with precomputed DiffNodeIDs.
		diffIDs := localTree.DiffNodeIDs(remoteTree)
		fetchA, _ := remotePeerFetcher(remoteKT, remoteTree)
		convA, _, err := merkle.ReconcileAntiEntropy(verifier, localKT, ihave, fetchA, diffIDs, now)
		if err != nil {
			t.Fatalf("seed=%d iter=%d ReconcileAntiEntropy(diff) error: %v", seed, i, err)
		}
		convTreeA, err := merkle.BuildFromKeyTable(convA)
		if err != nil {
			t.Fatalf("seed=%d iter=%d BuildFromKeyTable(convA) error: %v", seed, i, err)
		}
		if convTreeA.Root() != remoteTree.Root() || !proto.Equal(convA, remoteKT) {
			t.Fatalf("seed=%d iter=%d diff reconciliation failed to converge", seed, i)
		}

		// Mode B: Reconcile with full remotePeerIDs.
		allRemoteIDs := make([]uint64, len(remoteKT.Peers))
		for j, p := range remoteKT.Peers {
			allRemoteIDs[j] = p.NodeId
		}
		fetchB, _ := remotePeerFetcher(remoteKT, remoteTree)
		convB, _, err := merkle.ReconcileAntiEntropy(verifier, localKT, ihave, fetchB, allRemoteIDs, now)
		if err != nil {
			t.Fatalf("seed=%d iter=%d ReconcileAntiEntropy(full) error: %v", seed, i, err)
		}
		convTreeB, err := merkle.BuildFromKeyTable(convB)
		if err != nil {
			t.Fatalf("seed=%d iter=%d BuildFromKeyTable(convB) error: %v", seed, i, err)
		}
		if convTreeB.Root() != remoteTree.Root() || !proto.Equal(convB, remoteKT) {
			t.Fatalf("seed=%d iter=%d full-ID reconciliation failed to converge", seed, i)
		}
	}
}

func FuzzVerifyMerkleProof(f *testing.F) {
	kt := makeKeyTable(1, 100, 200, 5)
	tree, err := merkle.BuildFromKeyTable(kt)
	if err != nil {
		f.Fatalf("BuildFromKeyTable() error: %v", err)
	}
	root := tree.Root()
	peer := kt.Peers[2]
	peerBytes, err := proto.Marshal(peer)
	if err != nil {
		f.Fatalf("proto.Marshal(peer) error: %v", err)
	}
	validProof, err := tree.InclusionProof(peer.NodeId)
	if err != nil {
		f.Fatalf("InclusionProof() error: %v", err)
	}

	encodeSteps := func(steps []merkle.ProofStep) []byte {
		var buf []byte
		for _, s := range steps {
			if s.SiblingIsLeft {
				buf = append(buf, 1)
			} else {
				buf = append(buf, 0)
			}
			buf = append(buf, s.SiblingHash[:]...)
		}
		return buf
	}

	f.Add(root[:], peerBytes, validProof.NodeID, validProof.LeafIndex, validProof.LeafCount, encodeSteps(validProof.Steps))
	f.Add([]byte{}, []byte{}, uint64(0), 0, 0, []byte{})
	f.Add(root[:], peerBytes, validProof.NodeID, -1, 5, encodeSteps(validProof.Steps))
	f.Add(root[:], peerBytes, validProof.NodeID, 0, 1000000, encodeSteps(validProof.Steps))

	f.Fuzz(func(t *testing.T, rootRaw, peerRaw []byte, nodeID uint64, leafIdx, leafCount int, stepsRaw []byte) {
		var r [sha512.Size384]byte
		copy(r[:], rootRaw)

		p := &rcnpb.PeerRecord{}
		if err := proto.Unmarshal(peerRaw, p); err != nil {
			return
		}

		const stepSize = 1 + sha512.Size384
		maxSteps := min(len(stepsRaw)/stepSize, 64)
		steps := make([]merkle.ProofStep, 0, maxSteps)
		for i := range maxSteps {
			off := i * stepSize
			var st merkle.ProofStep
			st.SiblingIsLeft = stepsRaw[off]&1 == 1
			copy(st.SiblingHash[:], stepsRaw[off+1:off+stepSize])
			steps = append(steps, st)
		}

		proof := &merkle.Proof{
			NodeID:    nodeID,
			LeafIndex: leafIdx,
			LeafCount: leafCount,
			Steps:     steps,
		}
		err := merkle.VerifyInclusionProof(r, p, proof)
		if err != nil {
			return
		}
		// Any accepted proof MUST correspond to a valid PeerRecord with valid bounds.
		if err := keytable.ValidatePeerRecord(p); err != nil {
			t.Fatalf("VerifyInclusionProof accepted invalid PeerRecord: %v", err)
		}
		if p.NodeId != nodeID || leafCount <= 0 || leafIdx < 0 || leafIdx >= leafCount {
			t.Fatalf("VerifyInclusionProof accepted invalid proof metadata: nodeID=%d leafIdx=%d leafCount=%d",
				nodeID, leafIdx, leafCount)
		}
	})
}

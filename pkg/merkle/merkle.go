// Package merkle implements a canonical domain-separated SHA-384 Merkle tree
// over KeyTable PeerRecords, hybrid-signed Merkle roots, and an IHAVE/IWANT
// anti-entropy reconciliation protocol.
package merkle

import (
	"cmp"
	"crypto/sha512"
	"crypto/subtle"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"slices"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

// MerkleRootDomainContext is the fixed domain-separation context for
// CRYPTO_SUITE_VERSION_V1 signatures over SignedMerkleRoot payloads.
const MerkleRootDomainContext = "rcn-merkle-root-v1"

const (
	leafDomainByte     byte = 0x00
	internalDomainByte byte = 0x01
	rootDomainByte     byte = 0x02

	signedRootPayloadSize = 8 + 8 + 8 + sha512.Size384 + 4
)

// Sentinel errors returned by package merkle.
var (
	ErrNilTree           = errors.New("merkle: tree is nil")
	ErrNilSigner         = errors.New("merkle: signer is required")
	ErrNilVerifier       = errors.New("merkle: verifier is required")
	ErrNilSignedRoot     = errors.New("merkle: signed merkle root is nil")
	ErrNilProof          = errors.New("merkle: inclusion proof is nil")
	ErrNilIHave          = errors.New("merkle: ihave message is nil")
	ErrNilFetchFunc      = errors.New("merkle: fetch peer function is required")
	ErrPeerNotFound      = errors.New("merkle: peer node_id not found in tree")
	ErrInvalidProof      = errors.New("merkle: invalid inclusion proof")
	ErrRootMismatch      = errors.New("merkle: reconciled merkle root does not match signed root")
	ErrLeafCountMismatch = errors.New("merkle: leaf count does not match signed root")
	ErrTooManyLeaves     = errors.New("merkle: tree leaf count exceeds uint32 maximum")
)

type treeNode struct {
	hash   [sha512.Size384]byte
	lo     int
	hi     int
	nodeID uint64 // non-zero only for leaf nodes (hi-lo == 1)
	left   *treeNode
	right  *treeNode
}

// ProofStep is one sibling hash along the path from a leaf to the Merkle root.
type ProofStep struct {
	SiblingHash   [sha512.Size384]byte
	SiblingIsLeft bool
}

// Proof is an inclusion proof binding a PeerRecord at LeafIndex within a
// LeafCount-leaf canonical Merkle tree to the tree's root hash.
type Proof struct {
	NodeID    uint64
	LeafIndex int
	LeafCount int
	Steps     []ProofStep
}

// Tree is an immutable canonical balanced binary SHA-384 Merkle tree built
// over KeyTable.Peers sorted ascending by NodeId.
type Tree struct {
	epoch       uint64
	rootHash    [sha512.Size384]byte
	root        *treeNode
	leafNodeIDs []uint64
	leafHashes  [][sha512.Size384]byte
	indexByID   map[uint64]int
}

func finalizeRoot(treeHash [sha512.Size384]byte, leafCount uint32) [sha512.Size384]byte {
	h := sha512.New384()
	var countBuf [4]byte
	binary.BigEndian.PutUint32(countBuf[:], leafCount)
	// hash.Hash.Write never returns an error.
	_, _ = h.Write([]byte{rootDomainByte})
	_, _ = h.Write(countBuf[:])
	_, _ = h.Write(treeHash[:])
	var out [sha512.Size384]byte
	h.Sum(out[:0])
	return out
}

func emptyTreeHash() [sha512.Size384]byte {
	return finalizeRoot([sha512.Size384]byte{}, 0)
}

func hashLeafBytes(canonicalPeerBytes []byte) [sha512.Size384]byte {
	h := sha512.New384()
	// hash.Hash.Write never returns an error.
	_, _ = h.Write([]byte{leafDomainByte})
	_, _ = h.Write(canonicalPeerBytes)
	var out [sha512.Size384]byte
	h.Sum(out[:0])
	return out
}

func hashPeer(peer *rcnpb.PeerRecord) ([sha512.Size384]byte, error) {
	raw, err := proto.MarshalOptions{Deterministic: true}.Marshal(peer)
	if err != nil {
		return [sha512.Size384]byte{}, fmt.Errorf("marshal peer %d: %w", peer.GetNodeId(), err)
	}
	return hashLeafBytes(raw), nil
}

func hashInternal(left, right [sha512.Size384]byte) [sha512.Size384]byte {
	h := sha512.New384()
	// hash.Hash.Write never returns an error.
	_, _ = h.Write([]byte{internalDomainByte})
	_, _ = h.Write(left[:])
	_, _ = h.Write(right[:])
	var out [sha512.Size384]byte
	h.Sum(out[:0])
	return out
}

func buildNode(nodeIDs []uint64, leafHashes [][sha512.Size384]byte, lo, hi int) *treeNode {
	if hi-lo == 1 {
		return &treeNode{
			hash:   leafHashes[lo],
			lo:     lo,
			hi:     hi,
			nodeID: nodeIDs[lo],
		}
	}
	mid := lo + (hi-lo)/2
	left := buildNode(nodeIDs, leafHashes, lo, mid)
	right := buildNode(nodeIDs, leafHashes, mid, hi)
	return &treeNode{
		hash:  hashInternal(left.hash, right.hash),
		lo:    lo,
		hi:    hi,
		left:  left,
		right: right,
	}
}

func buildTreeFromSortedPeers(epoch uint64, peers []*rcnpb.PeerRecord) (*Tree, error) {
	if len(peers) > math.MaxUint32 {
		return nil, ErrTooManyLeaves
	}
	t := &Tree{
		epoch:     epoch,
		indexByID: make(map[uint64]int, len(peers)),
	}
	if len(peers) == 0 {
		t.rootHash = emptyTreeHash()
		return t, nil
	}

	t.leafNodeIDs = make([]uint64, len(peers))
	t.leafHashes = make([][sha512.Size384]byte, len(peers))
	for i, p := range peers {
		lh, err := hashPeer(p)
		if err != nil {
			return nil, err
		}
		t.leafNodeIDs[i] = p.NodeId
		t.leafHashes[i] = lh
		t.indexByID[p.NodeId] = i
	}
	t.root = buildNode(t.leafNodeIDs, t.leafHashes, 0, len(peers))
	t.rootHash = finalizeRoot(t.root.hash, uint32(len(peers)))
	return t, nil
}

// BuildFromKeyTable validates kt via keytable.ValidateKeyTable and builds the
// canonical balanced binary SHA-384 Merkle tree over kt.Peers sorted by NodeId.
func BuildFromKeyTable(kt *rcnpb.KeyTable) (*Tree, error) {
	if err := keytable.ValidateKeyTable(kt); err != nil {
		return nil, fmt.Errorf("validate key table: %w", err)
	}
	peers := make([]*rcnpb.PeerRecord, len(kt.Peers))
	copy(peers, kt.Peers)
	slices.SortFunc(peers, func(a, b *rcnpb.PeerRecord) int {
		return cmp.Compare(a.NodeId, b.NodeId)
	})
	return buildTreeFromSortedPeers(kt.Epoch, peers)
}

// Root returns the tree's 48-byte SHA-384 Merkle root digest.
func (t *Tree) Root() [sha512.Size384]byte {
	if t == nil {
		return emptyTreeHash()
	}
	return t.rootHash
}

// Epoch returns the KeyTable epoch from which t was constructed.
func (t *Tree) Epoch() uint64 {
	if t == nil {
		return 0
	}
	return t.epoch
}

// LeafCount returns the number of peer leaves in t.
func (t *Tree) LeafCount() int {
	if t == nil {
		return 0
	}
	return len(t.leafNodeIDs)
}

// InclusionProof constructs a Merkle inclusion proof for nodeID in t.
func (t *Tree) InclusionProof(nodeID uint64) (*Proof, error) {
	if t == nil {
		return nil, ErrNilTree
	}
	idx, ok := t.indexByID[nodeID]
	if !ok {
		return nil, fmt.Errorf("%w: %d", ErrPeerNotFound, nodeID)
	}

	var topDown []ProofStep
	cur := t.root
	for cur.hi-cur.lo > 1 {
		mid := cur.lo + (cur.hi-cur.lo)/2
		if idx < mid {
			topDown = append(topDown, ProofStep{
				SiblingHash:   cur.right.hash,
				SiblingIsLeft: false,
			})
			cur = cur.left
		} else {
			topDown = append(topDown, ProofStep{
				SiblingHash:   cur.left.hash,
				SiblingIsLeft: true,
			})
			cur = cur.right
		}
	}

	// Reverse steps so Steps[0] is the leaf-level sibling and Steps[len-1] is
	// the root-level sibling.
	slices.Reverse(topDown)
	return &Proof{
		NodeID:    nodeID,
		LeafIndex: idx,
		LeafCount: len(t.leafNodeIDs),
		Steps:     topDown,
	}, nil
}

type pathFrame struct {
	lo     int
	mid    int
	hi     int
	goLeft bool
}

func canonicalPathFrames(leafIndex, leafCount int) []pathFrame {
	var frames []pathFrame
	lo, hi := 0, leafCount
	for hi-lo > 1 {
		mid := lo + (hi-lo)/2
		if leafIndex < mid {
			frames = append(frames, pathFrame{lo: lo, mid: mid, hi: hi, goLeft: true})
			hi = mid
		} else {
			frames = append(frames, pathFrame{lo: lo, mid: mid, hi: hi, goLeft: false})
			lo = mid
		}
	}
	return frames
}

// VerifyInclusionProofWithLeafCount verifies that peer is committed at
// proof.LeafIndex in the canonical Merkle tree with root hash root and exact
// leaf count expectedLeafCount.
func VerifyInclusionProofWithLeafCount(root [sha512.Size384]byte, expectedLeafCount uint32, peer *rcnpb.PeerRecord, proof *Proof) error {
	if proof == nil {
		return ErrNilProof
	}
	if proof.LeafCount <= 0 || uint64(proof.LeafCount) != uint64(expectedLeafCount) {
		return fmt.Errorf("%w: %w (proof=%d, expected=%d)", ErrInvalidProof, ErrLeafCountMismatch, proof.LeafCount, expectedLeafCount)
	}
	return VerifyInclusionProof(root, peer, proof)
}

// VerifyInclusionProof verifies that peer is committed at proof.LeafIndex in
// the canonical Merkle tree with root hash root.
func VerifyInclusionProof(root [sha512.Size384]byte, peer *rcnpb.PeerRecord, proof *Proof) error {
	if proof == nil {
		return ErrNilProof
	}
	if err := keytable.ValidatePeerRecord(peer); err != nil {
		return fmt.Errorf("%w: %w", ErrInvalidProof, err)
	}
	if peer.NodeId != proof.NodeID {
		return fmt.Errorf("%w: peer node_id %d != proof node_id %d", ErrInvalidProof, peer.NodeId, proof.NodeID)
	}
	if proof.LeafCount <= 0 || proof.LeafCount > math.MaxUint32 || proof.LeafIndex < 0 || proof.LeafIndex >= proof.LeafCount {
		return fmt.Errorf("%w: invalid leaf index %d for leaf count %d", ErrInvalidProof, proof.LeafIndex, proof.LeafCount)
	}

	frames := canonicalPathFrames(proof.LeafIndex, proof.LeafCount)
	if len(proof.Steps) != len(frames) {
		return fmt.Errorf("%w: expected %d proof steps, got %d", ErrInvalidProof, len(frames), len(proof.Steps))
	}

	cur, err := hashPeer(peer)
	if err != nil {
		return fmt.Errorf("%w: %w", ErrInvalidProof, err)
	}

	for i, step := range proof.Steps {
		frame := frames[len(frames)-1-i]
		wantSiblingIsLeft := !frame.goLeft
		if step.SiblingIsLeft != wantSiblingIsLeft {
			return fmt.Errorf("%w: step %d direction mismatch", ErrInvalidProof, i)
		}
		if step.SiblingIsLeft {
			cur = hashInternal(step.SiblingHash, cur)
		} else {
			cur = hashInternal(cur, step.SiblingHash)
		}
	}

	gotRoot := finalizeRoot(cur, uint32(proof.LeafCount))
	if subtle.ConstantTimeCompare(gotRoot[:], root[:]) != 1 {
		return ErrInvalidProof
	}
	return nil
}

// SubtreeHashes returns a map of binary path strings ("" for root, "0" left,
// "1" right) to 48-byte SHA-384 hashes for every node at depth <= depth.
func (t *Tree) SubtreeHashes(depth int) map[string][sha512.Size384]byte {
	if t == nil || depth < 0 {
		return nil
	}
	out := make(map[string][sha512.Size384]byte)
	if t.root == nil {
		out[""] = t.rootHash
		return out
	}

	var walk func(n *treeNode, path string, d int)
	walk = func(n *treeNode, path string, d int) {
		if n == nil || d > depth {
			return
		}
		if path == "" {
			out[path] = t.rootHash
		} else {
			out[path] = n.hash
		}
		if d == depth || n.left == nil {
			return
		}
		walk(n.left, path+"0", d+1)
		walk(n.right, path+"1", d+1)
	}
	walk(t.root, "", 0)
	return out
}

// DiffNodeIDs computes the exact sorted slice of added, removed, or modified
// peer NodeIDs between t and remote using top-down subtree hash pruning so
// identical subtrees are skipped without descending into their leaves.
func (t *Tree) DiffNodeIDs(remote *Tree) []uint64 {
	if t == nil && remote == nil {
		return nil
	}
	if t == nil {
		out := append([]uint64(nil), remote.leafNodeIDs...)
		return out
	}
	if remote == nil {
		out := append([]uint64(nil), t.leafNodeIDs...)
		return out
	}
	if t.rootHash == remote.rootHash {
		return nil
	}

	candidates := make(map[uint64]struct{})
	var collectLeaves func(n *treeNode)
	collectLeaves = func(n *treeNode) {
		if n == nil {
			return
		}
		if n.hi-n.lo == 1 {
			candidates[n.nodeID] = struct{}{}
			return
		}
		collectLeaves(n.left)
		collectLeaves(n.right)
	}

	var diffNodes func(a, b *treeNode)
	diffNodes = func(a, b *treeNode) {
		switch {
		case a == nil && b == nil:
			return
		case a == nil:
			collectLeaves(b)
			return
		case b == nil:
			collectLeaves(a)
			return
		case a.hash == b.hash:
			// Subtrees are cryptographically identical; prune entire branch.
			return
		case a.left == nil && b.left == nil:
			candidates[a.nodeID] = struct{}{}
			candidates[b.nodeID] = struct{}{}
			return
		case a.left == nil:
			candidates[a.nodeID] = struct{}{}
			collectLeaves(b)
			return
		case b.left == nil:
			collectLeaves(a)
			candidates[b.nodeID] = struct{}{}
			return
		default:
			diffNodes(a.left, b.left)
			diffNodes(a.right, b.right)
		}
	}

	diffNodes(t.root, remote.root)

	diff := make([]uint64, 0, len(candidates))
	for id := range candidates {
		lIdx, lOK := t.indexByID[id]
		rIdx, rOK := remote.indexByID[id]
		if lOK != rOK || t.leafHashes[lIdx] != remote.leafHashes[rIdx] {
			diff = append(diff, id)
		}
	}
	slices.Sort(diff)
	return diff
}

// SignedMerkleRoot is a hybrid-signed (ECDSA-P384 + ML-DSA-65) commitment to a
// KeyTable Merkle tree root, epoch, leaf count, and lease validity window.
type SignedMerkleRoot struct {
	Epoch         uint64
	IssuedAtUnix  int64
	ExpiresAtUnix int64
	Root          [sha512.Size384]byte
	LeafCount     uint32
	KeyID         string
	ECDSASig      []byte
	MLDSASig      []byte
}

func encodeSignedRootPayload(epoch uint64, issuedAt, expiresAt int64, root [sha512.Size384]byte, leafCount uint32) []byte {
	buf := make([]byte, signedRootPayloadSize)
	binary.BigEndian.PutUint64(buf[0:8], epoch)
	binary.BigEndian.PutUint64(buf[8:16], uint64(issuedAt))
	binary.BigEndian.PutUint64(buf[16:24], uint64(expiresAt))
	copy(buf[24:72], root[:])
	binary.BigEndian.PutUint32(buf[72:76], leafCount)
	return buf
}

// SignMerkleRoot produces a CRYPTO_SUITE_VERSION_V1 SignedMerkleRoot over
// tree's root hash, epoch, leaf count, and lease window under
// MerkleRootDomainContext ("rcn-merkle-root-v1").
func SignMerkleRoot(signer *keytable.SignerV1, tree *Tree, issuedAt, expiresAt int64) (*SignedMerkleRoot, error) {
	if signer == nil {
		return nil, ErrNilSigner
	}
	if tree == nil {
		return nil, ErrNilTree
	}
	if expiresAt <= issuedAt {
		return nil, fmt.Errorf("%w: issued=%d expires=%d", keytable.ErrInvalidLease, issuedAt, expiresAt)
	}
	if tree.LeafCount() > math.MaxUint32 {
		return nil, ErrTooManyLeaves
	}

	leafCount := uint32(tree.LeafCount())
	root := tree.Root()
	payload := encodeSignedRootPayload(tree.Epoch(), issuedAt, expiresAt, root, leafCount)
	ecdsaSig, mldsaSig, err := signer.SignPayloadV1(MerkleRootDomainContext, payload)
	if err != nil {
		return nil, fmt.Errorf("sign merkle root: %w", err)
	}

	return &SignedMerkleRoot{
		Epoch:         tree.Epoch(),
		IssuedAtUnix:  issuedAt,
		ExpiresAtUnix: expiresAt,
		Root:          root,
		LeafCount:     leafCount,
		KeyID:         signer.KeyID(),
		ECDSASig:      ecdsaSig,
		MLDSASig:      mldsaSig,
	}, nil
}

// VerifyMerkleRoot verifies both signatures on smr under
// MerkleRootDomainContext ("rcn-merkle-root-v1") and enforces lease ordering
// and expiration against now.
func VerifyMerkleRoot(verifier *keytable.Verifier, smr *SignedMerkleRoot, now time.Time) error {
	if verifier == nil {
		return ErrNilVerifier
	}
	if smr == nil {
		return ErrNilSignedRoot
	}
	if smr.ExpiresAtUnix <= smr.IssuedAtUnix {
		return fmt.Errorf("%w: issued=%d expires=%d", keytable.ErrInvalidLease, smr.IssuedAtUnix, smr.ExpiresAtUnix)
	}
	if now.Unix() > smr.ExpiresAtUnix {
		return fmt.Errorf("%w: now=%d expires=%d", keytable.ErrLeaseExpired, now.Unix(), smr.ExpiresAtUnix)
	}

	payload := encodeSignedRootPayload(smr.Epoch, smr.IssuedAtUnix, smr.ExpiresAtUnix, smr.Root, smr.LeafCount)
	return verifier.VerifyPayloadV1(MerkleRootDomainContext, smr.KeyID, payload, smr.ECDSASig, smr.MLDSASig)
}

// IHaveMsg advertises a peer's signed Merkle root and CRDT summary during
// anti-entropy gossip.
type IHaveMsg struct {
	Root            SignedMerkleRoot
	RevocationCount int
	LocatorDigest   [32]byte
}

// IWantMsg requests missing peer records or subtree hashes identified during
// anti-entropy reconciliation.
type IWantMsg struct {
	MissingNodeIDs   []uint64
	WantSubtreePaths []string
}

type subtreeRange struct {
	lo int
	hi int
}

func recordProofSubtrees(leafIdx, leafCount int, leafHash [sha512.Size384]byte, proof *Proof, known map[subtreeRange][sha512.Size384]byte) {
	known[subtreeRange{lo: leafIdx, hi: leafIdx + 1}] = leafHash
	frames := canonicalPathFrames(leafIdx, leafCount)
	cur := leafHash
	for i, step := range proof.Steps {
		f := frames[len(frames)-1-i]
		if f.goLeft {
			known[subtreeRange{lo: f.mid, hi: f.hi}] = step.SiblingHash
			cur = hashInternal(cur, step.SiblingHash)
		} else {
			known[subtreeRange{lo: f.lo, hi: f.mid}] = step.SiblingHash
			cur = hashInternal(step.SiblingHash, cur)
		}
		known[subtreeRange{lo: f.lo, hi: f.hi}] = cur
	}
}

func computeRangeHash(leafHashes [][sha512.Size384]byte, lo, hi int) [sha512.Size384]byte {
	if hi-lo == 1 {
		return leafHashes[lo]
	}
	mid := lo + (hi-lo)/2
	return hashInternal(computeRangeHash(leafHashes, lo, mid), computeRangeHash(leafHashes, mid, hi))
}

func dedupeSortedUint64(in []uint64) []uint64 {
	if len(in) == 0 {
		return nil
	}
	out := append([]uint64(nil), in...)
	slices.Sort(out)
	return slices.Compact(out)
}

func buildKeyTableFromMap(smr *SignedMerkleRoot, peersByID map[uint64]*rcnpb.PeerRecord) (*rcnpb.KeyTable, *Tree, error) {
	peers := make([]*rcnpb.PeerRecord, 0, len(peersByID))
	for _, p := range peersByID {
		peers = append(peers, proto.Clone(p).(*rcnpb.PeerRecord))
	}
	slices.SortFunc(peers, func(a, b *rcnpb.PeerRecord) int {
		return cmp.Compare(a.NodeId, b.NodeId)
	})

	kt := &rcnpb.KeyTable{
		Epoch:         smr.Epoch,
		IssuedAtUnix:  smr.IssuedAtUnix,
		ExpiresAtUnix: smr.ExpiresAtUnix,
		Peers:         peers,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}
	tree, err := BuildFromKeyTable(kt)
	if err != nil {
		return nil, nil, err
	}
	if uint32(tree.LeafCount()) != smr.LeafCount {
		return nil, nil, fmt.Errorf("%w: got %d, want %d", ErrLeafCountMismatch, tree.LeafCount(), smr.LeafCount)
	}
	gotRoot := tree.Root()
	if subtle.ConstantTimeCompare(gotRoot[:], smr.Root[:]) != 1 {
		return nil, nil, ErrRootMismatch
	}
	return kt, tree, nil
}

// ReconcileAntiEntropy verifies ihave.Root against verifier and now, compares
// localKT against the remote state, fetches only changed or missing peers via
// fetchPeer with every peer's Merkle inclusion proof verified against
// ihave.Root.Root, and verifies that the rebuilt KeyTable both matches
// ihave.Root.Root and satisfies keytable.ValidateKeyTable.
//
// remotePeerIDs may be either the complete set of peer NodeIDs present on the
// remote node or a precomputed DiffNodeIDs slice of differing NodeIDs.
// It returns the converged KeyTable and the number of peers fetched via
// fetchPeer.
func ReconcileAntiEntropy(
	verifier *keytable.Verifier,
	localKT *rcnpb.KeyTable,
	ihave *IHaveMsg,
	fetchPeer func(nodeID uint64) (*rcnpb.PeerRecord, *Proof, error),
	remotePeerIDs []uint64,
	now time.Time,
) (*rcnpb.KeyTable, int, error) {
	if ihave == nil {
		return nil, 0, ErrNilIHave
	}
	if err := VerifyMerkleRoot(verifier, &ihave.Root, now); err != nil {
		return nil, 0, err
	}

	var lastSeenEpoch uint64
	if localKT != nil {
		lastSeenEpoch = localKT.Epoch
	}
	if ihave.Root.Epoch <= lastSeenEpoch {
		return nil, 0, fmt.Errorf("%w: remote=%d local=%d", keytable.ErrEpochRollback, ihave.Root.Epoch, lastSeenEpoch)
	}

	var localTree *Tree
	if localKT != nil {
		var err error
		localTree, err = BuildFromKeyTable(localKT)
		if err != nil {
			return nil, 0, fmt.Errorf("build local merkle tree: %w", err)
		}
		if localTree.Root() == ihave.Root.Root && uint32(localTree.LeafCount()) == ihave.Root.LeafCount {
			peersByID := make(map[uint64]*rcnpb.PeerRecord, len(localKT.Peers))
			for _, p := range localKT.Peers {
				peersByID[p.NodeId] = p
			}
			kt, _, err := buildKeyTableFromMap(&ihave.Root, peersByID)
			if err != nil {
				return nil, 0, err
			}
			return kt, 0, nil
		}
	}

	if ihave.Root.LeafCount == 0 {
		emptyHash := emptyTreeHash()
		if subtle.ConstantTimeCompare(emptyHash[:], ihave.Root.Root[:]) != 1 {
			return nil, 0, ErrRootMismatch
		}
		kt, _, err := buildKeyTableFromMap(&ihave.Root, nil)
		if err != nil {
			return nil, 0, err
		}
		return kt, 0, nil
	}

	if fetchPeer == nil {
		return nil, 0, ErrNilFetchFunc
	}

	sortedRemoteIDs := dedupeSortedUint64(remotePeerIDs)
	initialPeers := make(map[uint64]*rcnpb.PeerRecord)
	if localKT != nil {
		for _, p := range localKT.Peers {
			initialPeers[p.NodeId] = proto.Clone(p).(*rcnpb.PeerRecord)
		}
	}

	// When sortedRemoteIDs has exact full remote membership (count == LeafCount),
	// attempt full-set reconciliation with proof-guided subtree pruning first.
	// Memoize fetchPeer results so falling back to diff-mode on a coincidental
	// length match never issues duplicate fetches.
	type cachedFetchResult struct {
		peer  *rcnpb.PeerRecord
		proof *Proof
		err   error
	}
	fetchCache := make(map[uint64]cachedFetchResult)
	totalCalls := 0
	memoFetch := func(id uint64) (*rcnpb.PeerRecord, *Proof, error) {
		if res, ok := fetchCache[id]; ok {
			return res.peer, res.proof, res.err
		}
		p, pr, err := fetchPeer(id)
		totalCalls++
		fetchCache[id] = cachedFetchResult{peer: p, proof: pr, err: err}
		return p, pr, err
	}

	if len(sortedRemoteIDs) == int(ihave.Root.LeafCount) {
		kt, fallbackToDiff, err := reconcileFullPeerIDs(initialPeers, &ihave.Root, memoFetch, sortedRemoteIDs)
		if !fallbackToDiff {
			return kt, totalCalls, err
		}
	}

	// Targeted diff reconciliation (e.g. caller passed DiffNodeIDs).
	kt, err := reconcileDiffPeerIDs(initialPeers, &ihave.Root, memoFetch, sortedRemoteIDs)
	return kt, totalCalls, err
}

var errFallbackToDiff = errors.New("merkle: remote peer ID list is a diff subset")

func reconcileFullPeerIDs(
	initialPeers map[uint64]*rcnpb.PeerRecord,
	smr *SignedMerkleRoot,
	fetchPeer func(nodeID uint64) (*rcnpb.PeerRecord, *Proof, error),
	sortedRemoteIDs []uint64,
) (*rcnpb.KeyTable, bool, error) {
	n := len(sortedRemoteIDs)
	remoteSet := make(map[uint64]struct{}, n)
	for _, id := range sortedRemoteIDs {
		remoteSet[id] = struct{}{}
	}

	peersByID := make(map[uint64]*rcnpb.PeerRecord, n)
	for id, p := range initialPeers {
		if _, keep := remoteSet[id]; keep {
			peersByID[id] = proto.Clone(p).(*rcnpb.PeerRecord)
		}
	}

	fetched := make(map[uint64]bool, n)
	knownSubtrees := make(map[subtreeRange][sha512.Size384]byte)
	leafHashes := make([][sha512.Size384]byte, n)

	fetchAndVerifyAt := func(idx int) error {
		id := sortedRemoteIDs[idx]
		peer, proof, err := fetchPeer(id)
		if errors.Is(err, ErrPeerNotFound) || (peer == nil && err == nil) {
			return errFallbackToDiff
		}
		if err != nil {
			return err
		}
		if peer.NodeId != id {
			return fmt.Errorf("%w: fetched peer node_id %d != requested %d", ErrInvalidProof, peer.NodeId, id)
		}
		if err := VerifyInclusionProofWithLeafCount(smr.Root, smr.LeafCount, peer, proof); err != nil {
			return err
		}
		if proof.LeafIndex != idx {
			// A cryptographically valid inclusion proof for smr.Root at a
			// different index proves sortedRemoteIDs is a diff subset whose
			// length coincidentally matched smr.LeafCount.
			return errFallbackToDiff
		}
		lh, err := hashPeer(peer)
		if err != nil {
			return err
		}
		peersByID[id] = proto.Clone(peer).(*rcnpb.PeerRecord)
		leafHashes[idx] = lh
		fetched[id] = true
		recordProofSubtrees(idx, n, lh, proof, knownSubtrees)
		return nil
	}

	// Step 1: Populate existing leaf hashes and fetch any newly added peers.
	for i, id := range sortedRemoteIDs {
		if existing, ok := peersByID[id]; ok {
			lh, err := hashPeer(existing)
			if err != nil {
				return nil, false, err
			}
			leafHashes[i] = lh
			continue
		}
		if err := fetchAndVerifyAt(i); err != nil {
			if errors.Is(err, errFallbackToDiff) {
				return nil, true, nil
			}
			return nil, false, err
		}
	}

	// Step 2: If root already matches, we fetched only the newly added peers.
	if finalizeRoot(computeRangeHash(leafHashes, 0, n), uint32(n)) == smr.Root {
		kt, _, err := buildKeyTableFromMap(smr, peersByID)
		return kt, false, err
	}

	// Step 3: Top-down subtree reconciliation using verified Merkle proof
	// sibling hashes to prune unchanged subtrees.
	var reconcileRange func(lo, hi int, wantHash [sha512.Size384]byte, finalized bool) error
	reconcileRange = func(lo, hi int, wantHash [sha512.Size384]byte, finalized bool) error {
		got := computeRangeHash(leafHashes, lo, hi)
		if finalized {
			got = finalizeRoot(got, uint32(n))
		}
		if got == wantHash {
			return nil
		}
		if hi-lo == 1 {
			id := sortedRemoteIDs[lo]
			if fetched[id] {
				return ErrRootMismatch
			}
			return fetchAndVerifyAt(lo)
		}
		mid := lo + (hi-lo)/2
		leftKey := subtreeRange{lo: lo, hi: mid}
		rightKey := subtreeRange{lo: mid, hi: hi}

		leftWant, hasLeft := knownSubtrees[leftKey]
		rightWant, hasRight := knownSubtrees[rightKey]
		if !hasLeft || !hasRight {
			// Fetching any single leaf in [lo, mid) reveals both [lo, mid) and
			// its sibling [mid, hi) from the verified inclusion proof.
			if err := fetchAndVerifyAt(lo); err != nil {
				return err
			}
			leftWant, hasLeft = knownSubtrees[leftKey]
			rightWant, hasRight = knownSubtrees[rightKey]
			if !hasLeft || !hasRight {
				return ErrRootMismatch
			}
		}

		if err := reconcileRange(lo, mid, leftWant, false); err != nil {
			return err
		}
		return reconcileRange(mid, hi, rightWant, false)
	}

	if err := reconcileRange(0, n, smr.Root, true); err != nil {
		if errors.Is(err, errFallbackToDiff) {
			return nil, true, nil
		}
		return nil, false, err
	}

	kt, _, err := buildKeyTableFromMap(smr, peersByID)
	return kt, false, err
}

func reconcileDiffPeerIDs(
	initialPeers map[uint64]*rcnpb.PeerRecord,
	smr *SignedMerkleRoot,
	fetchPeer func(nodeID uint64) (*rcnpb.PeerRecord, *Proof, error),
	diffIDs []uint64,
) (*rcnpb.KeyTable, error) {
	peersByID := make(map[uint64]*rcnpb.PeerRecord, len(initialPeers))
	for id, p := range initialPeers {
		peersByID[id] = proto.Clone(p).(*rcnpb.PeerRecord)
	}

	for _, id := range diffIDs {
		peer, proof, err := fetchPeer(id)
		if errors.Is(err, ErrPeerNotFound) || (peer == nil && err == nil) {
			delete(peersByID, id)
			continue
		}
		if err != nil {
			return nil, err
		}
		if peer.NodeId != id {
			return nil, fmt.Errorf("%w: fetched peer node_id %d != requested %d", ErrInvalidProof, peer.NodeId, id)
		}
		if err := VerifyInclusionProofWithLeafCount(smr.Root, smr.LeafCount, peer, proof); err != nil {
			return nil, err
		}
		peersByID[id] = proto.Clone(peer).(*rcnpb.PeerRecord)
	}

	kt, _, err := buildKeyTableFromMap(smr, peersByID)
	if err != nil {
		return nil, err
	}
	return kt, nil
}

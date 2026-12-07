package keytable_test

import (
	"cmp"
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/rand/v2"
	"net/netip"
	"os"
	"slices"
	"strconv"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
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

func randomMgmtIP(rng *rand.Rand) uint32 {
	return keytable.IPv4(10, 253, byte(rng.IntN(256)), byte(rng.IntN(256)))
}

func randomClientIP(rng *rand.Rand) uint32 {
	return keytable.IPv4(10, byte(128+rng.IntN(64)), byte(rng.IntN(256)), byte(rng.IntN(256)))
}

func randomNonMgmtIP(rng *rand.Rand) uint32 {
	for {
		var ip uint32
		switch rng.IntN(3) {
		case 0:
			ip = randomClientIP(rng)
		case 1:
			ip = keytable.IPv4(10, 254, byte(rng.IntN(256)), byte(rng.IntN(256)))
		default:
			ip = rng.Uint32()
		}
		if !keytable.IsMgmtIP(ip) {
			return ip
		}
	}
}

func randomNonClientIP(rng *rand.Rand) uint32 {
	for {
		var ip uint32
		switch rng.IntN(3) {
		case 0:
			ip = randomMgmtIP(rng)
		case 1:
			ip = keytable.IPv4(10, 254, byte(rng.IntN(256)), byte(rng.IntN(256)))
		default:
			ip = rng.Uint32()
		}
		if !keytable.IsClientIP(ip) {
			return ip
		}
	}
}

func randomWGKey(rng *rand.Rand) []byte {
	for {
		k := make([]byte, keytable.WGKeySize)
		for i := 0; i < keytable.WGKeySize; i += 8 {
			v := rng.Uint64()
			for j := range 8 {
				k[i+j] = byte(v >> (8 * j))
			}
		}
		k[keytable.WGKeySize-1] &= 0x7f
		if keytable.ValidateWGPublicKey(k) == nil {
			return k
		}
	}
}

func generateValidKeyTable(rng *rand.Rand, minPeers, maxPeers int, epoch uint64, issued, expires int64) *rcnpb.KeyTable {
	peerCount := minPeers
	if maxPeers > minPeers {
		peerCount += rng.IntN(maxPeers - minPeers + 1)
	}

	usedNodes := make(map[uint64]struct{}, peerCount)
	usedKeys := make(map[[keytable.WGKeySize]byte]struct{}, peerCount)
	usedIPs := make(map[uint32]struct{}, peerCount*4)

	peers := make([]*rcnpb.PeerRecord, 0, peerCount)
	for range peerCount {
		var nodeID uint64
		for {
			nodeID = 1 + rng.Uint64N(1_000_000)
			if _, dup := usedNodes[nodeID]; !dup {
				usedNodes[nodeID] = struct{}{}
				break
			}
		}

		var keyBytes []byte
		var keyArr [keytable.WGKeySize]byte
		for {
			keyBytes = randomWGKey(rng)
			copy(keyArr[:], keyBytes)
			if _, dup := usedKeys[keyArr]; !dup {
				usedKeys[keyArr] = struct{}{}
				break
			}
		}

		var mgmtIP uint32
		for {
			mgmtIP = randomMgmtIP(rng)
			if _, dup := usedIPs[mgmtIP]; !dup {
				usedIPs[mgmtIP] = struct{}{}
				break
			}
		}

		clientCount := rng.IntN(5)
		clientIPs := make([]*rcnpb.Ipv4Address, 0, clientCount)
		for range clientCount {
			for {
				cip := randomClientIP(rng)
				if _, dup := usedIPs[cip]; !dup {
					usedIPs[cip] = struct{}{}
					clientIPs = append(clientIPs, &rcnpb.Ipv4Address{Address: cip})
					break
				}
			}
		}

		peers = append(peers, &rcnpb.PeerRecord{
			NodeId:      nodeID,
			WgPublicKey: keyBytes,
			MgmtIp:      &rcnpb.Ipv4Address{Address: mgmtIP},
			ClientIps:   clientIPs,
			UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{
				{
					Host: fmt.Sprintf("198.51.100.%d", 1+rng.IntN(254)),
					Port: uint32(1024 + rng.IntN(60000)),
				},
			},
			RelayRegion: fmt.Sprintf("region-%d", rng.IntN(4)),
		})
	}

	slices.SortFunc(peers, func(a, b *rcnpb.PeerRecord) int {
		return cmp.Compare(a.NodeId, b.NodeId)
	})

	return &rcnpb.KeyTable{
		Epoch:         epoch,
		IssuedAtUnix:  issued,
		ExpiresAtUnix: expires,
		Peers:         peers,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}
}

func TestPropSubnetPartitionDisjoint(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x51a7_0002))

	checkIP := func(i int, ip uint32) {
		svc := keytable.IsServiceIP(ip)
		mgmt := keytable.IsMgmtIP(ip)
		client := keytable.IsClientIP(ip)

		matches := 0
		if svc {
			matches++
		}
		if mgmt {
			matches++
		}
		if client {
			matches++
		}
		if matches > 1 {
			t.Fatalf("seed=%d iter=%d ip=%s matched %d subnets (service=%v mgmt=%v client=%v), want <= 1",
				seed, i, keytable.FormatIPv4(ip), matches, svc, mgmt, client)
		}

		addr := netip.AddrFrom4([4]byte{byte(ip >> 24), byte(ip >> 16), byte(ip >> 8), byte(ip)})
		if got := keytable.ServiceSubnet.Contains(addr); got != svc {
			t.Fatalf("seed=%d iter=%d ServiceSubnet.Contains(%s) = %v, want %v",
				seed, i, keytable.FormatIPv4(ip), got, svc)
		}
		if got := keytable.MgmtSubnet.Contains(addr); got != mgmt {
			t.Fatalf("seed=%d iter=%d MgmtSubnet.Contains(%s) = %v, want %v",
				seed, i, keytable.FormatIPv4(ip), got, mgmt)
		}
		if got := keytable.ClientSubnet.Contains(addr); got != client {
			t.Fatalf("seed=%d iter=%d ClientSubnet.Contains(%s) = %v, want %v",
				seed, i, keytable.FormatIPv4(ip), got, client)
		}
	}

	// 10,000 uniform random uint32 IPs across the full IPv4 space.
	for i := range 10_000 {
		checkIP(i, rng.Uint32())
	}
	// Additional 2,000 IPs focused inside 10.0.0.0/8 to heavily sample subnet boundaries.
	for i := range 2_000 {
		ip := keytable.IPv4(10, byte(rng.IntN(256)), byte(rng.IntN(256)), byte(rng.IntN(256)))
		checkIP(10_000+i, ip)
	}
}

func TestPropValidateIndexBijection(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x51a7_0102))

	for i := range 500 {
		issued := int64(1_700_000_000) + rng.Int64N(1_000_000)
		expires := issued + 1 + rng.Int64N(86_400)
		kt := generateValidKeyTable(rng, 0, 12, uint64(i+1), issued, expires)

		if err := keytable.ValidateKeyTable(kt); err != nil {
			t.Fatalf("seed=%d iter=%d ValidateKeyTable(valid) unexpected error: %v", seed, i, err)
		}
		idx, err := keytable.BuildIndex(kt)
		if err != nil {
			t.Fatalf("seed=%d iter=%d BuildIndex(valid) unexpected error: %v", seed, i, err)
		}

		// Verify exact ByNode / ByKey / ByIP bijection matching cryptokey_routing_unique_owner.
		for _, p := range kt.Peers {
			var pk [keytable.WGKeySize]byte
			copy(pk[:], p.WgPublicKey)

			byNode, ok := idx.ByNode(p.NodeId)
			if !ok || byNode != p {
				t.Fatalf("seed=%d iter=%d ByNode(%d) = (%v, %v), want exact peer", seed, i, p.NodeId, byNode, ok)
			}
			byKey, ok := idx.ByKey(pk)
			if !ok || byKey != p {
				t.Fatalf("seed=%d iter=%d ByKey(node %d) = (%v, %v), want exact peer", seed, i, p.NodeId, byKey, ok)
			}
			byMgmt, ok := idx.ByIP(p.MgmtIp.Address)
			if !ok || byMgmt != p {
				t.Fatalf("seed=%d iter=%d ByIP(mgmt %s) = (%v, %v), want node %d",
					seed, i, keytable.FormatIPv4(p.MgmtIp.Address), byMgmt, ok, p.NodeId)
			}
			for _, cip := range p.ClientIps {
				byClient, ok := idx.ByIP(cip.Address)
				if !ok || byClient != p {
					t.Fatalf("seed=%d iter=%d ByIP(client %s) = (%v, %v), want node %d",
						seed, i, keytable.FormatIPv4(cip.Address), byClient, ok, p.NodeId)
				}
			}
		}

		// Service subnet IPs must never be owned by any peer in a valid table.
		if _, ok := idx.ByIP(keytable.RPCServerIP); ok {
			t.Fatalf("seed=%d iter=%d ByIP(RPCServerIP) = true, want false", seed, i)
		}

		// Build a >=2-peer valid base table for corruption testing.
		base := kt
		if len(base.Peers) < 2 {
			base = generateValidKeyTable(rng, 2, 6, uint64(i+1), issued, expires)
		}
		if len(base.Peers[0].ClientIps) == 0 {
			for {
				cip := randomClientIP(rng)
				baseIdx, buildErr := keytable.BuildIndex(base)
				if buildErr != nil {
					t.Fatalf("seed=%d iter=%d BuildIndex(base) error: %v", seed, i, buildErr)
				}
				if _, used := baseIdx.ByIP(cip); !used {
					base.Peers[0].ClientIps = []*rcnpb.Ipv4Address{{Address: cip}}
					break
				}
			}
		}

		corruptions := []struct {
			name    string
			mutate  func(c *rcnpb.KeyTable)
			wantErr error
		}{
			{
				name: "duplicate_node_id",
				mutate: func(c *rcnpb.KeyTable) {
					c.Peers[1].NodeId = c.Peers[0].NodeId
				},
				wantErr: keytable.ErrDuplicateNodeID,
			},
			{
				name: "duplicate_wg_key",
				mutate: func(c *rcnpb.KeyTable) {
					c.Peers[1].WgPublicKey = append([]byte(nil), c.Peers[0].WgPublicKey...)
				},
				wantErr: keytable.ErrDuplicateWGKey,
			},
			{
				name: "overlapping_mgmt_ip",
				mutate: func(c *rcnpb.KeyTable) {
					c.Peers[1].MgmtIp = &rcnpb.Ipv4Address{Address: c.Peers[0].MgmtIp.Address}
				},
				wantErr: keytable.ErrOverlappingIP,
			},
			{
				name: "overlapping_client_ip",
				mutate: func(c *rcnpb.KeyTable) {
					c.Peers[1].ClientIps = append(c.Peers[1].ClientIps, &rcnpb.Ipv4Address{
						Address: c.Peers[0].ClientIps[0].Address,
					})
				},
				wantErr: keytable.ErrOverlappingIP,
			},
			{
				name: "duplicate_client_ip_within_peer",
				mutate: func(c *rcnpb.KeyTable) {
					c.Peers[0].ClientIps = append(c.Peers[0].ClientIps, &rcnpb.Ipv4Address{
						Address: c.Peers[0].ClientIps[0].Address,
					})
				},
				wantErr: keytable.ErrDuplicateClientIP,
			},
			{
				name: "wrong_subnet_mgmt_ip",
				mutate: func(c *rcnpb.KeyTable) {
					c.Peers[0].MgmtIp = &rcnpb.Ipv4Address{Address: randomNonMgmtIP(rng)}
				},
				wantErr: keytable.ErrInvalidMgmtIP,
			},
			{
				name: "wrong_subnet_client_ip",
				mutate: func(c *rcnpb.KeyTable) {
					c.Peers[0].ClientIps[0] = &rcnpb.Ipv4Address{Address: randomNonClientIP(rng)}
				},
				wantErr: keytable.ErrInvalidClientIP,
			},
			{
				name: "expires_before_issued",
				mutate: func(c *rcnpb.KeyTable) {
					c.ExpiresAtUnix = c.IssuedAtUnix - 1 - rng.Int64N(1000)
				},
				wantErr: keytable.ErrInvalidLease,
			},
			{
				name: "zero_node_id",
				mutate: func(c *rcnpb.KeyTable) {
					c.Peers[0].NodeId = 0
				},
				wantErr: keytable.ErrInvalidNodeID,
			},
			{
				name: "unsorted_peers",
				mutate: func(c *rcnpb.KeyTable) {
					c.Peers[0], c.Peers[1] = c.Peers[1], c.Peers[0]
				},
				wantErr: keytable.ErrUnsortedPeers,
			},
			{
				name: "bad_wg_key_len",
				mutate: func(c *rcnpb.KeyTable) {
					badLen := rng.IntN(keytable.WGKeySize)
					c.Peers[0].WgPublicKey = c.Peers[0].WgPublicKey[:badLen]
				},
				wantErr: keytable.ErrInvalidWGKey,
			},
		}

		for _, tc := range corruptions {
			corrupted := proto.Clone(base).(*rcnpb.KeyTable)
			tc.mutate(corrupted)
			if err := keytable.ValidateKeyTable(corrupted); !errors.Is(err, tc.wantErr) {
				t.Fatalf("seed=%d iter=%d corruption=%s ValidateKeyTable() error = %v, want %v",
					seed, i, tc.name, err, tc.wantErr)
			}
			if _, err := keytable.BuildIndex(corrupted); !errors.Is(err, tc.wantErr) {
				t.Fatalf("seed=%d iter=%d corruption=%s BuildIndex() error = %v, want %v",
					seed, i, tc.name, err, tc.wantErr)
			}
		}
	}
}

func bigPeriodHealthy(pktCount, pingsOK, pingsTotal uint64) bool {
	if pktCount < 1 || pingsTotal < 1 {
		return false
	}
	lhs := new(big.Int).SetUint64(pingsOK)
	lhs.Lsh(lhs, 1)
	rhs := new(big.Int).SetUint64(pingsTotal)
	return lhs.Cmp(rhs) >= 0
}

func TestPropTTLBucketsAndReclamation(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x51a7_0202))

	// Every starting bucket 0..5 must deallocate in <= 6 consecutive unhealthy
	// periods and total <= 596 days (exact 596 from bucket 5).
	for start := 0; start <= keytable.MaxTTLBucketIdx; start++ {
		cur := start
		var totalDays uint32
		steps := 0
		for {
			days := keytable.TTLBuckets[cur]
			if days < 2 || days > 365 {
				t.Fatalf("TTLBuckets[%d] = %d, want in [2, 365]", cur, days)
			}
			totalDays += days
			steps++
			next, keep := keytable.StepTTL(cur, false)
			if !keep {
				if next != 0 {
					t.Fatalf("StepTTL(%d, false) returned (%d, false), want (0, false)", cur, next)
				}
				break
			}
			if next != cur-1 {
				t.Fatalf("StepTTL(%d, false) = (%d, true), want (%d, true)", cur, next, cur-1)
			}
			cur = next
		}
		if steps > 6 || steps != start+1 {
			t.Fatalf("start=%d unhealthy steps = %d, want %d (<= 6)", start, steps, start+1)
		}
		if totalDays > 596 {
			t.Fatalf("start=%d reclamation days = %d, want <= 596", start, totalDays)
		}
		if start == keytable.MaxTTLBucketIdx && totalDays != 596 {
			t.Fatalf("start=%d reclamation days = %d, want 596", start, totalDays)
		}
	}

	// 2,000 random health histories verifying bounds, monotonic promotion,
	// saturation at 365, overflow-free PeriodHealthy, and bounded reclamation.
	for i := range 2_000 {
		cur := rng.IntN(len(keytable.TTLBuckets))
		historyLen := 1 + rng.IntN(30)

		for step := range historyLen {
			var pktCount, pingsOK, pingsTotal uint64
			switch rng.IntN(4) {
			case 0:
				// Exercise high uint64 values near overflow boundaries.
				pktCount = 1 + rng.Uint64N(10)
				pingsTotal = math.MaxUint64 - rng.Uint64N(16)
				pingsOK = (pingsTotal / 2) + rng.Uint64N(3)
			default:
				pktCount = rng.Uint64N(5)
				pingsTotal = rng.Uint64N(20)
				if pingsTotal > 0 {
					pingsOK = rng.Uint64N(pingsTotal + 1)
				}
			}

			healthy := keytable.PeriodHealthy(pktCount, pingsOK, pingsTotal)
			if want := bigPeriodHealthy(pktCount, pingsOK, pingsTotal); healthy != want {
				t.Fatalf("seed=%d iter=%d step=%d PeriodHealthy(%d,%d,%d) = %v, want %v",
					seed, i, step, pktCount, pingsOK, pingsTotal, healthy, want)
			}

			next, keep := keytable.StepTTL(cur, healthy)
			if healthy {
				if !keep {
					t.Fatalf("seed=%d iter=%d step=%d StepTTL(%d, true) returned keep=false",
						seed, i, step, cur)
				}
				if next < cur {
					t.Fatalf("seed=%d iter=%d step=%d StepTTL(%d, true) = %d, violated monotonic promotion",
						seed, i, step, cur, next)
				}
				if cur == keytable.MaxTTLBucketIdx && (next != keytable.MaxTTLBucketIdx || keytable.TTLBuckets[next] != 365) {
					t.Fatalf("seed=%d iter=%d step=%d StepTTL(max, true) = %d (days=%d), want saturation at 365",
						seed, i, step, next, keytable.TTLBuckets[next])
				}
			} else if cur == 0 && keep {
				t.Fatalf("seed=%d iter=%d step=%d StepTTL(0, false) returned keep=true",
					seed, i, step)
			}

			if !keep {
				break
			}
			if next < 0 || next > keytable.MaxTTLBucketIdx {
				t.Fatalf("seed=%d iter=%d step=%d bucket %d out of range [0, %d]",
					seed, i, step, next, keytable.MaxTTLBucketIdx)
			}
			days := keytable.TTLBuckets[next]
			if days < 2 || days > 365 {
				t.Fatalf("seed=%d iter=%d step=%d TTLBuckets[%d] = %d out of [2, 365]",
					seed, i, step, next, days)
			}
			cur = next
		}
	}
}

func TestPropV1SignatureTamperRejection(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x51a7_0302))

	signer, err := keytable.GenerateSignerV1("coord-prop-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	for i := range 40 {
		baseTime := time.Unix(1_700_000_000+rng.Int64N(1_000_000), 0).UTC()
		leaseSecs := 60 + rng.Int64N(86_400)
		epoch := uint64(1 + rng.IntN(10_000))
		kt := generateValidKeyTable(rng, 1, 6, epoch, baseTime.Unix(), baseTime.Unix()+leaseSecs)

		signed, err := signer.SignKeyTable(kt)
		if err != nil {
			t.Fatalf("seed=%d iter=%d SignKeyTable() error: %v", seed, i, err)
		}
		if _, err := verifier.VerifySignedKeyTable(signed, baseTime, epoch-1); err != nil {
			t.Fatalf("seed=%d iter=%d VerifySignedKeyTable(untouched) error: %v", seed, i, err)
		}

		tamperCases := []struct {
			name          string
			mutate        func(c *rcnpb.SignedKeyTable)
			now           time.Time
			lastSeenEpoch uint64
			wantErr       error
		}{
			{
				name: "flip_payload_bit",
				mutate: func(c *rcnpb.SignedKeyTable) {
					idx := rng.IntN(len(c.CanonicalPayload))
					c.CanonicalPayload[idx] ^= byte(1 << uint(rng.IntN(8)))
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrInvalidSignature,
			},
			{
				name: "flip_ecdsa_sig_bit",
				mutate: func(c *rcnpb.SignedKeyTable) {
					sig := c.Signatures[0].Signature
					sig[rng.IntN(len(sig))] ^= byte(1 << uint(rng.IntN(8)))
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrInvalidSignature,
			},
			{
				name: "flip_mldsa_sig_bit",
				mutate: func(c *rcnpb.SignedKeyTable) {
					sig := c.Signatures[1].Signature
					sig[rng.IntN(len(sig))] ^= byte(1 << uint(rng.IntN(8)))
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrInvalidSignature,
			},
			{
				name: "suite_downgrade_unspecified",
				mutate: func(c *rcnpb.SignedKeyTable) {
					c.SuiteVersion = rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_UNSPECIFIED
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrSuiteDowngrade,
			},
			{
				name: "unknown_future_suite",
				mutate: func(c *rcnpb.SignedKeyTable) {
					c.SuiteVersion = rcnpb.CryptoSuiteVersion(2 + rng.IntN(100))
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrInvalidSuiteVersion,
			},
			{
				name: "strip_to_ecdsa_only",
				mutate: func(c *rcnpb.SignedKeyTable) {
					c.Signatures = c.Signatures[:1]
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrInvalidSignatureSet,
			},
			{
				name: "strip_to_mldsa_only",
				mutate: func(c *rcnpb.SignedKeyTable) {
					c.Signatures = c.Signatures[1:]
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrInvalidSignatureSet,
			},
			{
				name: "duplicate_ecdsa_signatures",
				mutate: func(c *rcnpb.SignedKeyTable) {
					c.Signatures[1] = proto.Clone(c.Signatures[0]).(*rcnpb.Signature)
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrInvalidSignatureSet,
			},
			{
				name: "duplicate_mldsa_signatures",
				mutate: func(c *rcnpb.SignedKeyTable) {
					c.Signatures[0] = proto.Clone(c.Signatures[1]).(*rcnpb.Signature)
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrInvalidSignatureSet,
			},
			{
				name: "extra_third_signature",
				mutate: func(c *rcnpb.SignedKeyTable) {
					c.Signatures = append(c.Signatures, proto.Clone(c.Signatures[0]).(*rcnpb.Signature))
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrInvalidSignatureSet,
			},
			{
				name:          "rollback_equal_epoch",
				mutate:        func(*rcnpb.SignedKeyTable) {},
				now:           baseTime,
				lastSeenEpoch: epoch,
				wantErr:       keytable.ErrEpochRollback,
			},
			{
				name:          "rollback_higher_epoch",
				mutate:        func(*rcnpb.SignedKeyTable) {},
				now:           baseTime,
				lastSeenEpoch: epoch + 1 + rng.Uint64N(1000),
				wantErr:       keytable.ErrEpochRollback,
			},
			{
				name:          "expired_lease",
				mutate:        func(*rcnpb.SignedKeyTable) {},
				now:           time.Unix(kt.ExpiresAtUnix+1+rng.Int64N(3600), 0).UTC(),
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrLeaseExpired,
			},
			{
				name: "mismatched_key_id",
				mutate: func(c *rcnpb.SignedKeyTable) {
					c.Signatures[1].KeyId = "coord-other"
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrInvalidSignatureSet,
			},
			{
				name: "unknown_key_id",
				mutate: func(c *rcnpb.SignedKeyTable) {
					c.Signatures[0].KeyId = "coord-unknown"
					c.Signatures[1].KeyId = "coord-unknown"
				},
				now:           baseTime,
				lastSeenEpoch: epoch - 1,
				wantErr:       keytable.ErrUnknownKeyID,
			},
		}

		for _, tc := range tamperCases {
			tampered := proto.Clone(signed).(*rcnpb.SignedKeyTable)
			tc.mutate(tampered)
			if _, err := verifier.VerifySignedKeyTable(tampered, tc.now, tc.lastSeenEpoch); !errors.Is(err, tc.wantErr) {
				t.Fatalf("seed=%d iter=%d tamper=%s VerifySignedKeyTable() error = %v, want %v",
					seed, i, tc.name, err, tc.wantErr)
			}
		}
	}
}

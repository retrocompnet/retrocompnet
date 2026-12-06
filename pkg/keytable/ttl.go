package keytable

// TTLBuckets defines the exponential-backoff client IP lease durations in days,
// matching ttl_buckets in formal/AllocationTTL.v.
var TTLBuckets = [6]uint32{2, 7, 20, 54, 148, 365}

// MaxTTLBucketIdx is the maximum valid index into TTLBuckets.
const MaxTTLBucketIdx = len(TTLBuckets) - 1

// PeriodHealthy reports whether a client IP allocation was healthy during a
// measurement period, matching period_healthy in formal/AllocationTTL.v:
// pktCount >= 1, pingsTotal >= 1, and 2*pingsOK >= pingsTotal (computed without
// uint64 overflow).
func PeriodHealthy(pktCount, pingsOK, pingsTotal uint64) bool {
	if pktCount < 1 || pingsTotal < 1 {
		return false
	}
	halfCeil := (pingsTotal / 2) + (pingsTotal % 2)
	return pingsOK >= halfCeil
}

// StepTTL computes the next TTL bucket index and whether the client IP
// allocation is kept, matching ttl_step in formal/AllocationTTL.v.
//
// When healthy is true, the bucket index advances by 1 up to MaxTTLBucketIdx
// and keep is true. When healthy is false, the bucket index steps down by 1,
// or returns (0, false) when already at bucket 0 to signal deallocation.
func StepTTL(bucketIdx int, healthy bool) (nextIdx int, keep bool) {
	if healthy {
		if bucketIdx < 0 {
			return 0, true
		}
		if bucketIdx >= MaxTTLBucketIdx {
			return MaxTTLBucketIdx, true
		}
		return bucketIdx + 1, true
	}
	if bucketIdx <= 0 {
		return 0, false
	}
	if bucketIdx > MaxTTLBucketIdx {
		return MaxTTLBucketIdx - 1, true
	}
	return bucketIdx - 1, true
}

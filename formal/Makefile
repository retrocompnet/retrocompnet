ROCQ ?= rocq
ROCQFLAGS := -Q . RCN

VFILES := \
	Types.v \
	KeyTable.v \
	AllocationTTL.v \
	DistributedNetwork.v \
	Proofs.v \
	CRDT.v \
	MerkleGossip.v \
	RaftCoord.v \
	CoordFailure.v \
	EndpointFailure.v \
	ABUpdateCrashSafety.v \
	Verify.v

VOFILES := $(VFILES:.v=.vo)

.PHONY: all verify check clean

all: $(VOFILES)

Types.vo: Types.v
	$(ROCQ) compile $(ROCQFLAGS) $<

KeyTable.vo: KeyTable.v Types.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

AllocationTTL.vo: AllocationTTL.v Types.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

DistributedNetwork.vo: DistributedNetwork.v Types.vo KeyTable.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

Proofs.vo: Proofs.v Types.vo KeyTable.vo DistributedNetwork.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

CRDT.vo: CRDT.v Types.vo KeyTable.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

MerkleGossip.vo: MerkleGossip.v Types.vo KeyTable.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

RaftCoord.vo: RaftCoord.v Types.vo KeyTable.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

CoordFailure.vo: CoordFailure.v Types.vo KeyTable.vo DistributedNetwork.vo Proofs.vo CRDT.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

EndpointFailure.vo: EndpointFailure.v Types.vo KeyTable.vo DistributedNetwork.vo Proofs.vo CRDT.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

ABUpdateCrashSafety.vo: ABUpdateCrashSafety.v Types.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

Verify.vo: Verify.v Types.vo KeyTable.vo AllocationTTL.vo DistributedNetwork.vo Proofs.vo CRDT.vo MerkleGossip.vo RaftCoord.vo CoordFailure.vo EndpointFailure.vo ABUpdateCrashSafety.vo
	$(ROCQ) compile $(ROCQFLAGS) $<

check: all
	$(ROCQ) check $(ROCQFLAGS) RCN.Types RCN.KeyTable RCN.AllocationTTL RCN.DistributedNetwork RCN.Proofs RCN.CRDT RCN.MerkleGossip RCN.RaftCoord RCN.CoordFailure RCN.EndpointFailure RCN.ABUpdateCrashSafety RCN.Verify

verify: all check
	$(ROCQ) compile $(ROCQFLAGS) Verify.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux

From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types KeyTable.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Signed Binary Merkle Trees & Anti-Entropy Gossip Soundness

    This module formalizes RCN's binary Merkle tree over [PeerRecord] leaves
    and proves anti-entropy reconciliation soundness universally over any
    collision-resistant, domain-separated hash functions [h_leaf] and [h_node]
    (modeled as an explicit [Prop] hypothesis [HashInjective], with zero axioms). *)

Inductive MerkleTree : Type :=
| MEmpty : MerkleTree
| MLeaf : PeerRecord -> MerkleTree
| MNode : MerkleTree -> MerkleTree -> MerkleTree.

Fixpoint merkle_root
    (h_leaf : PeerRecord -> nat)
    (h_node : nat -> nat -> nat)
    (t : MerkleTree) : nat :=
  match t with
  | MEmpty => 0
  | MLeaf r => h_leaf r
  | MNode l r => h_node (merkle_root h_leaf h_node l) (merkle_root h_leaf h_node r)
  end.

Fixpoint merkle_leaves (t : MerkleTree) : list PeerRecord :=
  match t with
  | MEmpty => nil
  | MLeaf r => [r]
  | MNode l r => merkle_leaves l ++ merkle_leaves r
  end.

(** Explicit collision-resistance and domain-separation hypothesis (a [Prop],
    never an [Axiom]). Models cryptographic domain separation between empty
    subtrees ([0]), leaf digests ([h_leaf r]), and internal node digests
    ([h_node x y]). *)
Definition HashInjective
    (h_leaf : PeerRecord -> nat)
    (h_node : nat -> nat -> nat) : Prop :=
  (forall r1 r2, h_leaf r1 = h_leaf r2 -> r1 = r2) /\
  (forall x1 y1 x2 y2, h_node x1 y1 = h_node x2 y2 -> x1 = x2 /\ y1 = y2) /\
  (forall r x y, h_leaf r <> h_node x y) /\
  (forall r, h_leaf r <> 0) /\
  (forall x y, h_node x y <> 0).

Theorem merkle_root_determines_tree :
  forall h_leaf h_node t1 t2,
    HashInjective h_leaf h_node ->
    merkle_root h_leaf h_node t1 = merkle_root h_leaf h_node t2 ->
    t1 = t2.
Proof.
  intros h_leaf h_node t1.
  induction t1 as [| r1 | l1 IHl r1 IHr];
    intros [| r2 | l2 r2] [Hleaf [Hnode [Hsep [Hleaf0 Hnode0]]]] Hroot;
    simpl in Hroot.
  - reflexivity.
  - exfalso. apply (Hleaf0 r2). symmetry. exact Hroot.
  - exfalso. apply (Hnode0 (merkle_root h_leaf h_node l2) (merkle_root h_leaf h_node r2)).
    symmetry. exact Hroot.
  - exfalso. apply (Hleaf0 r1). exact Hroot.
  - f_equal. apply Hleaf. exact Hroot.
  - exfalso. apply (Hsep r1 (merkle_root h_leaf h_node l2) (merkle_root h_leaf h_node r2)).
    exact Hroot.
  - exfalso. apply (Hnode0 (merkle_root h_leaf h_node l1) (merkle_root h_leaf h_node r1)).
    exact Hroot.
  - exfalso. apply (Hsep r2 (merkle_root h_leaf h_node l1) (merkle_root h_leaf h_node r1)).
    symmetry. exact Hroot.
  - destruct (Hnode _ _ _ _ Hroot) as [Hrl Hrr].
    assert (Hinj : HashInjective h_leaf h_node)
      by (split; [exact Hleaf | split; [exact Hnode | split; [exact Hsep | split; [exact Hleaf0 | exact Hnode0]]]]).
    f_equal.
    + exact (IHl l2 Hinj Hrl).
    + exact (IHr r2 Hinj Hrr).
Qed.

Definition mkKeyTable
    (e issued exp : nat) (entries : list PeerRecord) : KeyTable := {|
  kt_epoch := e;
  kt_issued_at := issued;
  kt_expires_at := exp;
  kt_entries := entries;
|}.

(** Anti-entropy soundness: if a peer reconstructs a Merkle tree [t_peer] via
    [IHAVE]/[IWANT] gossip whose computed root matches the coordinator's signed
    root [merkle_root h_leaf h_node t_srv], then [t_peer] contains the exact
    same peer list, preserves [WF_KeyTable commit_fn], and induces identical
    [lookup_by_key] and [lookup_by_ip] cryptokey routing. *)
Theorem merkle_anti_entropy_soundness :
  forall commit_fn h_leaf h_node e issued exp t_srv t_peer,
    HashInjective h_leaf h_node ->
    merkle_root h_leaf h_node t_peer = merkle_root h_leaf h_node t_srv ->
    WF_KeyTable commit_fn (mkKeyTable e issued exp (merkle_leaves t_srv)) ->
    merkle_leaves t_peer = merkle_leaves t_srv /\
    WF_KeyTable commit_fn (mkKeyTable e issued exp (merkle_leaves t_peer)) /\
    (forall pk,
       lookup_by_key (mkKeyTable e issued exp (merkle_leaves t_peer)) pk =
       lookup_by_key (mkKeyTable e issued exp (merkle_leaves t_srv)) pk) /\
    (forall ip,
       lookup_by_ip (mkKeyTable e issued exp (merkle_leaves t_peer)) ip =
       lookup_by_ip (mkKeyTable e issued exp (merkle_leaves t_srv)) ip).
Proof.
  intros commit_fn h_leaf h_node e issued exp t_srv t_peer Hinj Hroot Hwf.
  pose proof (merkle_root_determines_tree h_leaf h_node t_peer t_srv Hinj Hroot) as Heq.
  subst t_peer.
  split; [reflexivity |].
  split; [exact Hwf |].
  split; [intro pk; reflexivity | intro ip; reflexivity].
Qed.

(** Partial subtree reconciliation soundness: when a peer's local left subtree
    digest matches [coord]'s left subtree digest, fetching only the missing
    right subtree via [IWANT] yields a tree identically equal to [coord]'s tree
    (and likewise symmetrically when the right subtree matches). *)
Theorem merkle_subtree_reconcile_sound :
  forall h_leaf h_node l_srv r_srv l_local r_local,
    HashInjective h_leaf h_node ->
    (merkle_root h_leaf h_node l_local = merkle_root h_leaf h_node l_srv ->
     MNode l_local r_srv = MNode l_srv r_srv /\
     merkle_leaves (MNode l_local r_srv) = merkle_leaves (MNode l_srv r_srv)) /\
    (merkle_root h_leaf h_node r_local = merkle_root h_leaf h_node r_srv ->
     MNode l_srv r_local = MNode l_srv r_srv /\
     merkle_leaves (MNode l_srv r_local) = merkle_leaves (MNode l_srv r_srv)).
Proof.
  intros h_leaf h_node l_srv r_srv l_local r_local Hinj.
  split; intro Hsub.
  - pose proof (merkle_root_determines_tree h_leaf h_node l_local l_srv Hinj Hsub) as Heq.
    subst l_local. split; reflexivity.
  - pose proof (merkle_root_determines_tree h_leaf h_node r_local r_srv Hinj Hsub) as Heq.
    subst r_local. split; reflexivity.
Qed.

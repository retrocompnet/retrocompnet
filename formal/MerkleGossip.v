From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types KeyTable.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Signed Binary Merkle Trees, Committed Root Envelopes, & Inclusion-Proof
      Anti-Entropy Gossip Soundness

    This module formalizes RCN's binary Merkle tree over [PeerRecord] leaves,
    the full [SignedMerkleRoot] envelope committing
    [(smr_epoch, smr_issued, smr_expires, smr_leaf_count, smr_root)] with
    strict anti-rollback epoch advance ([local_epoch < smr_epoch]), and
    explicit bottom-up Merkle inclusion-proof verification matching
    [pkg/merkle/merkle.go] — universally over any collision-resistant,
    domain-separated hash functions [h_leaf] and [h_node] (modeled as an
    explicit [Prop] hypothesis [HashInjective], with zero axioms). *)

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

(** ** Signed Merkle Root Envelope (Matching [pkg/merkle/merkle.go]) *)

Record SignedMerkleRoot := {
  smr_epoch : nat;
  smr_issued : nat;
  smr_expires : nat;
  smr_leaf_count : nat;
  smr_root : nat;
  smr_signed : bool;
}.

Definition mkKeyTable
    (e issued exp : nat) (entries : list PeerRecord) : KeyTable := {|
  kt_epoch := e;
  kt_issued_at := issued;
  kt_expires_at := exp;
  kt_entries := entries;
|}.

(** Coordinator-side signature binding all five payload fields
    [(smr_epoch, smr_issued, smr_expires, smr_leaf_count, smr_root)] to the
    authoritative tree [t_srv]. *)
Definition SignedRootAuthentic
    (h_leaf : PeerRecord -> nat)
    (h_node : nat -> nat -> nat)
    (t_srv : MerkleTree)
    (smr : SignedMerkleRoot) : Prop :=
  smr.(smr_signed) = true /\
  smr.(smr_issued) < smr.(smr_expires) /\
  smr.(smr_leaf_count) = length (merkle_leaves t_srv) /\
  smr.(smr_root) = merkle_root h_leaf h_node t_srv.

(** Endpoint acceptance check requiring valid signature, strict anti-rollback
    epoch advance ([local_epoch < smr_epoch]), strictly positive lease window
    ([smr_issued < smr_expires]), and unexpired lease ([now <= smr_expires]). *)
Definition SignedRootAcceptable
    (local_epoch now : nat)
    (smr : SignedMerkleRoot) : Prop :=
  smr.(smr_signed) = true /\
  local_epoch < smr.(smr_epoch) /\
  smr.(smr_issued) < smr.(smr_expires) /\
  now <= smr.(smr_expires).

(** Anti-rollback & lease rejection for stale or malformed signed roots. *)
Theorem merkle_stale_root_rejected :
  forall local_epoch now smr,
    (smr.(smr_epoch) <= local_epoch \/
     smr.(smr_expires) <= smr.(smr_issued) \/
     smr.(smr_expires) < now \/
     smr.(smr_signed) = false) ->
    ~ SignedRootAcceptable local_epoch now smr.
Proof.
  intros local_epoch now smr Hbad [Hsig [Hep [Hwin Hexp]]].
  destruct Hbad as [Hstale | [Hbadwin | [Hexpired | Hunsig]]].
  - exact (nat_lt_not_le _ _ Hep Hstale).
  - exact (nat_lt_not_le _ _ Hwin Hbadwin).
  - exact (nat_lt_not_le _ _ Hexpired Hexp).
  - rewrite Hunsig in Hsig. discriminate.
Qed.

(** Full anti-entropy soundness: accepting an authentic [SignedMerkleRoot]
    commits [(smr_epoch, smr_issued, smr_expires, smr_leaf_count, smr_root)],
    strictly advances [local_epoch < smr_epoch], enforces [lease_valid], and
    reconstructs the exact coordinator peer table, [WF_KeyTable], and
    cryptokey routing lookups. *)
Theorem merkle_anti_entropy_soundness :
  forall commit_fn h_leaf h_node local_epoch now t_srv t_peer smr,
    HashInjective h_leaf h_node ->
    SignedRootAuthentic h_leaf h_node t_srv smr ->
    SignedRootAcceptable local_epoch now smr ->
    merkle_root h_leaf h_node t_peer = smr.(smr_root) ->
    length (merkle_leaves t_peer) = smr.(smr_leaf_count) ->
    WF_KeyTable commit_fn
      (mkKeyTable smr.(smr_epoch) smr.(smr_issued) smr.(smr_expires) (merkle_leaves t_srv)) ->
    local_epoch < smr.(smr_epoch) /\
    lease_valid now
      (mkKeyTable smr.(smr_epoch) smr.(smr_issued) smr.(smr_expires) (merkle_leaves t_peer)) /\
    t_peer = t_srv /\
    merkle_leaves t_peer = merkle_leaves t_srv /\
    length (merkle_leaves t_peer) = length (merkle_leaves t_srv) /\
    WF_KeyTable commit_fn
      (mkKeyTable smr.(smr_epoch) smr.(smr_issued) smr.(smr_expires) (merkle_leaves t_peer)) /\
    (forall pk,
       lookup_by_key (mkKeyTable smr.(smr_epoch) smr.(smr_issued) smr.(smr_expires) (merkle_leaves t_peer)) pk =
       lookup_by_key (mkKeyTable smr.(smr_epoch) smr.(smr_issued) smr.(smr_expires) (merkle_leaves t_srv)) pk) /\
    (forall ip,
       lookup_by_ip (mkKeyTable smr.(smr_epoch) smr.(smr_issued) smr.(smr_expires) (merkle_leaves t_peer)) ip =
       lookup_by_ip (mkKeyTable smr.(smr_epoch) smr.(smr_issued) smr.(smr_expires) (merkle_leaves t_srv)) ip).
Proof.
  intros commit_fn h_leaf h_node local_epoch now t_srv t_peer smr
    Hinj [_ [_ [Hlc Hroot_srv]]] [_ [Hstrict_ep [Hwin Hexp]]] Hroot_peer _ Hwf.
  rewrite Hroot_srv in Hroot_peer.
  pose proof (merkle_root_determines_tree h_leaf h_node t_peer t_srv Hinj Hroot_peer) as Heq.
  subst t_peer.
  split; [exact Hstrict_ep |].
  split; [split; [exact Hwin | exact Hexp] |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [exact Hwf |].
  split; [intro pk; reflexivity | intro ip; reflexivity].
Qed.

(** ** Explicit Merkle Inclusion Proofs & Partial Subtree Reconciliation *)

Inductive ProofStep : Type :=
| SiblingLeft (h : nat)
| SiblingRight (h : nat).

Definition MerkleProof := list ProofStep.

Inductive PathDir : Type :=
| GoLeft
| GoRight.

(** Bottom-up Merkle proof evaluation matching [VerifyInclusionProof] in
    [pkg/merkle/merkle.go]. *)
Fixpoint eval_proof
    (h_node : nat -> nat -> nat)
    (cur : nat)
    (steps : MerkleProof) : nat :=
  match steps with
  | nil => cur
  | SiblingLeft sib :: rest => eval_proof h_node (h_node sib cur) rest
  | SiblingRight sib :: rest => eval_proof h_node (h_node cur sib) rest
  end.

Definition verify_subtree_proof
    (h_leaf : PeerRecord -> nat)
    (h_node : nat -> nat -> nat)
    (root : nat)
    (sub : MerkleTree)
    (proof : MerkleProof) : Prop :=
  eval_proof h_node (merkle_root h_leaf h_node sub) proof = root.

Definition verify_leaf_proof
    (h_leaf : PeerRecord -> nat)
    (h_node : nat -> nat -> nat)
    (root : nat)
    (r : PeerRecord)
    (proof : MerkleProof) : Prop :=
  verify_subtree_proof h_leaf h_node root (MLeaf r) proof.

(** Top-down path from the root corresponding to a bottom-up [MerkleProof]. *)
Fixpoint proof_to_path (steps : MerkleProof) : list PathDir :=
  match steps with
  | nil => nil
  | SiblingLeft _ :: rest => proof_to_path rest ++ [GoRight]
  | SiblingRight _ :: rest => proof_to_path rest ++ [GoLeft]
  end.

Fixpoint subtree_at (t : MerkleTree) (path : list PathDir) {struct path} : option MerkleTree :=
  match path with
  | nil => Some t
  | GoLeft :: rest =>
      match t with
      | MNode l _ => subtree_at l rest
      | _ => None
      end
  | GoRight :: rest =>
      match t with
      | MNode _ r => subtree_at r rest
      | _ => None
      end
  end.

Fixpoint replace_subtree
    (t : MerkleTree) (path : list PathDir) (sub : MerkleTree) {struct path} : option MerkleTree :=
  match path with
  | nil => Some sub
  | GoLeft :: rest =>
      match t with
      | MNode l r =>
          match replace_subtree l rest sub with
          | Some l' => Some (MNode l' r)
          | None => None
          end
      | _ => None
      end
  | GoRight :: rest =>
      match t with
      | MNode l r =>
          match replace_subtree r rest sub with
          | Some r' => Some (MNode l r')
          | None => None
          end
      | _ => None
      end
  end.

(** Helper lemmas for bottom-up [eval_proof] and top-down paths. *)

Lemma eval_proof_app :
  forall h_node cur s1 s2,
    eval_proof h_node cur (s1 ++ s2) = eval_proof h_node (eval_proof h_node cur s1) s2.
Proof.
  intros h_node cur s1. revert cur.
  induction s1 as [| [sib | sib] rest IH]; intros cur s2; simpl;
    [reflexivity | apply IH | apply IH].
Qed.

Lemma list_app_nil_r : forall {A : Type} (l : list A), l ++ nil = l.
Proof.
  intros A l. induction l as [| a rest IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma list_app_assoc : forall {A : Type} (l1 l2 l3 : list A), (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3).
Proof.
  intros A l1 l2 l3. induction l1 as [| a rest IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma proof_to_path_app :
  forall s1 s2,
    proof_to_path (s1 ++ s2) = proof_to_path s2 ++ proof_to_path s1.
Proof.
  induction s1 as [| [sib | sib] rest IH]; intros s2; simpl.
  - rewrite list_app_nil_r. reflexivity.
  - rewrite IH. rewrite <- list_app_assoc. reflexivity.
  - rewrite IH. rewrite <- list_app_assoc. reflexivity.
Qed.

Lemma list_rev_ind :
  forall {A : Type} (P : list A -> Prop),
    P nil ->
    (forall x l, P l -> P (l ++ [x])) ->
    forall l, P l.
Proof.
  intros A P Hnil Hsnoc l.
  assert (Hgen : forall l1 l2, P l2 -> P (l2 ++ l1)).
  {
    induction l1 as [| a rest IH]; intros l2 Hl2.
    - rewrite list_app_nil_r. exact Hl2.
    - replace (l2 ++ a :: rest) with ((l2 ++ [a]) ++ rest)
        by (rewrite list_app_assoc; reflexivity).
      apply IH. apply Hsnoc. exact Hl2.
  }
  exact (Hgen l nil Hnil).
Qed.

Lemma subtree_at_leaves_incl :
  forall t path sub r,
    subtree_at t path = Some sub ->
    In r (merkle_leaves sub) ->
    In r (merkle_leaves t).
Proof.
  intros t path. revert t.
  induction path as [| [] rest IH]; intros t sub r Hsub Hr; simpl in Hsub.
  - inversion Hsub; subst. exact Hr.
  - destruct t as [| r0 | l r0]; try discriminate.
    simpl. apply in_app_iff. left. exact (IH l sub r Hsub Hr).
  - destruct t as [| r0 | l r0]; try discriminate.
    simpl. apply in_app_iff. right. exact (IH r0 sub r Hsub Hr).
Qed.

(** Core cryptographic inclusion-proof soundness lemma:
    WITHOUT assuming the verifier already possesses any sibling subtrees,
    any subtree [sub] with a valid inclusion proof [proof] against
    [merkle_root h_leaf h_node t_srv] MUST be the exact subtree located at
    [proof_to_path proof] in [t_srv]. *)
Lemma eval_proof_subtree_sound :
  forall h_leaf h_node proof t_srv sub,
    HashInjective h_leaf h_node ->
    verify_subtree_proof h_leaf h_node (merkle_root h_leaf h_node t_srv) sub proof ->
    subtree_at t_srv (proof_to_path proof) = Some sub.
Proof.
  intros h_leaf h_node proof.
  induction proof as [| step rest IH] using list_rev_ind;
    intros t_srv sub Hinj Hver; unfold verify_subtree_proof in Hver.
  - simpl in *.
    f_equal. symmetry.
    exact (merkle_root_determines_tree h_leaf h_node sub t_srv Hinj Hver).
  - rewrite eval_proof_app in Hver.
    rewrite proof_to_path_app.
    destruct step as [sib | sib]; simpl in *.
    + destruct t_srv as [| r0 | l_srv r_srv]; simpl in Hver.
      * exfalso. destruct Hinj as [_ [_ [_ [_ Hnode0]]]]. exact (Hnode0 _ _ Hver).
      * exfalso. destruct Hinj as [_ [_ [Hsep _]]]. exact (Hsep r0 _ _ (eq_sym Hver)).
      * destruct Hinj as [Hl [Hnode [Hs [Hl0 Hn0]]]].
        destruct (Hnode _ _ _ _ Hver) as [_ Hr_eq].
        apply IH; [| exact Hr_eq].
        split; [exact Hl | split; [exact Hnode | split; [exact Hs | split; [exact Hl0 | exact Hn0]]]].
    + destruct t_srv as [| r0 | l_srv r_srv]; simpl in Hver.
      * exfalso. destruct Hinj as [_ [_ [_ [_ Hnode0]]]]. exact (Hnode0 _ _ Hver).
      * exfalso. destruct Hinj as [_ [_ [Hsep _]]]. exact (Hsep r0 _ _ (eq_sym Hver)).
      * destruct Hinj as [Hl [Hnode [Hs [Hl0 Hn0]]]].
        destruct (Hnode _ _ _ _ Hver) as [Hl_eq _].
        apply IH; [| exact Hl_eq].
        split; [exact Hl | split; [exact Hnode | split; [exact Hs | split; [exact Hl0 | exact Hn0]]]].
Qed.

(** Sibling-hash consistency predicate between a peer's local tree [t_local]
    and a received inclusion proof [proof]: each sibling hash in [proof]
    matches the root digest of the peer's existing local sibling subtree. *)
Inductive ProofSiblingsMatch
    (h_leaf : PeerRecord -> nat)
    (h_node : nat -> nat -> nat) : MerkleTree -> MerkleProof -> Prop :=
| PSM_nil : forall t, ProofSiblingsMatch h_leaf h_node t nil
| PSM_snoc_left : forall l_loc r_loc sib prefix,
    merkle_root h_leaf h_node l_loc = sib ->
    ProofSiblingsMatch h_leaf h_node r_loc prefix ->
    ProofSiblingsMatch h_leaf h_node (MNode l_loc r_loc) (prefix ++ [SiblingLeft sib])
| PSM_snoc_right : forall l_loc r_loc sib prefix,
    merkle_root h_leaf h_node r_loc = sib ->
    ProofSiblingsMatch h_leaf h_node l_loc prefix ->
    ProofSiblingsMatch h_leaf h_node (MNode l_loc r_loc) (prefix ++ [SiblingRight sib]).

Lemma replace_subtree_preserves_eval_proof :
  forall h_leaf h_node t_local proof sub,
    ProofSiblingsMatch h_leaf h_node t_local proof ->
    exists t_new,
      replace_subtree t_local (proof_to_path proof) sub = Some t_new /\
      merkle_root h_leaf h_node t_new =
        eval_proof h_node (merkle_root h_leaf h_node sub) proof.
Proof.
  intros h_leaf h_node t_local proof sub Hmatch.
  induction Hmatch as
    [ t
    | l_loc r_loc sib prefix Hsib Hrest IH
    | l_loc r_loc sib prefix Hsib Hrest IH ].
  - exists sub. simpl. split; reflexivity.
  - rewrite eval_proof_app, proof_to_path_app. simpl.
    destruct IH as [r' [Hrep Hroot]].
    rewrite Hrep.
    exists (MNode l_loc r').
    split; [reflexivity | simpl; rewrite Hsib, Hroot; reflexivity].
  - rewrite eval_proof_app, proof_to_path_app. simpl.
    destruct IH as [l' [Hrep Hroot]].
    rewrite Hrep.
    exists (MNode l' r_loc).
    split; [reflexivity | simpl; rewrite Hsib, Hroot; reflexivity].
Qed.

(** Explicit leaf inclusion-proof soundness against a [SignedMerkleRoot]. *)
Theorem merkle_inclusion_proof_sound :
  forall h_leaf h_node t_srv smr r proof,
    HashInjective h_leaf h_node ->
    SignedRootAuthentic h_leaf h_node t_srv smr ->
    verify_leaf_proof h_leaf h_node smr.(smr_root) r proof ->
    subtree_at t_srv (proof_to_path proof) = Some (MLeaf r) /\
    In r (merkle_leaves t_srv).
Proof.
  intros h_leaf h_node t_srv smr r proof Hinj [_ [_ [_ Hroot_srv]]] Hver.
  unfold verify_leaf_proof in Hver.
  rewrite Hroot_srv in Hver.
  pose proof (eval_proof_subtree_sound h_leaf h_node proof t_srv (MLeaf r) Hinj Hver) as Hsub.
  split; [exact Hsub |].
  apply (subtree_at_leaves_incl t_srv (proof_to_path proof) (MLeaf r) r Hsub).
  simpl. left; reflexivity.
Qed.

(** Inclusion-proof-driven subtree reconciliation soundness:
    1. Pure inclusion soundness (ZERO assumption that the peer already holds
       sibling subtrees): verifying [verify_subtree_proof] against an authentic
       [SignedMerkleRoot] proves that [sub] is the exact authoritative subtree
       at [proof_to_path proof] in [t_srv] and every leaf in [sub] belongs to
       [merkle_leaves t_srv];
    2. Patch reconciliation soundness: when the peer additionally has a local
       tree [t_local] whose sibling digests along [proof] match, patching
       [replace_subtree t_local (proof_to_path proof) sub] yields a tree
       identically equal to [t_srv] with identical [merkle_leaves]. *)
Theorem merkle_subtree_reconcile_sound :
  forall h_leaf h_node local_epoch now t_srv smr sub proof,
    HashInjective h_leaf h_node ->
    SignedRootAuthentic h_leaf h_node t_srv smr ->
    SignedRootAcceptable local_epoch now smr ->
    verify_subtree_proof h_leaf h_node smr.(smr_root) sub proof ->
    (subtree_at t_srv (proof_to_path proof) = Some sub /\
     (forall r, In r (merkle_leaves sub) -> In r (merkle_leaves t_srv))) /\
    (forall t_local,
       ProofSiblingsMatch h_leaf h_node t_local proof ->
       exists t_reconciled,
         replace_subtree t_local (proof_to_path proof) sub = Some t_reconciled /\
         t_reconciled = t_srv /\
         merkle_leaves t_reconciled = merkle_leaves t_srv).
Proof.
  intros h_leaf h_node local_epoch now t_srv smr sub proof
    Hinj [_ [_ [_ Hroot_srv]]] _ Hver.
  unfold verify_subtree_proof in Hver.
  rewrite Hroot_srv in Hver.
  pose proof (eval_proof_subtree_sound h_leaf h_node proof t_srv sub Hinj Hver) as Hsub.
  split.
  - split; [exact Hsub |].
    intros r Hr.
    exact (subtree_at_leaves_incl t_srv (proof_to_path proof) sub r Hsub Hr).
  - intros t_local Hmatch.
    destruct (replace_subtree_preserves_eval_proof h_leaf h_node t_local proof sub Hmatch)
      as [t_new [Hrep Hroot_new]].
    rewrite Hver in Hroot_new.
    pose proof (merkle_root_determines_tree h_leaf h_node t_new t_srv Hinj Hroot_new) as Heq.
    exists t_new.
    split; [exact Hrep | split; [exact Heq | rewrite Heq; reflexivity]].
Qed.

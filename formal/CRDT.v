From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types KeyTable.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Conflict-Free Replicated Data Types (CRDTs) for Retrocomp Network (RCN)

    This module formalizes three state-based join-semilattice CRDTs for RCN's
    decentralized control plane, strictly using Rocq 9.3.0's [Corelib] with
    zero axioms:

    1. [RevocationGSet]  -- Grow-Only Set of signed revocation certificates for
       immediate out-of-band cutoff even when a node holds a stale KeyTable.
    2. [LocatorLWWMap]   -- Per-node Last-Writer-Wins (LWW) register map for
       ephemeral STUN/NAT underlay locators, strictly orthogonal to KeyTable
       cryptokey-routing invariants.
    3. [LivenessMaxReg]  -- Per-node Max-Register for reaper liveness
       timestamps, preventing false neglect revocations across observers. *)

(** ** A. [RevocationGSet]: Grow-Only Set of Signed Revocation Certificates *)

Record RevCert := mkRevCert {
  rc_pubkey : PubKey;
  rc_epoch : nat;
  rc_time : nat;
  rc_signed : bool;
}.

Definition GSet := list RevCert.

Definition gset_in (c : RevCert) (s : GSet) : Prop :=
  In c s.

Definition gset_eq (s1 s2 : GSet) : Prop :=
  forall c, gset_in c s1 <-> gset_in c s2.

Definition gset_merge (s1 s2 : GSet) : GSet :=
  s1 ++ s2.

Definition gset_revoked (s : GSet) (pk : PubKey) : Prop :=
  exists e t, In (mkRevCert pk e t true) s.

Theorem gset_merge_comm :
  forall s1 s2, gset_eq (gset_merge s1 s2) (gset_merge s2 s1).
Proof.
  intros s1 s2 c.
  unfold gset_in, gset_merge.
  split; intro H.
  - apply in_app_iff.
    destruct (proj1 (in_app_iff s1 s2 c) H) as [H1 | H2].
    + right; exact H1.
    + left; exact H2.
  - apply in_app_iff.
    destruct (proj1 (in_app_iff s2 s1 c) H) as [H2 | H1].
    + right; exact H2.
    + left; exact H1.
Qed.

Theorem gset_merge_assoc :
  forall s1 s2 s3,
    gset_eq (gset_merge (gset_merge s1 s2) s3)
            (gset_merge s1 (gset_merge s2 s3)).
Proof.
  intros s1 s2 s3 c.
  unfold gset_in, gset_merge.
  split; intro H.
  - apply in_app_iff.
    destruct (proj1 (in_app_iff (s1 ++ s2) s3 c) H) as [H12 | H3].
    + destruct (proj1 (in_app_iff s1 s2 c) H12) as [H1 | H2].
      * left; exact H1.
      * right. apply in_app_iff. left; exact H2.
    + right. apply in_app_iff. right; exact H3.
  - apply in_app_iff.
    destruct (proj1 (in_app_iff s1 (s2 ++ s3) c) H) as [H1 | H23].
    + left. apply in_app_iff. left; exact H1.
    + destruct (proj1 (in_app_iff s2 s3 c) H23) as [H2 | H3].
      * left. apply in_app_iff. right; exact H2.
      * right; exact H3.
Qed.

Theorem gset_merge_idem :
  forall s, gset_eq (gset_merge s s) s.
Proof.
  intros s c.
  unfold gset_in, gset_merge.
  split; intro H.
  - destruct (proj1 (in_app_iff s s c) H) as [H1 | H1]; exact H1.
  - apply in_app_iff. left; exact H.
Qed.

Theorem gset_revocation_monotone :
  forall s1 s2 pk,
    gset_revoked s1 pk ->
    gset_revoked (gset_merge s1 s2) pk.
Proof.
  intros s1 s2 pk [e [t Hin]].
  exists e, t.
  unfold gset_merge.
  apply in_app_iff.
  left; exact Hin.
Qed.

(** Packet authorization combining local KeyTable cryptokey routing with the
    out-of-band [RevocationGSet]. *)
Definition packet_allowed_with_gset
    (kt : KeyTable) (rev_set : GSet) (pk : PubKey) (ip : OverlayIP) : Prop :=
  (exists r, lookup_by_key kt pk = Some r /\ peer_owns_ip r ip) /\
  ~ gset_revoked rev_set pk.

(** Even when a node's local [KeyTable] is still at a stale epoch
    [kt.(kt_epoch) < e_rev] that has not yet removed [pk], receiving a signed
    revocation certificate in [rev_set] immediately blocks packets from [pk]. *)
Theorem gset_immediate_cutoff_despite_stale_epoch :
  forall kt rev_set pk ip e_rev t_rev,
    kt.(kt_epoch) < e_rev ->
    In (mkRevCert pk e_rev t_rev true) rev_set ->
    ~ packet_allowed_with_gset kt rev_set pk ip.
Proof.
  intros kt rev_set pk ip e_rev t_rev _ Hin [_ Hnot_rev].
  apply Hnot_rev.
  exists e_rev, t_rev.
  exact Hin.
Qed.

(** ** B. [LocatorLWWMap]: Per-Node Underlay Endpoint LWW-Register CRDT *)

Record Locator := mkLocator {
  loc_seq : nat;
  loc_underlay : UnderlayAddr;
  loc_relay : nat;
}.

(** Elementary [Corelib]-only lemmas for [Nat.compare]. *)

Lemma nat_compare_refl : forall n, Nat.compare n n = Eq.
Proof.
  induction n as [| n IH]; simpl; [reflexivity | exact IH].
Qed.

Lemma nat_compare_eq : forall n m, Nat.compare n m = Eq -> n = m.
Proof.
  induction n as [| n IH]; intros [| m] H; simpl in H;
    try reflexivity; try discriminate.
  f_equal. apply IH. exact H.
Qed.

Lemma nat_compare_antisym : forall n m, Nat.compare m n = CompOpp (Nat.compare n m).
Proof.
  induction n as [| n IH]; intros [| m]; simpl;
    try reflexivity.
  apply IH.
Qed.

Lemma nat_compare_lt_trans :
  forall a b c, Nat.compare a b = Lt -> Nat.compare b c = Lt -> Nat.compare a c = Lt.
Proof.
  induction a as [| a IH]; intros [| b] [| c] Hab Hbc; simpl in *;
    try discriminate; try reflexivity.
  exact (IH b c Hab Hbc).
Qed.

(** Total lexicographic order on [Locator]:
    higher [loc_seq] wins; ties broken by higher [loc_underlay], then higher [loc_relay]. *)
Definition loc_cmp (a b : Locator) : comparison :=
  match Nat.compare a.(loc_seq) b.(loc_seq) with
  | Eq =>
      match Nat.compare a.(loc_underlay) b.(loc_underlay) with
      | Eq => Nat.compare a.(loc_relay) b.(loc_relay)
      | c => c
      end
  | c => c
  end.

Lemma loc_cmp_refl : forall a, loc_cmp a a = Eq.
Proof.
  intros [s u r].
  unfold loc_cmp; simpl.
  rewrite !nat_compare_refl.
  reflexivity.
Qed.

Lemma loc_cmp_eq : forall a b, loc_cmp a b = Eq -> a = b.
Proof.
  intros [s1 u1 r1] [s2 u2 r2] H.
  unfold loc_cmp in H; simpl in H.
  destruct (Nat.compare s1 s2) eqn:Es; try discriminate.
  destruct (Nat.compare u1 u2) eqn:Eu; try discriminate.
  apply nat_compare_eq in Es.
  apply nat_compare_eq in Eu.
  apply nat_compare_eq in H.
  subst. reflexivity.
Qed.

Lemma loc_cmp_antisym : forall a b, loc_cmp b a = CompOpp (loc_cmp a b).
Proof.
  intros [s1 u1 r1] [s2 u2 r2].
  unfold loc_cmp; simpl.
  rewrite (nat_compare_antisym s1 s2).
  destruct (Nat.compare s1 s2) eqn:Es; simpl; try reflexivity.
  rewrite (nat_compare_antisym u1 u2).
  destruct (Nat.compare u1 u2) eqn:Eu; simpl; try reflexivity.
  apply nat_compare_antisym.
Qed.

Lemma loc_cmp_lt_trans :
  forall a b c, loc_cmp a b = Lt -> loc_cmp b c = Lt -> loc_cmp a c = Lt.
Proof.
  intros [s1 u1 r1] [s2 u2 r2] [s3 u3 r3] Hab Hbc.
  unfold loc_cmp in *; simpl in *.
  destruct (Nat.compare s1 s2) eqn:Es12; try discriminate.
  - apply nat_compare_eq in Es12; subst s2.
    destruct (Nat.compare s1 s3) eqn:Es13; try discriminate; try reflexivity.
    destruct (Nat.compare u1 u2) eqn:Eu12; try discriminate.
    + apply nat_compare_eq in Eu12; subst u2.
      destruct (Nat.compare u1 u3) eqn:Eu13; try discriminate; try reflexivity.
      exact (nat_compare_lt_trans r1 r2 r3 Hab Hbc).
    + destruct (Nat.compare u2 u3) eqn:Eu23; try discriminate.
      * apply nat_compare_eq in Eu23; subst u3.
        rewrite Eu12. reflexivity.
      * rewrite (nat_compare_lt_trans u1 u2 u3 Eu12 Eu23). reflexivity.
  - destruct (Nat.compare s2 s3) eqn:Es23; try discriminate.
    + apply nat_compare_eq in Es23; subst s3.
      rewrite Es12. reflexivity.
    + rewrite (nat_compare_lt_trans s1 s2 s3 Es12 Es23). reflexivity.
Qed.

Definition loc_join (a b : Locator) : Locator :=
  match loc_cmp a b with
  | Lt => b
  | Eq => a
  | Gt => a
  end.

Lemma loc_join_comm : forall a b, loc_join a b = loc_join b a.
Proof.
  intros a b.
  unfold loc_join.
  rewrite (loc_cmp_antisym a b).
  destruct (loc_cmp a b) eqn:E; simpl.
  - apply loc_cmp_eq in E. exact E.
  - reflexivity.
  - reflexivity.
Qed.

Lemma loc_join_idem : forall a, loc_join a a = a.
Proof.
  intro a.
  unfold loc_join.
  rewrite loc_cmp_refl.
  reflexivity.
Qed.

Lemma loc_join_assoc : forall a b c, loc_join (loc_join a b) c = loc_join a (loc_join b c).
Proof.
  intros a b c.
  unfold loc_join.
  destruct (loc_cmp a b) eqn:Eab.
  - apply loc_cmp_eq in Eab; subst b.
    destruct (loc_cmp a c) eqn:Eac.
    + rewrite loc_cmp_refl. reflexivity.
    + rewrite Eac. reflexivity.
    + rewrite loc_cmp_refl. reflexivity.
  - destruct (loc_cmp b c) eqn:Ebc.
    + apply loc_cmp_eq in Ebc; subst c.
      rewrite Eab. reflexivity.
    + rewrite (loc_cmp_lt_trans a b c Eab Ebc). reflexivity.
    + rewrite Eab. reflexivity.
  - destruct (loc_cmp b c) eqn:Ebc.
    + apply loc_cmp_eq in Ebc; subst c.
      rewrite Eab. reflexivity.
    + reflexivity.
    + assert (Eba : loc_cmp b a = Lt).
      { rewrite (loc_cmp_antisym a b), Eab. reflexivity. }
      assert (Ecb : loc_cmp c b = Lt).
      { rewrite (loc_cmp_antisym b c), Ebc. reflexivity. }
      assert (Eca : loc_cmp c a = Lt) by (exact (loc_cmp_lt_trans c b a Ecb Eba)).
      assert (Eac : loc_cmp a c = Gt).
      { rewrite (loc_cmp_antisym c a), Eca. reflexivity. }
      rewrite Eac, Eab. reflexivity.
Qed.

Definition LWWMap := NodeId -> option Locator.

Definition lww_merge (m1 m2 : LWWMap) : LWWMap :=
  fun n =>
    match m1 n, m2 n with
    | Some a, Some b => Some (loc_join a b)
    | Some a, None => Some a
    | None, Some b => Some b
    | None, None => None
    end.

Theorem lww_merge_comm :
  forall m1 m2 n, lww_merge m1 m2 n = lww_merge m2 m1 n.
Proof.
  intros m1 m2 n.
  unfold lww_merge.
  destruct (m1 n) as [a |]; destruct (m2 n) as [b |]; try reflexivity.
  f_equal. apply loc_join_comm.
Qed.

Theorem lww_merge_assoc :
  forall m1 m2 m3 n,
    lww_merge (lww_merge m1 m2) m3 n = lww_merge m1 (lww_merge m2 m3) n.
Proof.
  intros m1 m2 m3 n.
  unfold lww_merge.
  destruct (m1 n) as [a |]; destruct (m2 n) as [b |]; destruct (m3 n) as [c |];
    try reflexivity.
  f_equal. apply loc_join_assoc.
Qed.

Theorem lww_merge_idem :
  forall m n, lww_merge m m n = m n.
Proof.
  intros m n.
  unfold lww_merge.
  destruct (m n) as [a |]; try reflexivity.
  f_equal. apply loc_join_idem.
Qed.

(** Full per-node control state pairing the authoritative [KeyTable] with the
    [RevocationGSet] and ephemeral [LocatorLWWMap] CRDTs. *)
Record NodeControlState := mkNodeControlState {
  ncs_table : KeyTable;
  ncs_revoked : GSet;
  ncs_locators : LWWMap;
}.

Definition ncs_merge_locators (st : NodeControlState) (m : LWWMap) : NodeControlState :=
  mkNodeControlState st.(ncs_table) st.(ncs_revoked) (lww_merge st.(ncs_locators) m).

(** Merging any [LWWMap] (e.g., under arbitrary STUN/NAT underlay churn) leaves
    [WF_KeyTable], cryptokey-routing lookups, and the revocation set completely
    invariant. *)
Theorem lww_orthogonal_to_keytable :
  forall commit_fn st m ip pk,
    WF_KeyTable commit_fn st.(ncs_table) ->
    let st' := ncs_merge_locators st m in
    WF_KeyTable commit_fn st'.(ncs_table) /\
    lookup_by_ip st'.(ncs_table) ip = lookup_by_ip st.(ncs_table) ip /\
    lookup_by_key st'.(ncs_table) pk = lookup_by_key st.(ncs_table) pk /\
    st'.(ncs_revoked) = st.(ncs_revoked).
Proof.
  intros commit_fn st m ip pk Hwf.
  simpl.
  split; [exact Hwf | split; [reflexivity | split; reflexivity]].
Qed.

(** ** C. [LivenessMaxReg]: Reaper Liveness Max-Register CRDT *)

Lemma nat_max_comm : forall a b, Nat.max a b = Nat.max b a.
Proof.
  induction a as [| a IH]; intros [| b]; simpl; [reflexivity | reflexivity | reflexivity |].
  f_equal. apply IH.
Qed.

Lemma nat_max_assoc : forall a b c, Nat.max (Nat.max a b) c = Nat.max a (Nat.max b c).
Proof.
  induction a as [| a IH]; intros [| b] [| c]; simpl; try reflexivity.
  f_equal. apply IH.
Qed.

Lemma nat_max_idem : forall a, Nat.max a a = a.
Proof.
  induction a as [| a IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma nat_le_max_l : forall a b, a <= Nat.max a b.
Proof.
  induction a as [| a IH]; intros [| b]; simpl.
  - apply nat_le_refl.
  - apply nat_le_0_l.
  - apply nat_le_refl.
  - apply le_n_S. apply IH.
Qed.

Definition MaxReg := NodeId -> nat.

Definition maxreg_merge (r1 r2 : MaxReg) : MaxReg :=
  fun n => Nat.max (r1 n) (r2 n).

Theorem maxreg_merge_comm :
  forall r1 r2 n, maxreg_merge r1 r2 n = maxreg_merge r2 r1 n.
Proof.
  intros r1 r2 n.
  unfold maxreg_merge.
  apply nat_max_comm.
Qed.

Theorem maxreg_merge_assoc :
  forall r1 r2 r3 n,
    maxreg_merge (maxreg_merge r1 r2) r3 n = maxreg_merge r1 (maxreg_merge r2 r3) n.
Proof.
  intros r1 r2 r3 n.
  unfold maxreg_merge.
  apply nat_max_assoc.
Qed.

Theorem maxreg_merge_idem :
  forall r n, maxreg_merge r r n = r n.
Proof.
  intros r n.
  unfold maxreg_merge.
  apply nat_max_idem.
Qed.

(** Merging another observer's liveness register never triggers a false neglect
    revocation for a node observed alive by observer 1 within [neglect_ttl]. *)
Theorem maxreg_no_false_neglect :
  forall r1 r2 n neglect_ttl now,
    r1 n + neglect_ttl >= now ->
    maxreg_merge r1 r2 n + neglect_ttl >= now.
Proof.
  intros r1 r2 n neglect_ttl now Halive.
  unfold ge in *.
  unfold maxreg_merge.
  apply nat_le_trans with (m := r1 n + neglect_ttl).
  - exact Halive.
  - apply nat_add_le_mono_r.
    apply nat_le_max_l.
Qed.

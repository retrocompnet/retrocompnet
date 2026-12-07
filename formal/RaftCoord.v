From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types KeyTable.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Multi-Node Raft Consensus for Split [coord] Coordinators

    This module formalizes Raft consensus for replicated RCN coordination
    servers using strictly Rocq 9.3.0's [Corelib] with zero axioms:

    1. Constructive Pigeonhole Quorum Intersection ([quorum_intersection]) on
       finite [NoDup] coordinator clusters.
    2. Genuine Raft Election Safety ([raft_election_safety]): at most one
       leader per term proved from [quorum_intersection] + [SingleVotePerTerm]
       (with ZERO baked-in leader-uniqueness guard in [RStep_Elect]).
    3. Raft Section 5.4.1 log up-to-date voting check ([log_up_to_date]),
       Figure 2 Rule 3 non-overwrite of matching/committed log entries in
       [RStep_AppendEntriesZero] / [RStep_AppendEntriesMatch], and current-term
       quorum commit ([RStep_Commit] via [rs_acks] / [matchIndex]).
    4. Raft Log Matching Property ([raft_log_matching_prefix]), Leader
       Completeness ([raft_leader_completeness]), and **cross-state**
       Committed Entry Persistence & Uniqueness ([raft_committed_entry_unique]).
    5. True **cross-state** linearizable [KeyTable] State Machine Safety
       ([raft_state_machine_safety]) across arbitrary transitions
       [RaftSteps st1 st2], with relaxed monotonic [ApplyCmdWF]
       ([kt.(kt_epoch) <= (apply_cmd kt cmd).(kt_epoch)]) matching
       [BumpEpoch] and rejected/no-op commands in [coord/raft/raftstore.go]. *)

Definition CoordId := nat.
Definition Term := nat.
Definition LogIndex := nat.
Definition CoordCmd := nat.

(** ** 1. Corelib List & Arithmetic Helpers for Pigeonhole Quorum Intersection *)

Lemma nat_add_lt_mono :
  forall a b c d, a < b -> c < d -> a + c < b + d.
Proof.
  intros a b c d Hab Hcd.
  apply nat_lt_trans with (m := b + c).
  - apply nat_add_lt_mono_r. exact Hab.
  - apply nat_add_lt_mono_l. exact Hcd.
Qed.

Lemma strong_ind_nat :
  forall P : nat -> Prop,
    (forall n, (forall k, k < n -> P k) -> P n) ->
    forall n, P n.
Proof.
  intros P Hstep n.
  assert (Hall : forall m k, k < m -> P k).
  {
    induction m as [| m IH]; intros k Hk.
    - inversion Hk.
    - apply Hstep. intros j Hj.
      apply IH.
      exact (nat_lt_le_trans j k m Hj (le_S_n _ _ Hk)).
  }
  exact (Hall (S n) n (nat_le_refl (S n))).
Qed.

Lemma length_app :
  forall {A : Type} (l1 l2 : list A),
    length (l1 ++ l2) = length l1 + length l2.
Proof.
  intros A l1 l2.
  induction l1 as [| a l1 IH]; simpl.
  - reflexivity.
  - f_equal. exact IH.
Qed.

Fixpoint remove_nat (x : nat) (l : list nat) : list nat :=
  match l with
  | nil => nil
  | y :: rest =>
      if Nat.eqb x y
      then remove_nat x rest
      else y :: remove_nat x rest
  end.

Lemma in_remove_nat_iff :
  forall x y l, In y (remove_nat x l) <-> In y l /\ y <> x.
Proof.
  intros x y l.
  induction l as [| a rest IH]; simpl; split; intro H.
  - contradiction.
  - destruct H as [H _]; contradiction.
  - destruct (Nat.eqb x a) eqn:E.
    + destruct (proj1 IH H) as [Hin Hneq].
      split; [right; exact Hin | exact Hneq].
    + destruct H as [-> | H].
      * split; [left; reflexivity |].
        intro Heq. subst. rewrite nat_eqb_refl in E. discriminate.
      * destruct (proj1 IH H) as [Hin Hneq].
        split; [right; exact Hin | exact Hneq].
  - destruct H as [[-> | Hin] Hneq].
    + destruct (Nat.eqb x y) eqn:E.
      * apply nat_eqb_eq in E. exfalso. apply Hneq. symmetry. exact E.
      * left; reflexivity.
    + destruct (Nat.eqb x a) eqn:E.
      * apply (proj2 IH). split; assumption.
      * right. apply (proj2 IH). split; assumption.
Qed.

Lemma remove_nat_not_in :
  forall x l, ~ In x l -> remove_nat x l = l.
Proof.
  intros x l.
  induction l as [| a rest IH]; simpl; intro Hnin.
  - reflexivity.
  - destruct (Nat.eqb x a) eqn:E.
    + apply nat_eqb_eq in E. subst.
      exfalso. apply Hnin. left; reflexivity.
    + f_equal. apply IH. intro Hin. apply Hnin. right; exact Hin.
Qed.

Lemma NoDup_remove_nat :
  forall x l, NoDup l -> NoDup (remove_nat x l).
Proof.
  intros x l Hnd.
  induction Hnd as [| a rest Hnin Hnd IH]; simpl.
  - constructor.
  - destruct (Nat.eqb x a) eqn:E.
    + exact IH.
    + constructor.
      * intro Hin. apply Hnin.
        exact (proj1 (proj1 (in_remove_nat_iff x a rest) Hin)).
      * exact IH.
Qed.

Lemma length_remove_nat_in :
  forall x l,
    NoDup l ->
    In x l ->
    length l = S (length (remove_nat x l)).
Proof.
  intros x l Hnd.
  induction Hnd as [| a rest Hnin Hnd IH]; simpl; intro Hin.
  - contradiction.
  - destruct (Nat.eqb x a) eqn:E.
    + apply nat_eqb_eq in E. subst a.
      rewrite (remove_nat_not_in x rest Hnin).
      reflexivity.
    + destruct Hin as [Heq | Hin].
      * subst a. rewrite nat_eqb_refl in E. discriminate.
      * simpl. f_equal. exact (IH Hin).
Qed.

Lemma NoDup_incl_length :
  forall (l1 l2 : list nat),
    NoDup l1 ->
    NoDup l2 ->
    (forall x, In x l1 -> In x l2) ->
    length l1 <= length l2.
Proof.
  intros l1.
  induction l1 as [| x rest IH]; intros l2 Hnd1 Hnd2 Hincl; simpl.
  - apply nat_le_0_l.
  - inversion Hnd1; subst.
    assert (Hx2 : In x l2) by (apply Hincl; left; reflexivity).
    rewrite (length_remove_nat_in x l2 Hnd2 Hx2).
    apply le_n_S.
    apply IH.
    + exact H2.
    + apply NoDup_remove_nat. exact Hnd2.
    + intros y Hy.
      apply in_remove_nat_iff.
      split.
      * apply Hincl. right; exact Hy.
      * intro Heq. subst y. apply H1. exact Hy.
Qed.

Lemma NoDup_app_disjoint :
  forall {A : Type} (l1 l2 : list A),
    NoDup l1 ->
    NoDup l2 ->
    (forall x, In x l1 -> ~ In x l2) ->
    NoDup (l1 ++ l2).
Proof.
  intros A l1 l2 Hnd1 Hnd2 Hdisj.
  induction Hnd1 as [| a rest Hnin Hnd1 IH]; simpl.
  - exact Hnd2.
  - constructor.
    + intro Hin.
      destruct (proj1 (in_app_iff rest l2 a) Hin) as [Hr | Hl2].
      * exact (Hnin Hr).
      * exact (Hdisj a (or_introl eq_refl) Hl2).
    + apply IH.
      intros x Hx. apply Hdisj. right; exact Hx.
Qed.

Fixpoint find_common (q1 q2 : list nat) : option nat :=
  match q1 with
  | nil => None
  | x :: rest =>
      if existsb (Nat.eqb x) q2
      then Some x
      else find_common rest q2
  end.

Lemma find_common_some :
  forall q1 q2 v,
    find_common q1 q2 = Some v ->
    In v q1 /\ In v q2.
Proof.
  induction q1 as [| x rest IH]; intros q2 v H; simpl in H.
  - discriminate.
  - destruct (existsb (Nat.eqb x) q2) eqn:E.
    + inversion H; subst v.
      split; [left; reflexivity |].
      destruct (proj1 (existsb_exists _ _) E) as [y [Hy Heq]].
      apply nat_eqb_eq in Heq. subst y. exact Hy.
    + destruct (IH q2 v H) as [H1 H2].
      split; [right; exact H1 | exact H2].
Qed.

Lemma find_common_none :
  forall q1 q2,
    find_common q1 q2 = None ->
    forall x, In x q1 -> ~ In x q2.
Proof.
  induction q1 as [| a rest IH]; intros q2 H x Hin1 Hin2; simpl in H.
  - contradiction.
  - destruct (existsb (Nat.eqb a) q2) eqn:E; [discriminate |].
    destruct Hin1 as [-> | Hin1].
    + assert (Hex : existsb (Nat.eqb x) q2 = true).
      { apply existsb_exists. exists x. split; [exact Hin2 | apply nat_eqb_refl]. }
      rewrite Hex in E. discriminate.
    + exact (IH q2 H x Hin1 Hin2).
Qed.

(** ** 2. Quorums and Constructive Pigeonhole Quorum Intersection *)

Definition Quorum (members : list CoordId) (q : list CoordId) : Prop :=
  NoDup q /\
  (forall c, In c q -> In c members) /\
  length members < 2 * length q.

Lemma quorum_nonempty :
  forall members q, Quorum members q -> exists c, In c q.
Proof.
  intros members q [_ [_ Hlen]].
  destruct q as [| c rest]; simpl in Hlen.
  - inversion Hlen.
  - exists c. left; reflexivity.
Qed.

Theorem quorum_intersection :
  forall members q1 q2,
    NoDup members ->
    Quorum members q1 ->
    Quorum members q2 ->
    exists v, In v q1 /\ In v q2.
Proof.
  intros members q1 q2 Hnd_m [Hnd1 [Hsub1 Hlen1]] [Hnd2 [Hsub2 Hlen2]].
  destruct (find_common q1 q2) as [v |] eqn:E.
  - exists v. exact (find_common_some q1 q2 v E).
  - exfalso.
    pose proof (find_common_none q1 q2 E) as Hdisj.
    assert (Hnd_app : NoDup (q1 ++ q2)) by (exact (NoDup_app_disjoint q1 q2 Hnd1 Hnd2 Hdisj)).
    assert (Hsub_app : forall c, In c (q1 ++ q2) -> In c members).
    {
      intros c Hc.
      destruct (proj1 (in_app_iff q1 q2 c) Hc) as [H1 | H2].
      - exact (Hsub1 c H1).
      - exact (Hsub2 c H2).
    }
    pose proof (NoDup_incl_length (q1 ++ q2) members Hnd_app Hnd_m Hsub_app) as Hsum_le.
    rewrite length_app in Hsum_le.
    assert (Hlt : length members + length members < 2 * length q1 + 2 * length q2).
    { exact (nat_add_lt_mono _ _ _ _ Hlen1 Hlen2). }
    assert (Hlhs : 2 * length members = length members + length members).
    { simpl. rewrite nat_add_0_r. reflexivity. }
    rewrite <- Hlhs in Hlt.
    rewrite <- nat_mul_add_distr_l in Hlt.
    assert (Hle : 2 * (length q1 + length q2) <= 2 * length members).
    { apply nat_mul_le_mono_l. exact Hsum_le. }
    exact (nat_lt_not_le _ _ Hlt Hle).
Qed.

(** ** 3. Voting & Raft Election Safety *)

Definition VoteRecord : Type := (CoordId * Term * CoordId)%type.
Definition LeaderGrant : Type := (Term * CoordId * list CoordId)%type.

Definition SingleVotePerTerm (votes : list VoteRecord) : Prop :=
  forall v t c1 c2,
    In (v, t, c1) votes ->
    In (v, t, c2) votes ->
    c1 = c2.

Definition ValidLeaderGrant
    (members : list CoordId) (votes : list VoteRecord) (g : LeaderGrant) : Prop :=
  let '(t, l, q) := g in
  Quorum members q /\
  forall v, In v q -> In (v, t, l) votes.

Definition SingleLeaderPerTerm (leaders : list LeaderGrant) : Prop :=
  forall t l1 q1 l2 q2,
    In (t, l1, q1) leaders ->
    In (t, l2, q2) leaders ->
    l1 = l2.

Theorem raft_election_safety :
  forall members votes t l1 q1 l2 q2,
    NoDup members ->
    SingleVotePerTerm votes ->
    ValidLeaderGrant members votes (t, l1, q1) ->
    ValidLeaderGrant members votes (t, l2, q2) ->
    l1 = l2.
Proof.
  intros members votes t l1 q1 l2 q2 Hnd_m Hsingle [Hq1 Hv1] [Hq2 Hv2].
  destruct (quorum_intersection members q1 q2 Hnd_m Hq1 Hq2) as [v [Hin1 Hin2]].
  exact (Hsingle v t l1 l2 (Hv1 v Hin1) (Hv2 v Hin2)).
Qed.

(** ** 4. Raft Logs, Up-To-Date Comparison, and Log Matching Semantics *)

Record LogEntry := mkLogEntry {
  le_term : Term;
  le_cmd : CoordCmd;
}.

Definition RaftLog := list LogEntry.

Fixpoint log_at (l : RaftLog) (idx : LogIndex) : option LogEntry :=
  match l, idx with
  | nil, _ => None
  | e :: _, 0 => Some e
  | _ :: rest, S n => log_at rest n
  end.

Fixpoint take_log (n : nat) (l : RaftLog) : RaftLog :=
  match n, l with
  | 0, _ => nil
  | S _, nil => nil
  | S k, e :: rest => e :: take_log k rest
  end.

Fixpoint last_term (l : RaftLog) : Term :=
  match l with
  | nil => 0
  | [e] => e.(le_term)
  | _ :: rest => last_term rest
  end.

(** Raft Section 5.4.1 log up-to-date relation: candidate's log is at least as
    up-to-date as voter's log iff candidate has a higher last entry term, or
    equal last entry term with length >= voter's length. *)
Definition log_up_to_date (cand_log voter_log : RaftLog) : Prop :=
  last_term voter_log < last_term cand_log \/
  (last_term voter_log = last_term cand_log /\ length voter_log <= length cand_log).

Lemma log_at_some_lt :
  forall l idx e, log_at l idx = Some e -> idx < length l.
Proof.
  induction l as [| a rest IH]; intros [| n] e H; simpl in H.
  - discriminate.
  - discriminate.
  - simpl. apply le_n_S. apply nat_le_0_l.
  - simpl. apply le_n_S. exact (IH n e H).
Qed.

Lemma log_at_none_ge :
  forall l idx, length l <= idx -> log_at l idx = None.
Proof.
  induction l as [| a rest IH]; intros [| n] H; simpl in *.
  - reflexivity.
  - reflexivity.
  - inversion H.
  - apply IH. apply le_S_n. exact H.
Qed.

Lemma log_at_app_lt :
  forall l1 l2 idx,
    idx < length l1 ->
    log_at (l1 ++ l2) idx = log_at l1 idx.
Proof.
  induction l1 as [| a rest IH]; intros l2 [| n] H; simpl in *.
  - inversion H.
  - inversion H.
  - reflexivity.
  - apply IH. apply le_S_n. exact H.
Qed.

Lemma log_at_app_ge :
  forall l1 l2 idx,
    length l1 <= idx ->
    log_at (l1 ++ l2) idx = log_at l2 (idx - length l1).
Proof.
  induction l1 as [| a rest IH]; intros l2 [| n] H; simpl in *.
  - reflexivity.
  - reflexivity.
  - inversion H.
  - apply IH. apply le_S_n. exact H.
Qed.

Lemma log_at_snoc_eq :
  forall l e, log_at (l ++ [e]) (length l) = Some e.
Proof.
  intros l e.
  rewrite (log_at_app_ge l [e] (length l) (nat_le_refl _)).
  rewrite nat_sub_diag.
  reflexivity.
Qed.

Lemma last_term_snoc :
  forall l e, last_term (l ++ [e]) = e.(le_term).
Proof.
  induction l as [| a rest IH]; intro e; simpl.
  - reflexivity.
  - destruct rest as [| b rest']; simpl in *; [reflexivity | exact (IH e)].
Qed.

Lemma last_term_nonempty_entry :
  forall l,
    0 < length l ->
    exists k e,
      S k = length l /\
      log_at l k = Some e /\
      last_term l = e.(le_term).
Proof.
  induction l as [| a rest IH]; intro Hlen; simpl in Hlen.
  - inversion Hlen.
  - destruct rest as [| b rest'].
    + exists 0, a. repeat split; reflexivity.
    + assert (Hpos : 0 < length (b :: rest')) by (simpl; apply le_n_S; apply nat_le_0_l).
      destruct (IH Hpos) as [k [e [Hlen' [Hlog Hlt]]]].
      exists (S k), e.
      split; [simpl; f_equal; exact Hlen' |].
      split; [simpl; exact Hlog |].
      simpl. exact Hlt.
Qed.

Lemma last_term_pos_nonempty :
  forall l, 0 < last_term l -> 0 < length l.
Proof.
  destruct l as [| a rest]; simpl; intro H.
  - inversion H.
  - apply le_n_S. apply nat_le_0_l.
Qed.

Lemma log_at_take_lt :
  forall n l idx, idx < n -> log_at (take_log n l) idx = log_at l idx.
Proof.
  induction n as [| n IH]; intros [| a rest] [| idx] H; simpl in *;
    try (inversion H; fail); try reflexivity.
  apply IH. apply le_S_n. exact H.
Qed.

Lemma log_at_take_ge :
  forall n l idx, n <= idx -> log_at (take_log n l) idx = None.
Proof.
  induction n as [| n IH]; intros [| a rest] [| idx] H; simpl in *;
    try (inversion H; fail); try reflexivity.
  apply IH. apply le_S_n. exact H.
Qed.

Lemma length_take_log_le :
  forall n l, n <= length l -> length (take_log n l) = n.
Proof.
  induction n as [| n IH]; intros [| a rest] H; simpl in *.
  - reflexivity.
  - reflexivity.
  - inversion H.
  - f_equal. apply IH. apply le_S_n. exact H.
Qed.

Lemma take_log_eq_from_prefix :
  forall n l1 l2,
    n <= length l1 ->
    n <= length l2 ->
    (forall j, j < n -> log_at l1 j = log_at l2 j) ->
    take_log n l1 = take_log n l2.
Proof.
  induction n as [| n IH]; intros [| a1 r1] [| a2 r2] H1 H2 Heq; simpl in *;
    try reflexivity; try (inversion H1; fail); try (inversion H2; fail).
  assert (Hhead : Some a1 = Some a2).
  { apply (Heq 0). apply le_n_S. apply nat_le_0_l. }
  inversion Hhead; subst a2.
  f_equal.
  apply IH.
  - apply le_S_n. exact H1.
  - apply le_S_n. exact H2.
  - intros j Hj. apply (Heq (S j)). apply le_n_S. exact Hj.
Qed.

Lemma take_log_S_snoc :
  forall l n e,
    log_at l n = Some e ->
    take_log (S n) l = take_log n l ++ [e].
Proof.
  induction l as [| a rest IH]; intros [| n] e H; simpl in H.
  - discriminate.
  - discriminate.
  - inversion H; subst e. reflexivity.
  - simpl. f_equal. exact (IH n e H).
Qed.

Lemma nat_lt_sub_neq_0 : forall x y, x < y -> y - x <> 0.
Proof.
  induction x as [| x IH]; intros [| y] Hxy; simpl in *.
  - inversion Hxy.
  - discriminate.
  - inversion Hxy.
  - apply IH. apply le_S_n. exact Hxy.
Qed.

Definition LogMatchingProperty (logs : CoordId -> RaftLog) : Prop :=
  forall c1 c2 idx e1 e2,
    log_at (logs c1) idx = Some e1 ->
    log_at (logs c2) idx = Some e2 ->
    e1.(le_term) = e2.(le_term) ->
    forall j, j <= idx -> log_at (logs c1) j = log_at (logs c2) j.

Definition AckRecord : Type := (Term * CoordId * LogIndex * LogEntry)%type.

Record RaftState := mkRaftState {
  rs_members : list CoordId;
  rs_votes : list VoteRecord;
  rs_leaders : list LeaderGrant;
  rs_logs : CoordId -> RaftLog;
  rs_cur_term : CoordId -> Term;
  rs_acks : list AckRecord;
  rs_term_init : Term -> option (CoordId * list CoordId * RaftLog);
  rs_committed : list (LogIndex * LogEntry);
}.

Definition raft_init (members : list CoordId) : RaftState :=
  mkRaftState members nil nil (fun _ => nil) (fun _ => 0) nil (fun _ => None) nil.

Definition update_log
    (logs : CoordId -> RaftLog) (c : CoordId) (l : RaftLog) : CoordId -> RaftLog :=
  fun c' => if Nat.eqb c c' then l else logs c'.

Definition update_term
    (terms : CoordId -> Term) (c : CoordId) (t : Term) : CoordId -> Term :=
  fun c' => if Nat.eqb c c' then t else terms c'.

Definition set_term_init_if_none
    (ti : Term -> option (CoordId * list CoordId * RaftLog))
    (t : Term) (l : CoordId) (q : list CoordId) (log : RaftLog)
    : Term -> option (CoordId * list CoordId * RaftLog) :=
  fun t' =>
    if Nat.eqb t t' then
      match ti t' with
      | Some v => Some v
      | None => Some (l, q, log)
      end
    else ti t'.

Lemma update_log_eq : forall logs c l, update_log logs c l c = l.
Proof. intros logs c l. unfold update_log. rewrite nat_eqb_refl. reflexivity. Qed.

Lemma update_log_neq : forall logs c c' l, c <> c' -> update_log logs c l c' = logs c'.
Proof.
  intros logs c c' l Hneq. unfold update_log.
  destruct (Nat.eqb c c') eqn:E; [apply nat_eqb_eq in E; contradiction | reflexivity].
Qed.

Lemma update_term_eq : forall terms c t, update_term terms c t c = t.
Proof. intros terms c t. unfold update_term. rewrite nat_eqb_refl. reflexivity. Qed.

Lemma update_term_neq : forall terms c c' t, c <> c' -> update_term terms c t c' = terms c'.
Proof.
  intros terms c c' t Hneq. unfold update_term.
  destruct (Nat.eqb c c') eqn:E; [apply nat_eqb_eq in E; contradiction | reflexivity].
Qed.

(** Small-step Raft consensus transitions capturing:
    - election term advance ([RStep_StartElection]),
    - single-vote-per-term voting with Section 5.4.1 [log_up_to_date]
      ([RStep_Vote]),
    - quorum leader election WITHOUT any baked-in uniqueness guard
      ([RStep_Elect]),
    - leader append-only log extension ([RStep_LeaderAppend]),
    - [AppendEntries] replication guarded by [(prev_idx, prev_term)] matching
      and Figure 2 Rule 3 conflict-only overwrite ([RStep_AppendEntriesZero],
      [RStep_AppendEntriesMatch], [RStep_AppendEntriesAck]), and
    - Section 5.4.2 current-term quorum commit ([RStep_Commit]). *)
Inductive RaftStep : RaftState -> RaftState -> Prop :=
| RStep_StartElection : forall st cand t,
    st.(rs_cur_term) cand < t ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         st.(rs_leaders)
         st.(rs_logs)
         (update_term st.(rs_cur_term) cand t)
         st.(rs_acks)
         st.(rs_term_init)
         st.(rs_committed))
| RStep_Vote : forall st v t cand,
    st.(rs_cur_term) cand = t ->
    st.(rs_cur_term) v <= t ->
    (forall c', In (v, t, c') st.(rs_votes) -> c' = cand) ->
    log_up_to_date (st.(rs_logs) cand) (st.(rs_logs) v) ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         ((v, t, cand) :: st.(rs_votes))
         st.(rs_leaders)
         st.(rs_logs)
         (update_term st.(rs_cur_term) v t)
         st.(rs_acks)
         st.(rs_term_init)
         st.(rs_committed))
| RStep_Elect : forall st t l q,
    ValidLeaderGrant st.(rs_members) st.(rs_votes) (t, l, q) ->
    st.(rs_cur_term) l = t ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         ((t, l, q) :: st.(rs_leaders))
         st.(rs_logs)
         st.(rs_cur_term)
         st.(rs_acks)
         (set_term_init_if_none st.(rs_term_init) t l q (st.(rs_logs) l))
         st.(rs_committed))
| RStep_LeaderAppend : forall st t l q cmd,
    In (t, l, q) st.(rs_leaders) ->
    st.(rs_cur_term) l = t ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         st.(rs_leaders)
         (update_log st.(rs_logs) l (st.(rs_logs) l ++ [mkLogEntry t cmd]))
         st.(rs_cur_term)
         ((t, l, length (st.(rs_logs) l), mkLogEntry t cmd) :: st.(rs_acks))
         st.(rs_term_init)
         st.(rs_committed))
| RStep_AppendEntriesZero : forall st t_src src q dst e0,
    In (t_src, src, q) st.(rs_leaders) ->
    st.(rs_cur_term) src = t_src ->
    dst <> src ->
    st.(rs_cur_term) dst <= t_src ->
    log_at (st.(rs_logs) src) 0 = Some e0 ->
    match log_at (st.(rs_logs) dst) 0 with
    | None => True
    | Some e_old => e_old.(le_term) <> e0.(le_term)
    end ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         st.(rs_leaders)
         (update_log st.(rs_logs) dst [e0])
         (update_term st.(rs_cur_term) dst t_src)
         ((t_src, dst, 0, e0) :: st.(rs_acks))
         st.(rs_term_init)
         st.(rs_committed))
| RStep_AppendEntriesMatch : forall st t_src src q dst prev_idx e_dst e_src e_new,
    In (t_src, src, q) st.(rs_leaders) ->
    st.(rs_cur_term) src = t_src ->
    dst <> src ->
    st.(rs_cur_term) dst <= t_src ->
    log_at (st.(rs_logs) dst) prev_idx = Some e_dst ->
    log_at (st.(rs_logs) src) prev_idx = Some e_src ->
    e_dst.(le_term) = e_src.(le_term) ->
    log_at (st.(rs_logs) src) (S prev_idx) = Some e_new ->
    match log_at (st.(rs_logs) dst) (S prev_idx) with
    | None => True
    | Some e_old => e_old.(le_term) <> e_new.(le_term)
    end ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         st.(rs_leaders)
         (update_log st.(rs_logs) dst
           (take_log (S prev_idx) (st.(rs_logs) dst) ++ [e_new]))
         (update_term st.(rs_cur_term) dst t_src)
         ((t_src, dst, S prev_idx, e_new) :: st.(rs_acks))
         st.(rs_term_init)
         st.(rs_committed))
| RStep_AppendEntriesAck : forall st t_src src q dst idx e,
    In (t_src, src, q) st.(rs_leaders) ->
    st.(rs_cur_term) src = t_src ->
    st.(rs_cur_term) dst <= t_src ->
    log_at (st.(rs_logs) src) idx = Some e ->
    log_at (st.(rs_logs) dst) idx = Some e ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         st.(rs_leaders)
         st.(rs_logs)
         (update_term st.(rs_cur_term) dst t_src)
         ((t_src, dst, idx, e) :: st.(rs_acks))
         st.(rs_term_init)
         st.(rs_committed))
| RStep_Commit : forall st t l q_l q_c top_idx e_top idx e,
    In (t, l, q_l) st.(rs_leaders) ->
    st.(rs_cur_term) l = t ->
    Quorum st.(rs_members) q_c ->
    (forall c, In c q_c -> In (t, c, top_idx, e_top) st.(rs_acks)) ->
    e_top.(le_term) = t ->
    idx <= top_idx ->
    log_at (st.(rs_logs) l) idx = Some e ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         st.(rs_leaders)
         st.(rs_logs)
         st.(rs_cur_term)
         st.(rs_acks)
         st.(rs_term_init)
         ((idx, e) :: st.(rs_committed))).

Inductive RaftSteps : RaftState -> RaftState -> Prop :=
| RSteps_Refl : forall st, RaftSteps st st
| RSteps_Trans : forall st1 st2 st3,
    RaftStep st1 st2 -> RaftSteps st2 st3 -> RaftSteps st1 st3.

(** ** 5. Inductive Raft Invariant & Leader Completeness *)

Definition TermHasEntry (st : RaftState) (t : Term) (idx : LogIndex) (e : LogEntry) : Prop :=
  forall l q_e init_log,
    st.(rs_term_init) t = Some (l, q_e, init_log) ->
    log_at init_log idx = Some e.

Definition QuorumAcked (st : RaftState) (t_c : Term) (top_idx : LogIndex) (e_top : LogEntry) : Prop :=
  e_top.(le_term) = t_c /\
  exists q_c,
    Quorum st.(rs_members) q_c /\
    forall c, In c q_c -> In (t_c, c, top_idx, e_top) st.(rs_acks).

Record RaftInv (st : RaftState) : Prop := {
  ri_members_nodup : NoDup st.(rs_members);
  ri_single_vote : SingleVotePerTerm st.(rs_votes);
  ri_valid_leaders :
    forall g, In g st.(rs_leaders) -> ValidLeaderGrant st.(rs_members) st.(rs_votes) g;
  ri_leader_term_bound :
    forall t l q, In (t, l, q) st.(rs_leaders) -> t <= st.(rs_cur_term) l;
  ri_vote_term_bound :
    forall v t cand,
      In (v, t, cand) st.(rs_votes) ->
      t <= st.(rs_cur_term) v /\ t <= st.(rs_cur_term) cand;
  ri_log_terms_mono :
    forall c j k ej ek,
      j <= k ->
      log_at (st.(rs_logs) c) j = Some ej ->
      log_at (st.(rs_logs) c) k = Some ek ->
      ej.(le_term) <= ek.(le_term);
  ri_log_term_le_cur :
    forall c idx e,
      log_at (st.(rs_logs) c) idx = Some e ->
      e.(le_term) <= st.(rs_cur_term) c;
  ri_entry_from_leader :
    forall c idx e,
      log_at (st.(rs_logs) c) idx = Some e ->
      exists l q, In (e.(le_term), l, q) st.(rs_leaders);
  ri_leader_owns_term :
    forall t l q,
      In (t, l, q) st.(rs_leaders) ->
      st.(rs_cur_term) l = t ->
      forall c idx e,
        log_at (st.(rs_logs) c) idx = Some e ->
        e.(le_term) = t ->
        idx < length (st.(rs_logs) l) /\ log_at (st.(rs_logs) l) idx = Some e;
  ri_log_matching :
    LogMatchingProperty st.(rs_logs);
  ri_term_init_leader :
    forall t l q_e init_log,
      st.(rs_term_init) t = Some (l, q_e, init_log) ->
      In (t, l, q_e) st.(rs_leaders) /\
      (forall j e, log_at init_log j = Some e -> e.(le_term) < t) /\
      (st.(rs_cur_term) l = t ->
       forall j e, log_at init_log j = Some e -> log_at (st.(rs_logs) l) j = Some e) /\
      (forall v t_c top_idx e_top,
         In v q_e ->
         In (t_c, v, top_idx, e_top) st.(rs_acks) ->
         e_top.(le_term) = t_c ->
         t_c < t ->
         (forall t', t_c < t' -> t' < t -> TermHasEntry st t' top_idx e_top) ->
         log_at init_log top_idx = Some e_top);
  ri_leader_has_term_init :
    forall t l q,
      In (t, l, q) st.(rs_leaders) ->
      exists q_e init_log, st.(rs_term_init) t = Some (l, q_e, init_log);
  ri_entry_extends_term_init :
    forall c k ek l q_e init_log,
      log_at (st.(rs_logs) c) k = Some ek ->
      st.(rs_term_init) ek.(le_term) = Some (l, q_e, init_log) ->
      forall j e, log_at init_log j = Some e -> log_at (st.(rs_logs) c) j = Some e;
  ri_ack_meta :
    forall t c idx e,
      In (t, c, idx, e) st.(rs_acks) ->
      e.(le_term) <= t /\
      t <= st.(rs_cur_term) c /\
      (exists l q, In (t, l, q) st.(rs_leaders)) /\
      (forall l q,
         In (t, l, q) st.(rs_leaders) ->
         st.(rs_cur_term) l = t ->
         log_at (st.(rs_logs) l) idx = Some e);
  ri_ack_matches_term :
    forall t c idx e,
      In (t, c, idx, e) st.(rs_acks) ->
      e.(le_term) = t ->
      forall c' k ek,
        log_at (st.(rs_logs) c') k = Some ek ->
        ek.(le_term) = t ->
        idx <= k ->
        log_at (st.(rs_logs) c') idx = Some e;
  ri_ack_log :
    forall t_c v top_idx e_top,
      In (t_c, v, top_idx, e_top) st.(rs_acks) ->
      e_top.(le_term) = t_c ->
      (forall t', t_c < t' -> t' <= st.(rs_cur_term) v -> TermHasEntry st t' top_idx e_top) ->
      log_at (st.(rs_logs) v) top_idx = Some e_top;
  ri_vote_up_to_date :
    forall v t cand t_c top_idx e_top,
      In (v, t, cand) st.(rs_votes) ->
      st.(rs_term_init) t = None ->
      st.(rs_cur_term) cand = t ->
      In (t_c, v, top_idx, e_top) st.(rs_acks) ->
      e_top.(le_term) = t_c ->
      t_c < t ->
      (forall t', t_c < t' -> t' < t -> TermHasEntry st t' top_idx e_top) ->
      t_c < last_term (st.(rs_logs) cand) \/
      (t_c = last_term (st.(rs_logs) cand) /\ S top_idx <= length (st.(rs_logs) cand));
  ri_committed_witness :
    forall idx e,
      In (idx, e) st.(rs_committed) ->
      exists t_c q_c top_idx e_top,
        idx <= top_idx /\
        e_top.(le_term) = t_c /\
        Quorum st.(rs_members) q_c /\
        (forall c, In c q_c -> In (t_c, c, top_idx, e_top) st.(rs_acks)) /\
        (forall c, In c q_c -> log_at (st.(rs_logs) c) idx = Some e);
}.

Lemma RaftInv_single_leader :
  forall st, RaftInv st -> SingleLeaderPerTerm st.(rs_leaders).
Proof.
  intros st Hinv t l1 q1 l2 q2 Hin1 Hin2.
  exact (raft_election_safety st.(rs_members) st.(rs_votes) t l1 q1 l2 q2
           (ri_members_nodup _ Hinv)
           (ri_single_vote _ Hinv)
           (ri_valid_leaders _ Hinv _ Hin1)
           (ri_valid_leaders _ Hinv _ Hin2)).
Qed.

(** Core Leader Completeness Lemma (strong induction on term [t'] using
    [quorum_intersection] + [ri_term_init_leader]):
    Whenever an entry [(top_idx, e_top)] of term [t_c] has been ACKed by a
    quorum in term [t_c], EVERY leader elected in any term [t' > t_c] contains
    [(top_idx, e_top)] in its initial log [init_log]. *)
Lemma term_init_has_quorum_acked :
  forall st t_c top_idx e_top,
    RaftInv st ->
    QuorumAcked st t_c top_idx e_top ->
    forall t', t_c < t' -> TermHasEntry st t' top_idx e_top.
Proof.
  intros st t_c top_idx e_top Hinv [Het [q_c [Hq_c Hacks]]].
  intro t'.
  induction t' as [t' IH] using strong_ind_nat.
  intros Hlt l' q_e init_log Hti.
  destruct (ri_term_init_leader _ Hinv t' l' q_e init_log Hti) as [Hin_l [_ [_ Hcomp]]].
  destruct (ri_valid_leaders _ Hinv _ Hin_l) as [Hq_e _].
  destruct (quorum_intersection st.(rs_members) q_e q_c (ri_members_nodup _ Hinv) Hq_e Hq_c)
    as [v [Hv_e Hv_c]].
  apply (Hcomp v t_c top_idx e_top Hv_e (Hacks v Hv_c) Het Hlt).
  intros t0 H1 H2.
  exact (IH t0 H2 H1).
Qed.

Lemma quorum_acked_present_on_quorum :
  forall st t_c top_idx e_top q_c,
    RaftInv st ->
    e_top.(le_term) = t_c ->
    Quorum st.(rs_members) q_c ->
    (forall c, In c q_c -> In (t_c, c, top_idx, e_top) st.(rs_acks)) ->
    forall c, In c q_c -> log_at (st.(rs_logs) c) top_idx = Some e_top.
Proof.
  intros st t_c top_idx e_top q_c Hinv Het Hq_c Hacks c Hc.
  apply (ri_ack_log _ Hinv t_c c top_idx e_top (Hacks c Hc) Het).
  intros t' Hlt _.
  apply (term_init_has_quorum_acked st t_c top_idx e_top Hinv); [| exact Hlt].
  split; [exact Het | exists q_c; split; [exact Hq_c | exact Hacks]].
Qed.

Lemma raft_init_inv :
  forall members, NoDup members -> RaftInv (raft_init members).
Proof.
  intros members Hnd.
  constructor; simpl;
    try exact Hnd;
    try (unfold SingleVotePerTerm; intros; contradiction);
    try (unfold LogMatchingProperty; intros c1 c2 idx e1 e2 H; destruct idx; discriminate);
    try (intros; contradiction);
    try (intros; discriminate).
Qed.

Lemma log_matching_update_prefix :
  forall logs src dst n,
    LogMatchingProperty logs ->
    LogMatchingProperty (update_log logs dst (take_log n (logs src))).
Proof.
  intros logs src dst n Hlm c1 c2 idx e1 e2 H1 H2 Hterm j Hji.
  destruct (nat_eq_dec dst c1) as [Hc1 | Hc1];
  destruct (nat_eq_dec dst c2) as [Hc2 | Hc2].
  - subst c1 c2. reflexivity.
  - subst c1.
    rewrite update_log_eq in H1 |- *.
    rewrite (update_log_neq _ _ _ _ Hc2) in H2 |- *.
    destruct (nat_le_lt_dec n idx) as [Hge | Hlt].
    + rewrite (log_at_take_ge n (logs src) idx Hge) in H1. discriminate.
    + rewrite (log_at_take_lt n (logs src) idx Hlt) in H1.
      assert (Hjlt : j < n) by (exact (nat_le_lt_trans j idx n Hji Hlt)).
      rewrite (log_at_take_lt n (logs src) j Hjlt).
      exact (Hlm src c2 idx e1 e2 H1 H2 Hterm j Hji).
  - subst c2.
    rewrite (update_log_neq _ _ _ _ Hc1) in H1 |- *.
    rewrite update_log_eq in H2 |- *.
    destruct (nat_le_lt_dec n idx) as [Hge | Hlt].
    + rewrite (log_at_take_ge n (logs src) idx Hge) in H2. discriminate.
    + rewrite (log_at_take_lt n (logs src) idx Hlt) in H2.
      assert (Hjlt : j < n) by (exact (nat_le_lt_trans j idx n Hji Hlt)).
      rewrite (log_at_take_lt n (logs src) j Hjlt).
      exact (Hlm c1 src idx e1 e2 H1 H2 Hterm j Hji).
  - rewrite (update_log_neq _ _ _ _ Hc1) in H1 |- *.
    rewrite (update_log_neq _ _ _ _ Hc2) in H2 |- *.
    exact (Hlm c1 c2 idx e1 e2 H1 H2 Hterm j Hji).
Qed.

(** Shared helper for Raft Figure 2 Rule 3: if both [src] and [dst] hold
    [Some e_top] at [top_idx], and we are overwriting [dst] at index [m - 1]
    only when [dst] has no entry or a conflicting term at [m - 1], then
    [top_idx < m] and EVERY entry at [j <= top_idx] is preserved verbatim! *)
Lemma append_entries_preserves_matching_prefix :
  forall logs src dst m top_idx e_top e_new,
    LogMatchingProperty logs ->
    log_at (logs src) top_idx = Some e_top ->
    log_at (logs dst) top_idx = Some e_top ->
    log_at (logs src) m = Some e_new ->
    match log_at (logs dst) m with
    | None => True
    | Some e_old => e_old.(le_term) <> e_new.(le_term)
    end ->
    top_idx < m /\
    forall j, j <= top_idx ->
      log_at (take_log (S m) (logs src)) j = log_at (logs dst) j.
Proof.
  intros logs src dst m top_idx e_top e_new Hlm Hsrc_top Hdst_top Hsrc_m Hguard.
  assert (Hlt : top_idx < m).
  {
    destruct (nat_le_lt_dec m top_idx) as [Hle | Hlt]; [| exact Hlt].
    exfalso.
    pose proof (Hlm src dst top_idx e_top e_top Hsrc_top Hdst_top eq_refl m Hle) as Hagree.
    rewrite Hsrc_m in Hagree.
    rewrite <- Hagree in Hguard.
    exact (Hguard eq_refl).
  }
  split; [exact Hlt |].
  intros j Hjt.
  assert (Hjm : j < S m) by (apply le_S; exact (nat_le_lt_trans j top_idx m Hjt Hlt)).
  rewrite (log_at_take_lt (S m) (logs src) j Hjm).
  exact (Hlm src dst top_idx e_top e_top Hsrc_top Hdst_top eq_refl j Hjt).
Qed.

(** Shared helper for preserving [RaftInv] across both [RStep_AppendEntriesZero]
    and [RStep_AppendEntriesMatch] (unified at target index [m], writing
    [take_log (S m) (logs src)] to [dst] and adding [(t_src, dst, m, e_new)]). *)
Lemma raft_step_inv_append_entries :
  forall st1 t_src src q dst m e_new,
    RaftInv st1 ->
    In (t_src, src, q) st1.(rs_leaders) ->
    st1.(rs_cur_term) src = t_src ->
    dst <> src ->
    st1.(rs_cur_term) dst <= t_src ->
    log_at (st1.(rs_logs) src) m = Some e_new ->
    match log_at (st1.(rs_logs) dst) m with
    | None => True
    | Some e_old => e_old.(le_term) <> e_new.(le_term)
    end ->
    RaftInv
      (mkRaftState
         st1.(rs_members)
         st1.(rs_votes)
         st1.(rs_leaders)
         (update_log st1.(rs_logs) dst (take_log (S m) (st1.(rs_logs) src)))
         (update_term st1.(rs_cur_term) dst t_src)
         ((t_src, dst, m, e_new) :: st1.(rs_acks))
         st1.(rs_term_init)
         st1.(rs_committed)).
Proof.
  intros st1 t_src src q dst m e_new Hinv Hin_src Hcur_src Hneq_ds Hcur_dst Hsrc_m Hguard.
  pose proof (RaftInv_single_leader st1 Hinv) as Hsl.
  assert (Hsrc_le : e_new.(le_term) <= t_src).
  { rewrite <- Hcur_src. exact (ri_log_term_le_cur _ Hinv src m e_new Hsrc_m). }
  constructor; cbn [rs_members rs_votes rs_leaders rs_logs rs_cur_term rs_acks rs_term_init rs_committed].
  - exact (ri_members_nodup _ Hinv).
  - exact (ri_single_vote _ Hinv).
  - exact (ri_valid_leaders _ Hinv).
  - intros t0 l0 q0 Hin0.
    destruct (nat_eq_dec dst l0) as [-> | Hneq].
    + rewrite update_term_eq.
      exact (nat_le_trans _ _ _ (ri_leader_term_bound _ Hinv t0 l0 q0 Hin0) Hcur_dst).
    + rewrite (update_term_neq _ _ _ _ Hneq).
      exact (ri_leader_term_bound _ Hinv t0 l0 q0 Hin0).
  - intros v0 t0 cand0 Hvo.
    destruct (ri_vote_term_bound _ Hinv v0 t0 cand0 Hvo) as [Hv Hc].
    split.
    + destruct (nat_eq_dec dst v0) as [-> | Hneq].
      * rewrite update_term_eq. exact (nat_le_trans _ _ _ Hv Hcur_dst).
      * rewrite (update_term_neq _ _ _ _ Hneq). exact Hv.
    + destruct (nat_eq_dec dst cand0) as [-> | Hneq].
      * rewrite update_term_eq. exact (nat_le_trans _ _ _ Hc Hcur_dst).
      * rewrite (update_term_neq _ _ _ _ Hneq). exact Hc.
  - (* ri_log_terms_mono *)
    intros c j k ej ek Hjk Hj Hk.
    destruct (nat_eq_dec dst c) as [<- | Hneq].
    + rewrite update_log_eq in Hj, Hk.
      destruct (nat_le_lt_dec (S m) j) as [Hge | Hltj];
        [rewrite (log_at_take_ge _ _ _ Hge) in Hj; discriminate |].
      destruct (nat_le_lt_dec (S m) k) as [Hge | Hltk];
        [rewrite (log_at_take_ge _ _ _ Hge) in Hk; discriminate |].
      rewrite (log_at_take_lt _ _ _ Hltj) in Hj.
      rewrite (log_at_take_lt _ _ _ Hltk) in Hk.
      exact (ri_log_terms_mono _ Hinv src j k ej ek Hjk Hj Hk).
    + rewrite (update_log_neq _ _ _ _ Hneq) in Hj, Hk.
      exact (ri_log_terms_mono _ Hinv c j k ej ek Hjk Hj Hk).
  - (* ri_log_term_le_cur *)
    intros c idx e Hlog.
    destruct (nat_eq_dec dst c) as [<- | Hneq].
    + rewrite update_log_eq in Hlog. rewrite update_term_eq.
      destruct (nat_le_lt_dec (S m) idx) as [Hge | Hlt];
        [rewrite (log_at_take_ge _ _ _ Hge) in Hlog; discriminate |].
      rewrite (log_at_take_lt _ _ _ Hlt) in Hlog.
      rewrite <- Hcur_src.
      exact (ri_log_term_le_cur _ Hinv src idx e Hlog).
    + rewrite (update_log_neq _ _ _ _ Hneq) in Hlog.
      rewrite (update_term_neq _ _ _ _ Hneq).
      exact (ri_log_term_le_cur _ Hinv c idx e Hlog).
  - (* ri_entry_from_leader *)
    intros c idx e Hlog.
    destruct (nat_eq_dec dst c) as [<- | Hneq].
    + rewrite update_log_eq in Hlog.
      destruct (nat_le_lt_dec (S m) idx) as [Hge | Hlt];
        [rewrite (log_at_take_ge _ _ _ Hge) in Hlog; discriminate |].
      rewrite (log_at_take_lt _ _ _ Hlt) in Hlog.
      exact (ri_entry_from_leader _ Hinv src idx e Hlog).
    + rewrite (update_log_neq _ _ _ _ Hneq) in Hlog.
      exact (ri_entry_from_leader _ Hinv c idx e Hlog).
  - (* ri_leader_owns_term *)
    intros t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm.
    destruct (nat_eq_dec dst l0) as [-> | Hneq_dl].
    + rewrite update_term_eq in Hcur0. subst t0.
      exfalso. apply Hneq_ds. exact (Hsl t_src l0 q0 src q Hin0 Hin_src).
    + rewrite (update_term_neq _ _ _ _ Hneq_dl) in Hcur0.
      rewrite (update_log_neq _ _ _ _ Hneq_dl).
      destruct (nat_eq_dec dst c) as [<- | Hneq_dc].
      * rewrite update_log_eq in Hlog.
        destruct (nat_le_lt_dec (S m) idx) as [Hge | Hlt];
          [rewrite (log_at_take_ge _ _ _ Hge) in Hlog; discriminate |].
        rewrite (log_at_take_lt _ _ _ Hlt) in Hlog.
        exact (ri_leader_owns_term _ Hinv t0 l0 q0 Hin0 Hcur0 src idx e Hlog Hterm).
      * rewrite (update_log_neq _ _ _ _ Hneq_dc) in Hlog.
        exact (ri_leader_owns_term _ Hinv t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm).
  - (* ri_log_matching *)
    exact (log_matching_update_prefix (rs_logs st1) src dst (S m) (ri_log_matching _ Hinv)).
  - (* ri_term_init_leader *)
    intros t0 l0 q_e init_log Hti.
    destruct (ri_term_init_leader _ Hinv t0 l0 q_e init_log Hti) as [Hin0 [Hlt0 [Hpref0 Hcomp0]]].
    split; [exact Hin0 |].
    split; [exact Hlt0 |].
    split.
    + intro Hcur0.
      destruct (nat_eq_dec dst l0) as [-> | Hneq_dl].
      * rewrite update_term_eq in Hcur0. subst t0.
        exfalso. apply Hneq_ds. exact (Hsl t_src l0 q_e src q Hin0 Hin_src).
      * rewrite (update_term_neq _ _ _ _ Hneq_dl) in Hcur0.
        rewrite (update_log_neq _ _ _ _ Hneq_dl).
        exact (Hpref0 Hcur0).
    + intros v t_c top_idx e_top Hv [Heq | Hack] Het Hlt_t Hprev.
      * clear Het. inversion Heq; subst t_c v top_idx e_top.
        exfalso.
        destruct (ri_valid_leaders _ Hinv _ Hin0) as [_ Hv_votes].
        destruct (ri_vote_term_bound _ Hinv dst t0 l0 (Hv_votes dst Hv)) as [Ht0_le _].
        exact (nat_lt_not_le _ _ Hlt_t (nat_le_trans _ _ _ Ht0_le Hcur_dst)).
      * exact (Hcomp0 v t_c top_idx e_top Hv Hack Het Hlt_t Hprev).
  - (* ri_leader_has_term_init *)
    exact (ri_leader_has_term_init _ Hinv).
  - (* ri_entry_extends_term_init *)
    intros c k ek l0 q_e init_log Hlog Hti j e Hj.
    destruct (nat_eq_dec dst c) as [<- | Hneq].
    + rewrite update_log_eq in Hlog |- *.
      destruct (nat_le_lt_dec (S m) k) as [Hge | Hltk];
        [rewrite (log_at_take_ge _ _ _ Hge) in Hlog; discriminate |].
      rewrite (log_at_take_lt _ _ _ Hltk) in Hlog.
      pose proof (ri_entry_extends_term_init _ Hinv src k ek l0 q_e init_log Hlog Hti j e Hj) as Hsrc_j.
      destruct (ri_term_init_leader _ Hinv _ l0 q_e init_log Hti) as [_ [Hinit_lt _]].
      pose proof (Hinit_lt j e Hj) as Helt.
      assert (Hjk : j < k).
      {
        destruct (nat_le_lt_dec k j) as [Hkj | Hlt]; [| exact Hlt].
        exfalso.
        pose proof (ri_log_terms_mono _ Hinv src k j ek e Hkj Hlog Hsrc_j) as Hmono.
        exact (nat_lt_not_le _ _ Helt Hmono).
      }
      rewrite (log_at_take_lt _ _ _ (nat_lt_trans j k (S m) Hjk Hltk)).
      exact Hsrc_j.
    + rewrite (update_log_neq _ _ _ _ Hneq) in Hlog |- *.
      exact (ri_entry_extends_term_init _ Hinv c k ek l0 q_e init_log Hlog Hti j e Hj).
  - (* ri_ack_meta *)
    intros t0 c0 idx0 e0 [Heq | Hack].
    + inversion Heq; subst t0 c0 idx0 e0.
      split; [exact Hsrc_le |].
      split; [rewrite update_term_eq; apply nat_le_refl |].
      split; [exists src, q; exact Hin_src |].
      intros l0 q0 Hin0 Hcur0.
      assert (Hl_eq : l0 = src) by exact (Hsl t_src l0 q0 src q Hin0 Hin_src).
      subst l0.
      rewrite (update_log_neq _ _ _ _ Hneq_ds).
      exact Hsrc_m.
    + destruct (ri_ack_meta _ Hinv t0 c0 idx0 e0 Hack) as [H1 [H2 [H3 H4]]].
      split; [exact H1 |].
      split.
      * destruct (nat_eq_dec dst c0) as [-> | Hneq].
        -- rewrite update_term_eq. exact (nat_le_trans _ _ _ H2 Hcur_dst).
        -- rewrite (update_term_neq _ _ _ _ Hneq). exact H2.
      * split; [exact H3 |].
        intros l0 q0 Hin0 Hcur0.
        destruct (nat_eq_dec dst l0) as [-> | Hneq_dl].
        -- rewrite update_term_eq in Hcur0. subst t0.
           exfalso. apply Hneq_ds. exact (Hsl t_src l0 q0 src q Hin0 Hin_src).
        -- rewrite (update_term_neq _ _ _ _ Hneq_dl) in Hcur0.
           rewrite (update_log_neq _ _ _ _ Hneq_dl).
           exact (H4 l0 q0 Hin0 Hcur0).
  - (* ri_ack_matches_term *)
    intros t0 c0 idx0 e0 [Heq | Hack] Het c' k ek Hlog Hek Hidx_k.
    + inversion Heq; subst c0 idx0 e0; rewrite <- H0 in Hek.
      destruct (nat_eq_dec dst c') as [<- | Hneq].
      * rewrite update_log_eq in Hlog |- *.
        destruct (nat_le_lt_dec (S m) k) as [Hge | Hltk];
          [rewrite (log_at_take_ge _ _ _ Hge) in Hlog; discriminate |].
        rewrite (log_at_take_lt _ _ _ Hltk) in Hlog.
        rewrite (log_at_take_lt _ _ _ (nat_le_lt_trans _ _ _ Hidx_k Hltk)).
        destruct (ri_leader_owns_term _ Hinv t_src src q Hin_src Hcur_src src k ek Hlog Hek) as [_ Hsrc_k].
        exact Hsrc_m.
      * rewrite (update_log_neq _ _ _ _ Hneq) in Hlog |- *.
        destruct (ri_leader_owns_term _ Hinv t_src src q Hin_src Hcur_src c' k ek Hlog Hek) as [_ Hsrc_k].
        rewrite <- Hsrc_m.
        exact (ri_log_matching _ Hinv c' src k ek ek Hlog Hsrc_k eq_refl m Hidx_k).
    + destruct (nat_eq_dec dst c') as [<- | Hneq].
      * rewrite update_log_eq in Hlog |- *.
        destruct (nat_le_lt_dec (S m) k) as [Hge | Hltk];
          [rewrite (log_at_take_ge _ _ _ Hge) in Hlog; discriminate |].
        rewrite (log_at_take_lt _ _ _ Hltk) in Hlog.
        rewrite (log_at_take_lt _ _ _ (nat_le_lt_trans _ _ _ Hidx_k Hltk)).
        exact (ri_ack_matches_term _ Hinv t0 c0 idx0 e0 Hack Het src k ek Hlog Hek Hidx_k).
      * rewrite (update_log_neq _ _ _ _ Hneq) in Hlog |- *.
        exact (ri_ack_matches_term _ Hinv t0 c0 idx0 e0 Hack Het c' k ek Hlog Hek Hidx_k).
  - (* ri_ack_log *)
    intros t_c v top_idx e_top [Heq | Hack] Het Hprev.
    + inversion Heq; subst t_c v top_idx e_top.
      rewrite update_log_eq.
      rewrite (log_at_take_lt (S m) _ m (nat_le_refl (S m))).
      exact Hsrc_m.
    + destruct (nat_eq_dec dst v) as [<- | Hneq].
      * rewrite update_term_eq in Hprev.
        rewrite update_log_eq.
        assert (Hdst_old : log_at (rs_logs st1 dst) top_idx = Some e_top).
        {
          apply (ri_ack_log _ Hinv t_c dst top_idx e_top Hack Het).
          intros t' H1 H2.
          exact (Hprev t' H1 (nat_le_trans _ _ _ H2 Hcur_dst)).
        }
        assert (Hsrc_top : log_at (rs_logs st1 src) top_idx = Some e_top).
        {
          destruct (ri_ack_meta _ Hinv t_c dst top_idx e_top Hack) as [_ [Htc_le [_ Hmeta_l]]].
          pose proof (nat_le_trans _ _ _ Htc_le Hcur_dst) as Htc_src.
          destruct (nat_lt_trichotomy t_c t_src) as [Hlt | [Heq | Hgt]].
          - destruct (ri_leader_has_term_init _ Hinv t_src src q Hin_src) as [q_e [init_log Hti]].
            pose proof (Hprev t_src Hlt (nat_le_refl t_src) src q_e init_log Hti) as Hin_init.
            destruct (ri_term_init_leader _ Hinv t_src src q_e init_log Hti) as [_ [_ [Hpref _]]].
            exact (Hpref Hcur_src top_idx e_top Hin_init).
          - rewrite Heq in Hmeta_l. exact (Hmeta_l src q Hin_src Hcur_src).
          - exfalso. exact (nat_lt_not_le _ _ Hgt Htc_src).
        }
        destruct (append_entries_preserves_matching_prefix
                    st1.(rs_logs) src dst m top_idx e_top e_new
                    (ri_log_matching _ Hinv) Hsrc_top Hdst_old Hsrc_m Hguard)
          as [_ Hpres].
        rewrite (Hpres top_idx (nat_le_refl top_idx)). exact Hdst_old.
      * rewrite (update_term_neq _ _ _ _ Hneq) in Hprev.
        rewrite (update_log_neq _ _ _ _ Hneq).
        exact (ri_ack_log _ Hinv t_c v top_idx e_top Hack Het Hprev).
  - (* ri_vote_up_to_date *)
    intros v t cand t_c top_idx e_top Hvote Hti_none Hcur_cand [Heq | Hack] Het Hlt_t Hprev.
    + clear Het. inversion Heq; subst t_c v top_idx e_top.
      exfalso.
      destruct (ri_vote_term_bound _ Hinv dst t cand Hvote) as [Ht_le _].
      exact (nat_lt_not_le _ _ Hlt_t (nat_le_trans _ _ _ Ht_le Hcur_dst)).
    + destruct (nat_eq_dec dst cand) as [-> | Hneq].
      * rewrite update_term_eq in Hcur_cand. subst t.
        exfalso.
        destruct (ri_leader_has_term_init _ Hinv t_src src q Hin_src) as [q_e [init_log Hti]].
        rewrite Hti in Hti_none. discriminate.
      * rewrite (update_term_neq _ _ _ _ Hneq) in Hcur_cand.
        rewrite (update_log_neq _ _ _ _ Hneq).
        exact (ri_vote_up_to_date _ Hinv v t cand t_c top_idx e_top Hvote Hti_none Hcur_cand Hack Het Hlt_t Hprev).
  - (* ri_committed_witness *)
    intros idx e Hcom.
    destruct (ri_committed_witness _ Hinv idx e Hcom) as [t_c [q_c [top_idx [e_top [Hle [Het [Hq_c [Hacks Hlogs]]]]]]]].
    exists t_c, q_c, top_idx, e_top.
    split; [exact Hle |].
    split; [exact Het |].
    split; [exact Hq_c |].
    split; [intros c Hc; right; exact (Hacks c Hc) |].
    intros c Hc.
    destruct (nat_eq_dec dst c) as [<- | Hneq].
    + rewrite update_log_eq.
      pose proof (quorum_acked_present_on_quorum st1 t_c top_idx e_top q_c Hinv Het Hq_c Hacks dst Hc)
        as Hdst_top.
      assert (Hsrc_top : log_at (rs_logs st1 src) top_idx = Some e_top).
      {
        destruct (ri_ack_meta _ Hinv t_c dst top_idx e_top (Hacks dst Hc)) as [_ [Htc_le [_ Hmeta_l]]].
        pose proof (nat_le_trans _ _ _ Htc_le Hcur_dst) as Htc_src.
        destruct (nat_lt_trichotomy t_c t_src) as [Hlt | [Heq | Hgt]].
        - destruct (ri_leader_has_term_init _ Hinv t_src src q Hin_src) as [q_e [init_log Hti]].
          assert (Hqa : QuorumAcked st1 t_c top_idx e_top)
            by (split; [exact Het | exists q_c; split; [exact Hq_c | exact Hacks]]).
          pose proof (term_init_has_quorum_acked st1 t_c top_idx e_top Hinv Hqa t_src Hlt src q_e init_log Hti)
            as Hin_init.
          destruct (ri_term_init_leader _ Hinv t_src src q_e init_log Hti) as [_ [_ [Hpref _]]].
          exact (Hpref Hcur_src top_idx e_top Hin_init).
        - rewrite Heq in Hmeta_l. exact (Hmeta_l src q Hin_src Hcur_src).
        - exfalso. exact (nat_lt_not_le _ _ Hgt Htc_src).
      }
      destruct (append_entries_preserves_matching_prefix
                  st1.(rs_logs) src dst m top_idx e_top e_new
                  (ri_log_matching _ Hinv) Hsrc_top Hdst_top Hsrc_m Hguard)
        as [_ Hpres].
      rewrite (Hpres idx Hle). exact (Hlogs dst Hc).
    + rewrite (update_log_neq _ _ _ _ Hneq). exact (Hlogs c Hc).
Qed.

Lemma raft_step_inv :
  forall st1 st2, RaftInv st1 -> RaftStep st1 st2 -> RaftInv st2.
Proof.
  intros st1 st2 Hinv Hstep.
  pose proof (RaftInv_single_leader st1 Hinv) as Hsl.
  destruct Hstep as
    [ st1 cand t Hcur_lt
    | st1 v t cand Hcur_cand Hcur_v Hvote Hup
    | st1 t l q Hvalid Hcur_l
    | st1 t l q cmd Hin_l Hcur_l
    | st1 t_src src q dst e0 Hin_src Hcur_src Hneq_ds Hcur_dst Hsrc0 Hguard0
    | st1 t_src src q dst prev_idx e_dst e_src e_new
      Hin_src Hcur_src Hneq_ds Hcur_dst Hdst_p Hsrc_p Hterm_p Hsrc_next Hguard_m
    | st1 t_src src q dst idx e Hin_src Hcur_src Hcur_dst Hsrc_e Hdst_e
    | st1 t l q_l q_c top_idx e_top idx e Hin_l Hcur_l Hq_c Hacks Het Hidx_le Hl_idx ].

  - (* 1. RStep_StartElection *)
    assert (Hcur_le : st1.(rs_cur_term) cand <= t)
      by (apply le_S_n; apply le_S; exact Hcur_lt).
    constructor; cbn [rs_members rs_votes rs_leaders rs_logs rs_cur_term rs_acks rs_term_init rs_committed];
      try exact (ri_members_nodup _ Hinv);
      try exact (ri_single_vote _ Hinv);
      try exact (ri_valid_leaders _ Hinv);
      try exact (ri_log_terms_mono _ Hinv);
      try exact (ri_entry_from_leader _ Hinv);
      try exact (ri_log_matching _ Hinv);
      try exact (ri_leader_has_term_init _ Hinv);
      try exact (ri_entry_extends_term_init _ Hinv);
      try exact (ri_ack_matches_term _ Hinv);
      try exact (ri_committed_witness _ Hinv).
    + intros t0 l0 q0 Hin0.
      destruct (nat_eq_dec cand l0) as [-> | Hneq].
      * rewrite update_term_eq.
        exact (nat_le_trans _ _ _ (ri_leader_term_bound _ Hinv t0 l0 q0 Hin0) Hcur_le).
      * rewrite (update_term_neq _ _ _ _ Hneq).
        exact (ri_leader_term_bound _ Hinv t0 l0 q0 Hin0).
    + intros v0 t0 c0 Hvo.
      destruct (ri_vote_term_bound _ Hinv v0 t0 c0 Hvo) as [Hv Hc].
      split.
      * destruct (nat_eq_dec cand v0) as [-> | Hneq].
        -- rewrite update_term_eq. exact (nat_le_trans _ _ _ Hv Hcur_le).
        -- rewrite (update_term_neq _ _ _ _ Hneq). exact Hv.
      * destruct (nat_eq_dec cand c0) as [-> | Hneq].
        -- rewrite update_term_eq. exact (nat_le_trans _ _ _ Hc Hcur_le).
        -- rewrite (update_term_neq _ _ _ _ Hneq). exact Hc.
    + intros c idx e Hlog.
      destruct (nat_eq_dec cand c) as [-> | Hneq].
      * rewrite update_term_eq.
        exact (nat_le_trans _ _ _ (ri_log_term_le_cur _ Hinv c idx e Hlog) Hcur_le).
      * rewrite (update_term_neq _ _ _ _ Hneq).
        exact (ri_log_term_le_cur _ Hinv c idx e Hlog).
    + intros t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm.
      destruct (nat_eq_dec cand l0) as [-> | Hneq].
      * rewrite update_term_eq in Hcur0. subst t0.
        exfalso.
        pose proof (ri_leader_term_bound _ Hinv t l0 q0 Hin0) as Hle.
        exact (nat_lt_not_le _ _ Hcur_lt Hle).
      * rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
        exact (ri_leader_owns_term _ Hinv t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm).
    + intros t0 l0 q_e init_log Hti.
      destruct (ri_term_init_leader _ Hinv t0 l0 q_e init_log Hti) as [Hin0 [Hlt0 [Hpref0 Hcomp0]]].
      split; [exact Hin0 | split; [exact Hlt0 | split; [| exact Hcomp0]]].
      intro Hcur0.
      destruct (nat_eq_dec cand l0) as [-> | Hneq].
      * rewrite update_term_eq in Hcur0. subst t0.
        exfalso.
        exact (nat_lt_not_le _ _ Hcur_lt (ri_leader_term_bound _ Hinv t l0 q_e Hin0)).
      * rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
        exact (Hpref0 Hcur0).
    + intros t0 c0 idx0 e0 Hack.
      destruct (ri_ack_meta _ Hinv t0 c0 idx0 e0 Hack) as [H1 [H2 [H3 H4]]].
      split; [exact H1 |].
      split.
      * destruct (nat_eq_dec cand c0) as [-> | Hneq].
        -- rewrite update_term_eq. exact (nat_le_trans _ _ _ H2 Hcur_le).
        -- rewrite (update_term_neq _ _ _ _ Hneq). exact H2.
      * split; [exact H3 |].
        intros l0 q0 Hin0 Hcur0.
        destruct (nat_eq_dec cand l0) as [-> | Hneq].
        -- rewrite update_term_eq in Hcur0. subst t0.
           exfalso.
           exact (nat_lt_not_le _ _ Hcur_lt (ri_leader_term_bound _ Hinv t l0 q0 Hin0)).
        -- rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
           exact (H4 l0 q0 Hin0 Hcur0).
    + intros t_c v0 top_idx e_top Hack Het Hprev.
      apply (ri_ack_log _ Hinv t_c v0 top_idx e_top Hack Het).
      intros t' H1 H2.
      destruct (nat_eq_dec cand v0) as [-> | Hneq].
      * rewrite update_term_eq in Hprev.
        exact (Hprev t' H1 (nat_le_trans _ _ _ H2 Hcur_le)).
      * rewrite (update_term_neq _ _ _ _ Hneq) in Hprev.
        exact (Hprev t' H1 H2).
    + intros v0 t0 c0 t_c top_idx e_top Hvo Hti_none Hcur0 Hack Het Hlt_t Hprev.
      destruct (nat_eq_dec cand c0) as [-> | Hneq].
      * rewrite update_term_eq in Hcur0. subst t0.
        exfalso.
        destruct (ri_vote_term_bound _ Hinv v0 t c0 Hvo) as [_ Hc_le].
        exact (nat_lt_not_le _ _ Hcur_lt Hc_le).
      * rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
        exact (ri_vote_up_to_date _ Hinv v0 t0 c0 t_c top_idx e_top Hvo Hti_none Hcur0 Hack Het Hlt_t Hprev).

  - (* 2. RStep_Vote *)
    constructor; cbn [rs_members rs_votes rs_leaders rs_logs rs_cur_term rs_acks rs_term_init rs_committed];
      try exact (ri_members_nodup _ Hinv);
      try exact (ri_log_terms_mono _ Hinv);
      try exact (ri_entry_from_leader _ Hinv);
      try exact (ri_log_matching _ Hinv);
      try exact (ri_leader_has_term_init _ Hinv);
      try exact (ri_entry_extends_term_init _ Hinv);
      try exact (ri_ack_matches_term _ Hinv);
      try exact (ri_committed_witness _ Hinv).
    + intros v0 t0 c1 c2 H1 H2.
      destruct H1 as [H1 | H1]; destruct H2 as [H2 | H2].
      * inversion H1; inversion H2; subst. reflexivity.
      * inversion H1; subst. symmetry. exact (Hvote c2 H2).
      * inversion H2; subst. exact (Hvote c1 H1).
      * exact (ri_single_vote _ Hinv v0 t0 c1 c2 H1 H2).
    + intros [[tg lg] qg] Hg.
      destruct (ri_valid_leaders _ Hinv _ Hg) as [Hq Hv].
      split; [exact Hq | intros v0 Hv0; right; exact (Hv v0 Hv0)].
    + intros t0 l0 q0 Hin0.
      destruct (nat_eq_dec v l0) as [-> | Hneq].
      * rewrite update_term_eq.
        exact (nat_le_trans _ _ _ (ri_leader_term_bound _ Hinv t0 l0 q0 Hin0) Hcur_v).
      * rewrite (update_term_neq _ _ _ _ Hneq).
        exact (ri_leader_term_bound _ Hinv t0 l0 q0 Hin0).
    + intros v0 t0 c0 [Heq | Hvo].
      * inversion Heq; subst v0 t0 c0.
        split; [rewrite update_term_eq; apply nat_le_refl |].
        destruct (nat_eq_dec v cand) as [-> | Hneq];
          [rewrite update_term_eq; apply nat_le_refl
          | rewrite (update_term_neq _ _ _ _ Hneq); rewrite Hcur_cand; apply nat_le_refl].
      * destruct (ri_vote_term_bound _ Hinv v0 t0 c0 Hvo) as [Hv0 Hc0].
        split.
        -- destruct (nat_eq_dec v v0) as [-> | Hneq].
           ++ rewrite update_term_eq. exact (nat_le_trans _ _ _ Hv0 Hcur_v).
           ++ rewrite (update_term_neq _ _ _ _ Hneq). exact Hv0.
        -- destruct (nat_eq_dec v c0) as [-> | Hneq].
           ++ rewrite update_term_eq. exact (nat_le_trans _ _ _ Hc0 Hcur_v).
           ++ rewrite (update_term_neq _ _ _ _ Hneq). exact Hc0.
    + intros c idx e Hlog.
      destruct (nat_eq_dec v c) as [-> | Hneq].
      * rewrite update_term_eq.
        exact (nat_le_trans _ _ _ (ri_log_term_le_cur _ Hinv c idx e Hlog) Hcur_v).
      * rewrite (update_term_neq _ _ _ _ Hneq).
        exact (ri_log_term_le_cur _ Hinv c idx e Hlog).
    + intros t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm.
      destruct (nat_eq_dec v l0) as [-> | Hneq].
      * rewrite update_term_eq in Hcur0. subst t0.
        assert (Hcur1 : st1.(rs_cur_term) l0 = t).
        {
          pose proof (ri_leader_term_bound _ Hinv t l0 q0 Hin0) as Hle1.
          destruct (nat_lt_trichotomy (st1.(rs_cur_term) l0) t) as [Hlt | [Heq | Hgt]].
          - exfalso. exact (nat_lt_not_le _ _ Hlt Hle1).
          - exact Heq.
          - exfalso. exact (nat_lt_not_le _ _ Hgt Hcur_v).
        }
        exact (ri_leader_owns_term _ Hinv t l0 q0 Hin0 Hcur1 c idx e Hlog Hterm).
      * rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
        exact (ri_leader_owns_term _ Hinv t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm).
    + intros t0 l0 q_e init_log Hti.
      destruct (ri_term_init_leader _ Hinv t0 l0 q_e init_log Hti) as [Hin0 [Hlt0 [Hpref0 Hcomp0]]].
      split; [exact Hin0 | split; [exact Hlt0 | split; [| exact Hcomp0]]].
      intro Hcur0.
      destruct (nat_eq_dec v l0) as [-> | Hneq].
      * rewrite update_term_eq in Hcur0. subst t0.
        assert (Hcur1 : st1.(rs_cur_term) l0 = t).
        {
          pose proof (ri_leader_term_bound _ Hinv t l0 q_e Hin0) as Hle1.
          destruct (nat_lt_trichotomy (st1.(rs_cur_term) l0) t) as [Hlt | [Heq | Hgt]].
          - exfalso. exact (nat_lt_not_le _ _ Hlt Hle1).
          - exact Heq.
          - exfalso. exact (nat_lt_not_le _ _ Hgt Hcur_v).
        }
        exact (Hpref0 Hcur1).
      * rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
        exact (Hpref0 Hcur0).
    + intros t0 c0 idx0 e0 Hack.
      destruct (ri_ack_meta _ Hinv t0 c0 idx0 e0 Hack) as [H1 [H2 [H3 H4]]].
      split; [exact H1 |].
      split.
      * destruct (nat_eq_dec v c0) as [-> | Hneq].
        -- rewrite update_term_eq. exact (nat_le_trans _ _ _ H2 Hcur_v).
        -- rewrite (update_term_neq _ _ _ _ Hneq). exact H2.
      * split; [exact H3 |].
        intros l0 q0 Hin0 Hcur0.
        destruct (nat_eq_dec v l0) as [-> | Hneq].
        -- rewrite update_term_eq in Hcur0. subst t0.
           assert (Hcur1 : st1.(rs_cur_term) l0 = t).
           {
             pose proof (ri_leader_term_bound _ Hinv t l0 q0 Hin0) as Hle1.
             destruct (nat_lt_trichotomy (st1.(rs_cur_term) l0) t) as [Hlt | [Heq | Hgt]].
             - exfalso. exact (nat_lt_not_le _ _ Hlt Hle1).
             - exact Heq.
             - exfalso. exact (nat_lt_not_le _ _ Hgt Hcur_v).
           }
           exact (H4 l0 q0 Hin0 Hcur1).
        -- rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
           exact (H4 l0 q0 Hin0 Hcur0).
    + intros t_c v0 top_idx e_top Hack Het Hprev.
      apply (ri_ack_log _ Hinv t_c v0 top_idx e_top Hack Het).
      intros t' H1 H2.
      destruct (nat_eq_dec v v0) as [-> | Hneq].
      * rewrite update_term_eq in Hprev.
        exact (Hprev t' H1 (nat_le_trans _ _ _ H2 Hcur_v)).
      * rewrite (update_term_neq _ _ _ _ Hneq) in Hprev.
        exact (Hprev t' H1 H2).
    + (* ri_vote_up_to_date *)
      intros v0 t0 c0 t_c top_idx e_top [Heq | Hvo] Hti_none Hcur0 Hack Het Hlt_t Hprev.
      * clear Hcur0. inversion Heq; subst v0 t0 c0.
        assert (Hv_top : log_at (rs_logs st1 v) top_idx = Some e_top).
        {
          apply (ri_ack_log _ Hinv t_c v top_idx e_top Hack Het).
          intros t' Ht1 Ht2.
          pose proof (nat_le_trans _ _ _ Ht2 Hcur_v) as Hle_t.
          destruct (nat_lt_trichotomy t' t) as [Hlt' | [Heq' | Hgt']].
          - exact (Hprev t' Ht1 Hlt').
          - subst t'. unfold TermHasEntry. intros l0 q0 il Hti.
            rewrite Hti_none in Hti. discriminate.
          - exfalso. exact (nat_lt_not_le _ _ Hgt' Hle_t).
        }
        pose proof (log_at_some_lt _ _ _ Hv_top) as Htop_len.
        assert (Hv_pos : 0 < length (rs_logs st1 v))
          by (exact (nat_le_lt_trans 0 top_idx _ (nat_le_0_l _) Htop_len)).
        destruct (last_term_nonempty_entry _ Hv_pos) as [k_last [e_last [Hk_len [Hk_at Hk_term]]]].
        assert (Htop_le_k : top_idx <= k_last).
        { apply le_S_n. rewrite Hk_len. exact Htop_len. }
        pose proof (ri_log_terms_mono _ Hinv v top_idx k_last e_top e_last Htop_le_k Hv_top Hk_at)
          as Htc_le_last.
        rewrite Het, <- Hk_term in Htc_le_last.
        destruct Hup as [Hlt_last | [Heq_last Hlen_le]].
        -- left. exact (nat_le_lt_trans _ _ _ Htc_le_last Hlt_last).
        -- rewrite <- Heq_last.
           destruct (nat_lt_trichotomy t_c (last_term (rs_logs st1 v))) as [Hlt | [Heq' | Hgt]].
           ++ left. exact Hlt.
           ++ right. split; [exact Heq' | exact (nat_le_trans _ _ _ Htop_len Hlen_le)].
           ++ exfalso. exact (nat_lt_not_le _ _ Hgt Htc_le_last).
      * destruct (nat_eq_dec v c0) as [-> | Hneq].
        -- rewrite update_term_eq in Hcur0. subst t0.
           assert (Hcur1 : st1.(rs_cur_term) c0 = t).
           {
             destruct (ri_vote_term_bound _ Hinv v0 t c0 Hvo) as [_ Hc_le].
             destruct (nat_lt_trichotomy (st1.(rs_cur_term) c0) t) as [Hlt | [Heq' | Hgt]].
             - exfalso. exact (nat_lt_not_le _ _ Hlt Hc_le).
             - exact Heq'.
             - exfalso. exact (nat_lt_not_le _ _ Hgt Hcur_v).
           }
           exact (ri_vote_up_to_date _ Hinv v0 t c0 t_c top_idx e_top Hvo Hti_none Hcur1 Hack Het Hlt_t Hprev).
        -- rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
           exact (ri_vote_up_to_date _ Hinv v0 t0 c0 t_c top_idx e_top Hvo Hti_none Hcur0 Hack Het Hlt_t Hprev).

  - (* 3. RStep_Elect (ZERO baked-in uniqueness guard!) *)
    assert (Hterm_has_weaken :
      forall t' idx e,
        (forall l0 q0 il,
           set_term_init_if_none st1.(rs_term_init) t l q (st1.(rs_logs) l) t' = Some (l0, q0, il) ->
           log_at il idx = Some e) ->
        TermHasEntry st1 t' idx e).
    {
      intros t' idx e Hnew l0 q0 il Hti.
      apply (Hnew l0 q0 il).
      unfold set_term_init_if_none.
      destruct (Nat.eqb t t'); [rewrite Hti; reflexivity | exact Hti].
    }
    constructor; cbn [rs_members rs_votes rs_leaders rs_logs rs_cur_term rs_acks rs_term_init rs_committed];
      try exact (ri_members_nodup _ Hinv);
      try exact (ri_single_vote _ Hinv);
      try exact (ri_log_terms_mono _ Hinv);
      try exact (ri_log_term_le_cur _ Hinv);
      try exact (ri_log_matching _ Hinv);
      try exact (ri_ack_matches_term _ Hinv);
      try exact (ri_committed_witness _ Hinv).
    + intros g [<- | Hg]; [exact Hvalid | exact (ri_valid_leaders _ Hinv g Hg)].
    + intros t0 l0 q0 [Heq | Hin].
      * inversion Heq; subst t0 l0 q0. rewrite Hcur_l. apply nat_le_refl.
      * exact (ri_leader_term_bound _ Hinv t0 l0 q0 Hin).
    + exact (ri_vote_term_bound _ Hinv).
    + intros c idx e Hlog.
      destruct (ri_entry_from_leader _ Hinv c idx e Hlog) as [l0 [q0 Hin]].
      exists l0, q0. right; exact Hin.
    + (* ri_leader_owns_term — proved genuinely via raft_election_safety! *)
      intros t0 l0 q0 [Heq | Hin] Hcur0 c idx e Hlog Hterm.
      * clear Hcur0. inversion Heq; subst l0 q0. rewrite <- H0 in Hterm.
        destruct (ri_entry_from_leader _ Hinv c idx e Hlog) as [l' [q' Hin']].
        rewrite Hterm in Hin'.
        assert (Hl_eq : l' = l).
        {
          exact (raft_election_safety st1.(rs_members) st1.(rs_votes) t l' q' l q
                   (ri_members_nodup _ Hinv)
                   (ri_single_vote _ Hinv)
                   (ri_valid_leaders _ Hinv _ Hin')
                   Hvalid).
        }
        subst l'.
        exact (ri_leader_owns_term _ Hinv t l q' Hin' Hcur_l c idx e Hlog Hterm).
      * exact (ri_leader_owns_term _ Hinv t0 l0 q0 Hin Hcur0 c idx e Hlog Hterm).
    + (* ri_term_init_leader *)
      intros t0 l0 q_e init_log Hti.
      unfold set_term_init_if_none in Hti.
      destruct (Nat.eqb t t0) eqn:Et.
      * apply nat_eqb_eq in Et. subst t0.
        destruct (st1.(rs_term_init) t) as [[[l_old q_old] il_old] |] eqn:Eold.
        -- inversion Hti; subst l0 q_e init_log.
           destruct (ri_term_init_leader _ Hinv t l_old q_old il_old Eold)
             as [Hin_old [Hlt_old [Hpref_old Hcomp_old]]].
           split; [right; exact Hin_old |].
           split; [exact Hlt_old |].
           split; [exact Hpref_old |].
           intros v t_c top_idx e_top Hv Hack Het Hlt_t Hprev.
           apply (Hcomp_old v t_c top_idx e_top Hv Hack Het Hlt_t).
           intros t' H1 H2. exact (Hterm_has_weaken t' top_idx e_top (Hprev t' H1 H2)).
        -- (* Brand-new election for term t! *)
           inversion Hti; subst l0 q_e init_log.
           split; [left; reflexivity |].
           split.
           ++ intros j e Hj.
              pose proof (ri_log_term_le_cur _ Hinv l j e Hj) as Hle.
              rewrite Hcur_l in Hle.
              destruct (nat_lt_trichotomy e.(le_term) t) as [Hlt | [Heq | Hgt]].
              ** exact Hlt.
              ** exfalso.
                 destruct (ri_entry_from_leader _ Hinv l j e Hj) as [l' [q' Hin']].
                 rewrite Heq in Hin'.
                 destruct (ri_leader_has_term_init _ Hinv t l' q' Hin') as [q_e' [il' Hti']].
                 rewrite Eold in Hti'. discriminate.
              ** exfalso. exact (nat_lt_not_le _ _ Hgt Hle).
           ++ split; [intros _ j e Hj; exact Hj |].
              intros v t_c top_idx e_top Hv Hack Het Hlt_t Hprev.
              destruct Hvalid as [_ Hv_votes].
              pose proof (Hv_votes v Hv) as Hvote_v.
              assert (Hprev1 : forall t', t_c < t' -> t' < t -> TermHasEntry st1 t' top_idx e_top).
              { intros t' H1 H2. exact (Hterm_has_weaken t' top_idx e_top (Hprev t' H1 H2)). }
              pose proof (ri_vote_up_to_date _ Hinv v t l t_c top_idx e_top
                            Hvote_v Eold Hcur_l Hack Het Hlt_t Hprev1) as Hup_res.
              destruct Hup_res as [Hlt_last | [Heq_last Hlen_ge]].
              ** assert (Hpos : 0 < length (rs_logs st1 l)).
                 {
                   apply last_term_pos_nonempty.
                   exact (nat_le_lt_trans 0 t_c _ (nat_le_0_l _) Hlt_last).
                 }
                 destruct (last_term_nonempty_entry _ Hpos) as [k_last [e_last [_ [Hk_at Hk_term]]]].
                 rewrite Hk_term in Hlt_last.
                 pose proof (ri_log_term_le_cur _ Hinv l k_last e_last Hk_at) as Hle_cur.
                 rewrite Hcur_l in Hle_cur.
                 assert (Hlt_et : e_last.(le_term) < t).
                 {
                   destruct (nat_lt_trichotomy e_last.(le_term) t) as [Hlt | [Heq | Hgt]].
                   - exact Hlt.
                   - exfalso.
                     destruct (ri_entry_from_leader _ Hinv l k_last e_last Hk_at) as [l' [q' Hin']].
                     rewrite Heq in Hin'.
                     destruct (ri_leader_has_term_init _ Hinv t l' q' Hin') as [q_e' [il' Hti']].
                     rewrite Eold in Hti'. discriminate.
                   - exfalso. exact (nat_lt_not_le _ _ Hgt Hle_cur).
                 }
                 destruct (ri_entry_from_leader _ Hinv l k_last e_last Hk_at) as [l_p [q_p Hin_p]].
                 destruct (ri_leader_has_term_init _ Hinv _ l_p q_p Hin_p) as [q_ep [il_p Hti_p]].
                 pose proof (Hprev1 e_last.(le_term) Hlt_last Hlt_et l_p q_ep il_p Hti_p) as Hin_ilp.
                 exact (ri_entry_extends_term_init _ Hinv l k_last e_last l_p q_ep il_p Hk_at Hti_p
                          top_idx e_top Hin_ilp).
              ** assert (Hpos : 0 < length (rs_logs st1 l))
                   by exact (nat_le_lt_trans 0 top_idx _ (nat_le_0_l _) Hlen_ge).
                 destruct (last_term_nonempty_entry _ Hpos) as [k_last [e_last [Hk_len [Hk_at Hk_term]]]].
                 rewrite Hk_term in Heq_last.
                 assert (Htop_le_k : top_idx <= k_last).
                 { apply le_S_n. rewrite Hk_len. exact Hlen_ge. }
                 exact (ri_ack_matches_term _ Hinv t_c v top_idx e_top Hack Het
                          l k_last e_last Hk_at (eq_sym Heq_last) Htop_le_k).
      * destruct (ri_term_init_leader _ Hinv t0 l0 q_e init_log Hti)
          as [Hin_old [Hlt_old [Hpref_old Hcomp_old]]].
        split; [right; exact Hin_old |].
        split; [exact Hlt_old |].
        split; [exact Hpref_old |].
        intros v t_c top_idx e_top Hv Hack Het Hlt_t Hprev.
        apply (Hcomp_old v t_c top_idx e_top Hv Hack Het Hlt_t).
        intros t' H1 H2. exact (Hterm_has_weaken t' top_idx e_top (Hprev t' H1 H2)).
    + (* ri_leader_has_term_init *)
      intros t0 l0 q0 [Heq | Hin].
      * inversion Heq; subst t0 l0 q0.
        unfold set_term_init_if_none. rewrite nat_eqb_refl.
        destruct (st1.(rs_term_init) t) as [[[l_old q_old] il_old] |] eqn:Eold.
        -- destruct (ri_term_init_leader _ Hinv t l_old q_old il_old Eold) as [Hin_old _].
           assert (Hl_eq : l_old = l).
           {
             exact (raft_election_safety st1.(rs_members) st1.(rs_votes) t l_old q_old l q
                      (ri_members_nodup _ Hinv)
                      (ri_single_vote _ Hinv)
                      (ri_valid_leaders _ Hinv _ Hin_old)
                      Hvalid).
           }
           subst l_old. exists q_old, il_old. reflexivity.
        -- exists q, (st1.(rs_logs) l). reflexivity.
      * destruct (ri_leader_has_term_init _ Hinv t0 l0 q0 Hin) as [q_e [il Hti]].
        exists q_e, il.
        unfold set_term_init_if_none.
        destruct (Nat.eqb t t0); [rewrite Hti; reflexivity | exact Hti].
    + (* ri_entry_extends_term_init *)
      intros c k ek l0 q_e init_log Hlog Hti j e Hj.
      unfold set_term_init_if_none in Hti.
      destruct (Nat.eqb t ek.(le_term)) eqn:Et.
      * apply nat_eqb_eq in Et.
        destruct (st1.(rs_term_init) ek.(le_term)) as [[[l_old q_old] il_old] |] eqn:Eold.
        -- inversion Hti; subst l0 q_e init_log.
           exact (ri_entry_extends_term_init _ Hinv c k ek l_old q_old il_old Hlog Eold j e Hj).
        -- exfalso.
           destruct (ri_entry_from_leader _ Hinv c k ek Hlog) as [l' [q' Hin']].
           destruct (ri_leader_has_term_init _ Hinv _ l' q' Hin') as [q_e' [il' Hti']].
           rewrite Eold in Hti'. discriminate.
      * exact (ri_entry_extends_term_init _ Hinv c k ek l0 q_e init_log Hlog Hti j e Hj).
    + (* ri_ack_meta *)
      intros t0 c0 idx0 e0 Hack.
      destruct (ri_ack_meta _ Hinv t0 c0 idx0 e0 Hack) as [H1 [H2 [[l0 [q0 Hin0]] H4]]].
      split; [exact H1 |].
      split; [exact H2 |].
      split; [exists l0, q0; right; exact Hin0 |].
      intros l1 q1 [Heq | Hin1] Hcur1.
      * clear Hcur1. inversion Heq; subst t0 l1 q1.
        assert (Hl_eq : l0 = l).
        {
          exact (raft_election_safety st1.(rs_members) st1.(rs_votes) t l0 q0 l q
                   (ri_members_nodup _ Hinv)
                   (ri_single_vote _ Hinv)
                   (ri_valid_leaders _ Hinv _ Hin0)
                   Hvalid).
        }
        subst l0. exact (H4 l q0 Hin0 Hcur_l).
      * exact (H4 l1 q1 Hin1 Hcur1).
    + (* ri_ack_log *)
      intros t_c v top_idx e_top Hack Het Hprev.
      apply (ri_ack_log _ Hinv t_c v top_idx e_top Hack Het).
      intros t' H1 H2. exact (Hterm_has_weaken t' top_idx e_top (Hprev t' H1 H2)).
    + (* ri_vote_up_to_date *)
      intros v t0 cand t_c top_idx e_top Hvo Hti_none Hcur0 Hack Het Hlt_t Hprev.
      assert (Hti_none1 : st1.(rs_term_init) t0 = None).
      {
        unfold set_term_init_if_none in Hti_none.
        destruct (Nat.eqb t t0).
        - destruct (st1.(rs_term_init) t0); discriminate.
        - exact Hti_none.
      }
      apply (ri_vote_up_to_date _ Hinv v t0 cand t_c top_idx e_top Hvo Hti_none1 Hcur0 Hack Het Hlt_t).
      intros t' H1 H2. exact (Hterm_has_weaken t' top_idx e_top (Hprev t' H1 H2)).

  - (* 4. RStep_LeaderAppend *)
    constructor; cbn [rs_members rs_votes rs_leaders rs_logs rs_cur_term rs_acks rs_term_init rs_committed];
      try exact (ri_members_nodup _ Hinv);
      try exact (ri_single_vote _ Hinv);
      try exact (ri_valid_leaders _ Hinv);
      try exact (ri_leader_term_bound _ Hinv);
      try exact (ri_vote_term_bound _ Hinv);
      try exact (ri_leader_has_term_init _ Hinv).
    + (* ri_log_terms_mono *)
      intros c j k ej ek Hjk Hj Hk.
      destruct (nat_eq_dec l c) as [<- | Hneq].
      * rewrite update_log_eq in Hj, Hk.
        destruct (nat_le_lt_dec (length (rs_logs st1 l)) k) as [Hgek | Hltk].
        -- rewrite (log_at_app_ge _ _ _ Hgek) in Hk.
           destruct (k - length (rs_logs st1 l)) as [| d]; simpl in Hk; [| destruct d; discriminate].
           inversion Hk; subst ek; simpl.
           destruct (nat_le_lt_dec (length (rs_logs st1 l)) j) as [Hgej | Hltj].
           ++ rewrite (log_at_app_ge _ _ _ Hgej) in Hj.
              destruct (j - length (rs_logs st1 l)) as [| d']; simpl in Hj; [| destruct d'; discriminate].
              inversion Hj; subst ej; simpl. apply nat_le_refl.
           ++ rewrite (log_at_app_lt _ _ _ Hltj) in Hj.
              rewrite <- Hcur_l. exact (ri_log_term_le_cur _ Hinv l j ej Hj).
        -- assert (Hltj : j < length (rs_logs st1 l))
             by exact (nat_le_lt_trans j k _ Hjk Hltk).
           rewrite (log_at_app_lt _ _ _ Hltj) in Hj.
           rewrite (log_at_app_lt _ _ _ Hltk) in Hk.
           exact (ri_log_terms_mono _ Hinv l j k ej ek Hjk Hj Hk).
      * rewrite (update_log_neq _ _ _ _ Hneq) in Hj, Hk.
        exact (ri_log_terms_mono _ Hinv c j k ej ek Hjk Hj Hk).
    + (* ri_log_term_le_cur *)
      intros c idx e Hlog.
      destruct (nat_eq_dec l c) as [<- | Hneq].
      * rewrite update_log_eq in Hlog.
        destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
        -- rewrite (log_at_app_ge _ _ _ Hge) in Hlog.
           destruct (idx - length (rs_logs st1 l)) as [| d]; simpl in Hlog; [| destruct d; discriminate].
           inversion Hlog; subst e; simpl. rewrite Hcur_l. apply nat_le_refl.
        -- rewrite (log_at_app_lt _ _ _ Hlt) in Hlog.
           exact (ri_log_term_le_cur _ Hinv l idx e Hlog).
      * rewrite (update_log_neq _ _ _ _ Hneq) in Hlog.
        exact (ri_log_term_le_cur _ Hinv c idx e Hlog).
    + (* ri_entry_from_leader *)
      intros c idx e Hlog.
      destruct (nat_eq_dec l c) as [<- | Hneq].
      * rewrite update_log_eq in Hlog.
        destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
        -- rewrite (log_at_app_ge _ _ _ Hge) in Hlog.
           destruct (idx - length (rs_logs st1 l)) as [| d]; simpl in Hlog; [| destruct d; discriminate].
           inversion Hlog; subst e; simpl. exists l, q. exact Hin_l.
        -- rewrite (log_at_app_lt _ _ _ Hlt) in Hlog.
           exact (ri_entry_from_leader _ Hinv l idx e Hlog).
      * rewrite (update_log_neq _ _ _ _ Hneq) in Hlog.
        exact (ri_entry_from_leader _ Hinv c idx e Hlog).
    + (* ri_leader_owns_term *)
      intros t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm.
      destruct (nat_eq_dec l l0) as [<- | Hneq_ll].
      * rewrite Hcur_l in Hcur0. subst t0.
        rewrite update_log_eq, length_app; simpl.
        destruct (nat_eq_dec l c) as [<- | Hneq_lc].
        -- rewrite update_log_eq in Hlog.
           destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
           ++ rewrite (log_at_app_ge _ _ _ Hge) in Hlog.
              destruct (idx - length (rs_logs st1 l)) as [| d] eqn:Ed; simpl in Hlog; [| destruct d; discriminate].
              inversion Hlog; subst e.
              assert (Hidx : idx = length (rs_logs st1 l)).
              {
                destruct (nat_lt_trichotomy idx (length (rs_logs st1 l))) as [H1 | [H1 | H1]].
                - exfalso. exact (nat_lt_not_le _ _ H1 Hge).
                - exact H1.
                - exfalso. exact (nat_lt_sub_neq_0 _ _ H1 Ed).
              }
              subst idx.
              split; [rewrite nat_add_succ_r, nat_add_0_r; apply nat_le_refl | exact (log_at_snoc_eq _ _)].
           ++ rewrite (log_at_app_lt _ _ _ Hlt) in Hlog.
              split; [apply nat_lt_le_trans with (m := length (rs_logs st1 l)); [exact Hlt | apply nat_le_add_r]
                     | rewrite (log_at_app_lt _ _ _ Hlt); exact Hlog].
        -- rewrite (update_log_neq _ _ _ _ Hneq_lc) in Hlog.
           destruct (ri_leader_owns_term _ Hinv t l q Hin_l Hcur_l c idx e Hlog Hterm) as [Hlt Hlat].
           split; [apply nat_lt_le_trans with (m := length (rs_logs st1 l)); [exact Hlt | apply nat_le_add_r]
                  | rewrite (log_at_app_lt _ _ _ Hlt); exact Hlat].
      * assert (Htneq : t <> t0).
        { intro Heq. rewrite <- Heq in Hin0. apply Hneq_ll. exact (Hsl t l q l0 q0 Hin_l Hin0). }
        rewrite (update_log_neq _ _ _ _ Hneq_ll).
        destruct (nat_eq_dec l c) as [<- | Hneq_lc].
        -- rewrite update_log_eq in Hlog.
           destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
           ++ rewrite (log_at_app_ge _ _ _ Hge) in Hlog.
              destruct (idx - length (rs_logs st1 l)) as [| d]; simpl in Hlog; [| destruct d; discriminate].
              inversion Hlog; subst e; simpl in Hterm. exfalso. exact (Htneq Hterm).
           ++ rewrite (log_at_app_lt _ _ _ Hlt) in Hlog.
              exact (ri_leader_owns_term _ Hinv t0 l0 q0 Hin0 Hcur0 l idx e Hlog Hterm).
        -- rewrite (update_log_neq _ _ _ _ Hneq_lc) in Hlog.
           exact (ri_leader_owns_term _ Hinv t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm).
    + (* ri_log_matching *)
      intros c1 c2 idx e1 e2 H1 H2 Hterm j Hji.
      destruct (nat_eq_dec l c1) as [<- | Hc1];
      destruct (nat_eq_dec l c2) as [<- | Hc2].
      * reflexivity.
      * rewrite update_log_eq in H1 |- *.
        rewrite (update_log_neq _ _ _ _ Hc2) in H2 |- *.
        destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
        -- rewrite (log_at_app_ge _ _ _ Hge) in H1.
           destruct (idx - length (rs_logs st1 l)) as [| d]; simpl in H1; [| destruct d; discriminate].
           inversion H1; subst e1; simpl in Hterm. symmetry in Hterm.
           destruct (ri_leader_owns_term _ Hinv t l q Hin_l Hcur_l c2 idx e2 H2 Hterm) as [Hlt2 _].
           exfalso. exact (nat_lt_not_le _ _ Hlt2 Hge).
        -- rewrite (log_at_app_lt _ _ _ Hlt) in H1.
           rewrite (log_at_app_lt _ _ _ (nat_le_lt_trans j idx _ Hji Hlt)).
           exact (ri_log_matching _ Hinv l c2 idx e1 e2 H1 H2 Hterm j Hji).
      * rewrite (update_log_neq _ _ _ _ Hc1) in H1 |- *.
        rewrite update_log_eq in H2 |- *.
        destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
        -- rewrite (log_at_app_ge _ _ _ Hge) in H2.
           destruct (idx - length (rs_logs st1 l)) as [| d]; simpl in H2; [| destruct d; discriminate].
           inversion H2; subst e2; simpl in Hterm.
           destruct (ri_leader_owns_term _ Hinv t l q Hin_l Hcur_l c1 idx e1 H1 Hterm) as [Hlt1 _].
           exfalso. exact (nat_lt_not_le _ _ Hlt1 Hge).
        -- rewrite (log_at_app_lt _ _ _ Hlt) in H2.
           rewrite (log_at_app_lt _ _ _ (nat_le_lt_trans j idx _ Hji Hlt)).
           exact (ri_log_matching _ Hinv c1 l idx e1 e2 H1 H2 Hterm j Hji).
      * rewrite (update_log_neq _ _ _ _ Hc1) in H1 |- *.
        rewrite (update_log_neq _ _ _ _ Hc2) in H2 |- *.
        exact (ri_log_matching _ Hinv c1 c2 idx e1 e2 H1 H2 Hterm j Hji).
    + (* ri_term_init_leader *)
      intros t0 l0 q_e init_log Hti.
      destruct (ri_term_init_leader _ Hinv t0 l0 q_e init_log Hti) as [Hin0 [Hlt0 [Hpref0 Hcomp0]]].
      split; [exact Hin0 |].
      split; [exact Hlt0 |].
      split.
      * intros Hcur0 j e Hj.
        destruct (nat_eq_dec l l0) as [<- | Hneq].
        -- rewrite update_log_eq.
           pose proof (Hpref0 Hcur0 j e Hj) as Hold.
           rewrite (log_at_app_lt _ _ _ (log_at_some_lt _ _ _ Hold)). exact Hold.
        -- rewrite (update_log_neq _ _ _ _ Hneq). exact (Hpref0 Hcur0 j e Hj).
      * intros v t_c top_idx e_top Hv [Heq | Hack] Het Hlt_t Hprev.
        -- clear Het. inversion Heq; subst t_c v top_idx e_top.
           exfalso.
           destruct (ri_valid_leaders _ Hinv _ Hin0) as [_ Hv_votes].
           destruct (ri_vote_term_bound _ Hinv l t0 l0 (Hv_votes l Hv)) as [Ht0_le _].
           rewrite Hcur_l in Ht0_le.
           exact (nat_lt_not_le _ _ Hlt_t Ht0_le).
        -- exact (Hcomp0 v t_c top_idx e_top Hv Hack Het Hlt_t Hprev).
    + (* ri_entry_extends_term_init *)
      intros c k ek l0 q_e init_log Hlog Hti j e Hj.
      destruct (nat_eq_dec l c) as [<- | Hneq].
      * rewrite update_log_eq in Hlog |- *.
        destruct (nat_le_lt_dec (length (rs_logs st1 l)) k) as [Hge | Hlt].
        -- rewrite (log_at_app_ge _ _ _ Hge) in Hlog.
           destruct (k - length (rs_logs st1 l)) as [| d]; simpl in Hlog; [| destruct d; discriminate].
           inversion Hlog; subst ek; simpl in Hti.
           destruct (ri_term_init_leader _ Hinv t l0 q_e init_log Hti) as [Hin0 [_ [Hpref0 _]]].
           assert (Hl_eq : l0 = l) by exact (Hsl t l0 q_e l q Hin0 Hin_l).
           subst l0.
           pose proof (Hpref0 Hcur_l j e Hj) as Hold.
           rewrite (log_at_app_lt _ _ _ (log_at_some_lt _ _ _ Hold)). exact Hold.
        -- rewrite (log_at_app_lt _ _ _ Hlt) in Hlog.
           pose proof (ri_entry_extends_term_init _ Hinv l k ek l0 q_e init_log Hlog Hti j e Hj) as Hold.
           rewrite (log_at_app_lt _ _ _ (log_at_some_lt _ _ _ Hold)). exact Hold.
      * rewrite (update_log_neq _ _ _ _ Hneq) in Hlog |- *.
        exact (ri_entry_extends_term_init _ Hinv c k ek l0 q_e init_log Hlog Hti j e Hj).
    + (* ri_ack_meta *)
      intros t0 c0 idx0 e0 [Heq | Hack].
      * inversion Heq; subst t0 c0 idx0 e0.
        split; [simpl; apply nat_le_refl |].
        split; [rewrite Hcur_l; apply nat_le_refl |].
        split; [exists l, q; exact Hin_l |].
        intros l0 q0 Hin0 Hcur0.
        assert (Hl_eq : l0 = l) by exact (Hsl t l0 q0 l q Hin0 Hin_l).
        subst l0. rewrite update_log_eq. exact (log_at_snoc_eq _ _).
      * destruct (ri_ack_meta _ Hinv t0 c0 idx0 e0 Hack) as [H1 [H2 [H3 H4]]].
        split; [exact H1 | split; [exact H2 | split; [exact H3 |]]].
        intros l0 q0 Hin0 Hcur0.
        destruct (nat_eq_dec l l0) as [<- | Hneq].
        -- rewrite update_log_eq.
           pose proof (H4 l q0 Hin0 Hcur0) as Hold.
           rewrite (log_at_app_lt _ _ _ (log_at_some_lt _ _ _ Hold)). exact Hold.
        -- rewrite (update_log_neq _ _ _ _ Hneq). exact (H4 l0 q0 Hin0 Hcur0).
    + (* ri_ack_matches_term *)
      intros t0 c0 idx0 e0 [Heq | Hack] Het c' k ek Hlog Hek Hidx_k.
      * clear Het. inversion Heq; subst c0 idx0 e0; rewrite <- H0 in *.
        destruct (nat_eq_dec l c') as [<- | Hneq].
        -- rewrite update_log_eq in Hlog |- *.
           destruct (nat_le_lt_dec (length (rs_logs st1 l)) k) as [Hge | Hlt].
           ++ exact (log_at_snoc_eq _ _).
           ++ exfalso. exact (nat_lt_not_le _ _ Hlt Hidx_k).
        -- rewrite (update_log_neq _ _ _ _ Hneq) in Hlog |- *.
           destruct (ri_leader_owns_term _ Hinv t l q Hin_l Hcur_l c' k ek Hlog Hek) as [Hlt _].
           exfalso. exact (nat_lt_not_le _ _ Hlt Hidx_k).
      * destruct (nat_eq_dec l c') as [<- | Hneq].
        -- rewrite update_log_eq in Hlog |- *.
           destruct (nat_le_lt_dec (length (rs_logs st1 l)) k) as [Hge | Hlt].
           ++ rewrite (log_at_app_ge _ _ _ Hge) in Hlog.
              destruct (k - length (rs_logs st1 l)) as [| d]; simpl in Hlog; [| destruct d; discriminate].
              inversion Hlog; subst ek; simpl in Hek. rewrite <- Hek in Hack.
              destruct (ri_ack_meta _ Hinv t c0 idx0 e0 Hack) as [_ [_ [_ H4]]].
              pose proof (H4 l q Hin_l Hcur_l) as Hold.
              rewrite (log_at_app_lt _ _ _ (log_at_some_lt _ _ _ Hold)). exact Hold.
           ++ rewrite (log_at_app_lt _ _ _ Hlt) in Hlog.
              pose proof (ri_ack_matches_term _ Hinv t0 c0 idx0 e0 Hack Het l k ek Hlog Hek Hidx_k) as Hold.
              rewrite (log_at_app_lt _ _ _ (log_at_some_lt _ _ _ Hold)). exact Hold.
        -- rewrite (update_log_neq _ _ _ _ Hneq) in Hlog |- *.
           exact (ri_ack_matches_term _ Hinv t0 c0 idx0 e0 Hack Het c' k ek Hlog Hek Hidx_k).
    + (* ri_ack_log *)
      intros t_c v top_idx e_top [Heq | Hack] Het Hprev.
      * clear Het. inversion Heq; subst t_c v top_idx e_top.
        rewrite update_log_eq. exact (log_at_snoc_eq _ _).
      * destruct (nat_eq_dec l v) as [<- | Hneq].
        -- rewrite update_log_eq.
           pose proof (ri_ack_log _ Hinv t_c l top_idx e_top Hack Het Hprev) as Hold.
           rewrite (log_at_app_lt _ _ _ (log_at_some_lt _ _ _ Hold)). exact Hold.
        -- rewrite (update_log_neq _ _ _ _ Hneq).
           exact (ri_ack_log _ Hinv t_c v top_idx e_top Hack Het Hprev).
    + (* ri_vote_up_to_date *)
      intros v t0 cand t_c top_idx e_top Hvo Hti_none Hcur0 [Heq | Hack] Het Hlt_t Hprev.
      * clear Het. inversion Heq; subst t_c v top_idx e_top.
        exfalso.
        destruct (ri_vote_term_bound _ Hinv l t0 cand Hvo) as [Ht0_le _].
        rewrite Hcur_l in Ht0_le.
        exact (nat_lt_not_le _ _ Hlt_t Ht0_le).
      * destruct (nat_eq_dec l cand) as [<- | Hneq].
        -- rewrite update_log_eq. rewrite last_term_snoc. simpl.
           rewrite Hcur_l in Hcur0. subst t0.
           left. exact Hlt_t.
        -- rewrite (update_log_neq _ _ _ _ Hneq).
           exact (ri_vote_up_to_date _ Hinv v t0 cand t_c top_idx e_top Hvo Hti_none Hcur0 Hack Het Hlt_t Hprev).
    + (* ri_committed_witness *)
      intros idx e Hcom.
      destruct (ri_committed_witness _ Hinv idx e Hcom) as [t_c [q_c [top_idx [e_top [Hle [Het [Hq_c [Hacks Hlogs]]]]]]]].
      exists t_c, q_c, top_idx, e_top.
      split; [exact Hle | split; [exact Het | split; [exact Hq_c |]]].
      split; [intros c Hc; right; exact (Hacks c Hc) |].
      intros c Hc.
      destruct (nat_eq_dec l c) as [<- | Hneq].
      * rewrite update_log_eq.
        pose proof (Hlogs l Hc) as Hold.
        rewrite (log_at_app_lt _ _ _ (log_at_some_lt _ _ _ Hold)). exact Hold.
      * rewrite (update_log_neq _ _ _ _ Hneq). exact (Hlogs c Hc).

  - (* 5. RStep_AppendEntriesZero *)
    assert (Hpref : [e0] = take_log 1 (rs_logs st1 src)).
    { destruct (rs_logs st1 src) as [| a rest]; simpl in Hsrc0; [discriminate |].
      inversion Hsrc0; subst a. reflexivity. }
    rewrite Hpref.
    exact (raft_step_inv_append_entries st1 t_src src q dst 0 e0
             Hinv Hin_src Hcur_src Hneq_ds Hcur_dst Hsrc0 Hguard0).

  - (* 6. RStep_AppendEntriesMatch *)
    assert (Hpref_eq :
      take_log (S prev_idx) (rs_logs st1 dst) =
      take_log (S prev_idx) (rs_logs st1 src)).
    {
      apply take_log_eq_from_prefix.
      - exact (log_at_some_lt _ _ _ Hdst_p).
      - exact (log_at_some_lt _ _ _ Hsrc_p).
      - intros j Hj.
        apply (ri_log_matching _ Hinv dst src prev_idx e_dst e_src Hdst_p Hsrc_p Hterm_p j).
        apply le_S_n. exact Hj.
    }
    assert (Hpref :
      take_log (S prev_idx) (rs_logs st1 dst) ++ [e_new] =
      take_log (S (S prev_idx)) (rs_logs st1 src)).
    {
      rewrite Hpref_eq.
      symmetry. exact (take_log_S_snoc (rs_logs st1 src) (S prev_idx) e_new Hsrc_next).
    }
    rewrite Hpref.
    exact (raft_step_inv_append_entries st1 t_src src q dst (S prev_idx) e_new
             Hinv Hin_src Hcur_src Hneq_ds Hcur_dst Hsrc_next Hguard_m).

  - (* 7. RStep_AppendEntriesAck *)
    assert (Hsrc_le : e.(le_term) <= t_src).
    { rewrite <- Hcur_src. exact (ri_log_term_le_cur _ Hinv src idx e Hsrc_e). }
    constructor; cbn [rs_members rs_votes rs_leaders rs_logs rs_cur_term rs_acks rs_term_init rs_committed];
      try exact (ri_members_nodup _ Hinv);
      try exact (ri_single_vote _ Hinv);
      try exact (ri_valid_leaders _ Hinv);
      try exact (ri_log_terms_mono _ Hinv);
      try exact (ri_entry_from_leader _ Hinv);
      try exact (ri_log_matching _ Hinv);
      try exact (ri_leader_has_term_init _ Hinv);
      try exact (ri_entry_extends_term_init _ Hinv).
    + intros t0 l0 q0 Hin0.
      destruct (nat_eq_dec dst l0) as [-> | Hneq].
      * rewrite update_term_eq.
        exact (nat_le_trans _ _ _ (ri_leader_term_bound _ Hinv t0 l0 q0 Hin0) Hcur_dst).
      * rewrite (update_term_neq _ _ _ _ Hneq).
        exact (ri_leader_term_bound _ Hinv t0 l0 q0 Hin0).
    + intros v0 t0 c0 Hvo.
      destruct (ri_vote_term_bound _ Hinv v0 t0 c0 Hvo) as [Hv Hc].
      split.
      * destruct (nat_eq_dec dst v0) as [-> | Hneq].
        -- rewrite update_term_eq. exact (nat_le_trans _ _ _ Hv Hcur_dst).
        -- rewrite (update_term_neq _ _ _ _ Hneq). exact Hv.
      * destruct (nat_eq_dec dst c0) as [-> | Hneq].
        -- rewrite update_term_eq. exact (nat_le_trans _ _ _ Hc Hcur_dst).
        -- rewrite (update_term_neq _ _ _ _ Hneq). exact Hc.
    + intros c idx0 e0 Hlog.
      destruct (nat_eq_dec dst c) as [-> | Hneq].
      * rewrite update_term_eq.
        exact (nat_le_trans _ _ _ (ri_log_term_le_cur _ Hinv c idx0 e0 Hlog) Hcur_dst).
      * rewrite (update_term_neq _ _ _ _ Hneq).
        exact (ri_log_term_le_cur _ Hinv c idx0 e0 Hlog).
    + intros t0 l0 q0 Hin0 Hcur0 c idx0 e0 Hlog Hterm.
      destruct (nat_eq_dec dst l0) as [-> | Hneq].
      * rewrite update_term_eq in Hcur0. subst t0.
        assert (Hl_eq : l0 = src) by exact (Hsl t_src l0 q0 src q Hin0 Hin_src).
        subst l0.
        exact (ri_leader_owns_term _ Hinv t_src src q0 Hin0 Hcur_src c idx0 e0 Hlog Hterm).
      * rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
        exact (ri_leader_owns_term _ Hinv t0 l0 q0 Hin0 Hcur0 c idx0 e0 Hlog Hterm).
    + intros t0 l0 q_e init_log Hti.
      destruct (ri_term_init_leader _ Hinv t0 l0 q_e init_log Hti) as [Hin0 [Hlt0 [Hpref0 Hcomp0]]].
      split; [exact Hin0 | split; [exact Hlt0 |]].
      split.
      * intro Hcur0.
        destruct (nat_eq_dec dst l0) as [-> | Hneq].
        -- rewrite update_term_eq in Hcur0. subst t0.
           assert (Hl_eq : l0 = src) by exact (Hsl t_src l0 q_e src q Hin0 Hin_src).
           subst l0. exact (Hpref0 Hcur_src).
        -- rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0. exact (Hpref0 Hcur0).
      * intros v t_c top_idx e_top Hv [Heq | Hack] Het Hlt_t Hprev.
        -- clear Het. inversion Heq; subst t_c v top_idx e_top.
           exfalso.
           destruct (ri_valid_leaders _ Hinv _ Hin0) as [_ Hv_votes].
           destruct (ri_vote_term_bound _ Hinv dst t0 l0 (Hv_votes dst Hv)) as [Ht0_le _].
           exact (nat_lt_not_le _ _ Hlt_t (nat_le_trans _ _ _ Ht0_le Hcur_dst)).
        -- exact (Hcomp0 v t_c top_idx e_top Hv Hack Het Hlt_t Hprev).
    + intros t0 c0 idx0 e0 [Heq | Hack].
      * inversion Heq; subst t0 c0 idx0 e0.
        split; [exact Hsrc_le |].
        split; [rewrite update_term_eq; apply nat_le_refl |].
        split; [exists src, q; exact Hin_src |].
        intros l0 q0 Hin0 _.
        assert (Hl_eq : l0 = src) by exact (Hsl t_src l0 q0 src q Hin0 Hin_src).
        subst l0. exact Hsrc_e.
      * destruct (ri_ack_meta _ Hinv t0 c0 idx0 e0 Hack) as [H1 [H2 [H3 H4]]].
        split; [exact H1 |].
        split.
        -- destruct (nat_eq_dec dst c0) as [-> | Hneq].
           ++ rewrite update_term_eq. exact (nat_le_trans _ _ _ H2 Hcur_dst).
           ++ rewrite (update_term_neq _ _ _ _ Hneq). exact H2.
        -- split; [exact H3 |].
           intros l0 q0 Hin0 Hcur0.
           destruct (nat_eq_dec dst l0) as [-> | Hneq].
           ++ rewrite update_term_eq in Hcur0. subst t0.
              assert (Hl_eq : l0 = src) by exact (Hsl t_src l0 q0 src q Hin0 Hin_src).
              subst l0. exact (H4 src q0 Hin0 Hcur_src).
           ++ rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
              exact (H4 l0 q0 Hin0 Hcur0).
    + intros t0 c0 idx0 e0 [Heq | Hack] Het c' k ek Hlog Hek Hidx_k.
      * inversion Heq; subst c0 idx0 e0; rewrite <- H0 in Hek.
        destruct (ri_leader_owns_term _ Hinv t_src src q Hin_src Hcur_src c' k ek Hlog Hek) as [_ Hsrc_k].
        rewrite <- Hsrc_e.
        exact (ri_log_matching _ Hinv c' src k ek ek Hlog Hsrc_k eq_refl idx Hidx_k).
      * exact (ri_ack_matches_term _ Hinv t0 c0 idx0 e0 Hack Het c' k ek Hlog Hek Hidx_k).
    + intros t_c v top_idx e_top [Heq | Hack] Het Hprev.
      * inversion Heq; subst t_c v top_idx e_top. exact Hdst_e.
      * apply (ri_ack_log _ Hinv t_c v top_idx e_top Hack Het).
        intros t' H1 H2.
        destruct (nat_eq_dec dst v) as [-> | Hneq].
        -- rewrite update_term_eq in Hprev.
           exact (Hprev t' H1 (nat_le_trans _ _ _ H2 Hcur_dst)).
        -- rewrite (update_term_neq _ _ _ _ Hneq) in Hprev.
           exact (Hprev t' H1 H2).
    + intros v t0 cand t_c top_idx e_top Hvo Hti_none Hcur0 [Heq | Hack] Het Hlt_t Hprev.
      * clear Het. inversion Heq; subst t_c v top_idx e_top.
        exfalso.
        destruct (ri_vote_term_bound _ Hinv dst t0 cand Hvo) as [Ht0_le _].
        exact (nat_lt_not_le _ _ Hlt_t (nat_le_trans _ _ _ Ht0_le Hcur_dst)).
      * destruct (nat_eq_dec dst cand) as [-> | Hneq].
        -- rewrite update_term_eq in Hcur0. subst t0.
           exfalso.
           destruct (ri_leader_has_term_init _ Hinv t_src src q Hin_src) as [q_e [il Hti]].
           rewrite Hti in Hti_none. discriminate.
        -- rewrite (update_term_neq _ _ _ _ Hneq) in Hcur0.
           exact (ri_vote_up_to_date _ Hinv v t0 cand t_c top_idx e_top Hvo Hti_none Hcur0 Hack Het Hlt_t Hprev).
    + intros idx0 e0 Hcom.
      destruct (ri_committed_witness _ Hinv idx0 e0 Hcom) as [t_c [q_c [top_idx [e_top [Hle [Het [Hq_c [Hacks Hlogs]]]]]]]].
      exists t_c, q_c, top_idx, e_top.
      split; [exact Hle | split; [exact Het | split; [exact Hq_c |]]].
      split; [intros c Hc; right; exact (Hacks c Hc) | exact Hlogs].

  - (* 8. RStep_Commit *)
    constructor; cbn [rs_members rs_votes rs_leaders rs_logs rs_cur_term rs_acks rs_term_init rs_committed];
      try exact (ri_members_nodup _ Hinv);
      try exact (ri_single_vote _ Hinv);
      try exact (ri_valid_leaders _ Hinv);
      try exact (ri_leader_term_bound _ Hinv);
      try exact (ri_vote_term_bound _ Hinv);
      try exact (ri_log_terms_mono _ Hinv);
      try exact (ri_log_term_le_cur _ Hinv);
      try exact (ri_entry_from_leader _ Hinv);
      try exact (ri_leader_owns_term _ Hinv);
      try exact (ri_log_matching _ Hinv);
      try exact (ri_term_init_leader _ Hinv);
      try exact (ri_leader_has_term_init _ Hinv);
      try exact (ri_entry_extends_term_init _ Hinv);
      try exact (ri_ack_meta _ Hinv);
      try exact (ri_ack_matches_term _ Hinv);
      try exact (ri_ack_log _ Hinv);
      try exact (ri_vote_up_to_date _ Hinv).
    intros idx0 e0 [Heq | Hcom].
    + inversion Heq; subst idx0 e0.
      exists t, q_c, top_idx, e_top.
      split; [exact Hidx_le | split; [exact Het | split; [exact Hq_c | split; [exact Hacks |]]]].
      intros c Hc.
      pose proof (quorum_acked_present_on_quorum st1 t top_idx e_top q_c Hinv Het Hq_c Hacks c Hc) as Hc_top.
      destruct (ri_ack_meta _ Hinv t c top_idx e_top (Hacks c Hc)) as [_ [_ [_ Hmeta_l]]].
      pose proof (Hmeta_l l q_l Hin_l Hcur_l) as Hl_top.
      rewrite <- Hl_idx.
      exact (ri_log_matching _ Hinv c l top_idx e_top e_top Hc_top Hl_top eq_refl idx Hidx_le).
    + exact (ri_committed_witness _ Hinv idx0 e0 Hcom).
Qed.

Lemma raft_steps_inv :
  forall st1 st2, RaftInv st1 -> RaftSteps st1 st2 -> RaftInv st2.
Proof.
  intros st1 st2 Hinv Hsteps.
  induction Hsteps as [st | st1 st2 st3 Hstep Hrest IH].
  - exact Hinv.
  - apply IH. exact (raft_step_inv st1 st2 Hinv Hstep).
Qed.

Lemma raft_step_committed_monotone :
  forall st1 st2 p,
    RaftStep st1 st2 ->
    In p st1.(rs_committed) ->
    In p st2.(rs_committed).
Proof.
  intros st1 st2 p Hstep Hin.
  destruct Hstep; simpl; try exact Hin.
  right; exact Hin.
Qed.

Lemma raft_steps_committed_monotone :
  forall st1 st2 p,
    RaftSteps st1 st2 ->
    In p st1.(rs_committed) ->
    In p st2.(rs_committed).
Proof.
  intros st1 st2 p Hsteps Hin.
  induction Hsteps; [exact Hin | apply IHHsteps; exact (raft_step_committed_monotone _ _ _ H Hin)].
Qed.

Lemma raft_step_acks_monotone :
  forall st1 st2 a,
    RaftStep st1 st2 ->
    In a st1.(rs_acks) ->
    In a st2.(rs_acks).
Proof.
  intros st1 st2 a Hstep Hin.
  destruct Hstep; simpl; try exact Hin; right; exact Hin.
Qed.

Lemma raft_steps_acks_monotone :
  forall st1 st2 a,
    RaftSteps st1 st2 ->
    In a st1.(rs_acks) ->
    In a st2.(rs_acks).
Proof.
  intros st1 st2 a Hsteps Hin.
  induction Hsteps; [exact Hin | apply IHHsteps; exact (raft_step_acks_monotone _ _ _ H Hin)].
Qed.

Lemma raft_step_members_eq :
  forall st1 st2, RaftStep st1 st2 -> st2.(rs_members) = st1.(rs_members).
Proof.
  intros st1 st2 Hstep; destruct Hstep; reflexivity.
Qed.

Lemma raft_steps_members_eq :
  forall st1 st2, RaftSteps st1 st2 -> st2.(rs_members) = st1.(rs_members).
Proof.
  intros st1 st2 Hsteps.
  induction Hsteps; [reflexivity | rewrite IHHsteps; exact (raft_step_members_eq _ _ H)].
Qed.

(** Cross-state prefix persistence on any member [c] of a committing quorum
    [q_c]: once [(t_c, top_idx, e_top)] is quorum-ACKed in [st1], EVERY
    [j <= top_idx] in [c]'s log is PERMANENTLY IMMUTABLE across ALL subsequent
    transitions [RaftSteps st1 st2]! *)
Lemma quorum_member_prefix_immutable_step :
  forall st1 st2 t_c q_c top_idx e_top c,
    RaftInv st1 ->
    RaftStep st1 st2 ->
    e_top.(le_term) = t_c ->
    Quorum st1.(rs_members) q_c ->
    (forall x, In x q_c -> In (t_c, x, top_idx, e_top) st1.(rs_acks)) ->
    In c q_c ->
    forall j, j <= top_idx -> log_at (st2.(rs_logs) c) j = log_at (st1.(rs_logs) c) j.
Proof.
  intros st st2 t_c q_c top_idx e_top c Hinv Hstep Het Hq_c Hacks Hc j Hj.
  pose proof (quorum_acked_present_on_quorum st t_c top_idx e_top q_c Hinv Het Hq_c Hacks c Hc)
    as Hc_top.
  assert (Hqa : QuorumAcked st t_c top_idx e_top)
    by (split; [exact Het | exists q_c; split; [exact Hq_c | exact Hacks]]).
  destruct Hstep; cbn [rs_logs]; try reflexivity.
  - (* RStep_LeaderAppend *)
    destruct (nat_eq_dec l c) as [<- | Hneq].
    + rewrite update_log_eq.
      apply log_at_app_lt.
      exact (nat_le_lt_trans j top_idx _ Hj (log_at_some_lt _ _ _ Hc_top)).
    + rewrite (update_log_neq _ _ _ _ Hneq). reflexivity.
  - (* RStep_AppendEntriesZero *)
    destruct (nat_eq_dec dst c) as [<- | Hneq].
    + rewrite update_log_eq.
      assert (Hpref : [e0] = take_log 1 (rs_logs st src)).
      { destruct (rs_logs st src) as [| a rest]; simpl in H3; [discriminate |].
        inversion H3; subst a. reflexivity. }
      rewrite Hpref.
      assert (Hsrc_top : log_at (rs_logs st src) top_idx = Some e_top).
      {
        destruct (ri_ack_meta _ Hinv t_c dst top_idx e_top (Hacks dst Hc)) as [_ [Htc_le [_ Hmeta_l]]].
        pose proof (nat_le_trans _ _ _ Htc_le H2) as Htc_src.
        destruct (nat_lt_trichotomy t_c t_src) as [Hlt | [Heq | Hgt]].
        - destruct (ri_leader_has_term_init _ Hinv t_src src q H) as [q_e [init_log Hti]].
          pose proof (term_init_has_quorum_acked st t_c top_idx e_top Hinv Hqa t_src Hlt src q_e init_log Hti)
            as Hin_init.
          destruct (ri_term_init_leader _ Hinv t_src src q_e init_log Hti) as [_ [_ [Hpref_l _]]].
          exact (Hpref_l H0 top_idx e_top Hin_init).
        - rewrite Heq in Hmeta_l. exact (Hmeta_l src q H H0).
        - exfalso. exact (nat_lt_not_le _ _ Hgt Htc_src).
      }
      destruct (append_entries_preserves_matching_prefix
                  st.(rs_logs) src dst 0 top_idx e_top e0
                  (ri_log_matching _ Hinv) Hsrc_top Hc_top H3 H4) as [_ Hpres].
      exact (Hpres j Hj).
    + rewrite (update_log_neq _ _ _ _ Hneq). reflexivity.
  - (* RStep_AppendEntriesMatch *)
    destruct (nat_eq_dec dst c) as [<- | Hneq].
    + rewrite update_log_eq.
      assert (Hpref_eq :
        take_log (S prev_idx) (rs_logs st dst) =
        take_log (S prev_idx) (rs_logs st src)).
      {
        apply take_log_eq_from_prefix.
        - exact (log_at_some_lt _ _ _ H3).
        - exact (log_at_some_lt _ _ _ H4).
        - intros j0 Hj0.
          apply (ri_log_matching _ Hinv dst src prev_idx e_dst e_src H3 H4 H5 j0).
          apply le_S_n. exact Hj0.
      }
      assert (Hpref :
        take_log (S prev_idx) (rs_logs st dst) ++ [e_new] =
        take_log (S (S prev_idx)) (rs_logs st src)).
      {
        rewrite Hpref_eq.
        symmetry. exact (take_log_S_snoc (rs_logs st src) (S prev_idx) e_new H6).
      }
      rewrite Hpref.
      assert (Hsrc_top : log_at (rs_logs st src) top_idx = Some e_top).
      {
        destruct (ri_ack_meta _ Hinv t_c dst top_idx e_top (Hacks dst Hc)) as [_ [Htc_le [_ Hmeta_l]]].
        pose proof (nat_le_trans _ _ _ Htc_le H2) as Htc_src.
        destruct (nat_lt_trichotomy t_c t_src) as [Hlt | [Heq | Hgt]].
        - destruct (ri_leader_has_term_init _ Hinv t_src src q H) as [q_e [init_log Hti]].
          pose proof (term_init_has_quorum_acked st t_c top_idx e_top Hinv Hqa t_src Hlt src q_e init_log Hti)
            as Hin_init.
          destruct (ri_term_init_leader _ Hinv t_src src q_e init_log Hti) as [_ [_ [Hpref_l _]]].
          exact (Hpref_l H0 top_idx e_top Hin_init).
        - rewrite Heq in Hmeta_l. exact (Hmeta_l src q H H0).
        - exfalso. exact (nat_lt_not_le _ _ Hgt Htc_src).
      }
      destruct (append_entries_preserves_matching_prefix
                  st.(rs_logs) src dst (S prev_idx) top_idx e_top e_new
                  (ri_log_matching _ Hinv) Hsrc_top Hc_top H6 H7) as [_ Hpres].
      exact (Hpres j Hj).
    + rewrite (update_log_neq _ _ _ _ Hneq). reflexivity.
Qed.

Lemma quorum_member_prefix_immutable :
  forall st1 st2 t_c q_c top_idx e_top c,
    RaftInv st1 ->
    RaftSteps st1 st2 ->
    e_top.(le_term) = t_c ->
    Quorum st1.(rs_members) q_c ->
    (forall x, In x q_c -> In (t_c, x, top_idx, e_top) st1.(rs_acks)) ->
    In c q_c ->
    forall j, j <= top_idx -> log_at (st2.(rs_logs) c) j = log_at (st1.(rs_logs) c) j.
Proof.
  intros st1 st2 t_c q_c top_idx e_top c Hinv Hsteps Het Hq_c Hacks Hc j Hj.
  induction Hsteps as [st | st1 st2 st3 Hstep Hrest IH].
  - reflexivity.
  - pose proof (raft_step_inv st1 st2 Hinv Hstep) as Hinv2.
    assert (Hq2 : Quorum st2.(rs_members) q_c)
      by (rewrite (raft_step_members_eq _ _ Hstep); exact Hq_c).
    assert (Hacks2 : forall x, In x q_c -> In (t_c, x, top_idx, e_top) st2.(rs_acks))
      by (intros x Hx; exact (raft_step_acks_monotone _ _ _ Hstep (Hacks x Hx))).
    rewrite (IH Hinv2 Hq2 Hacks2).
    exact (quorum_member_prefix_immutable_step st1 st2 t_c q_c top_idx e_top c
             Hinv Hstep Het Hq_c Hacks Hc j Hj).
Qed.

(** ** 6. Main Raft Safety Theorems *)

(** Raft Log Matching Theorem: in every reachable cluster state, each term has
    at most one elected leader ([SingleLeaderPerTerm], proved without any
    baked-in guard), and any two coordinator logs sharing an entry with the
    same index and term agree on all entries at indices [<= idx]. *)
Theorem raft_log_matching_prefix :
  forall members st,
    NoDup members ->
    RaftSteps (raft_init members) st ->
    SingleLeaderPerTerm st.(rs_leaders) /\
    LogMatchingProperty st.(rs_logs).
Proof.
  intros members st Hnd Hsteps.
  pose proof (raft_steps_inv _ _ (raft_init_inv members Hnd) Hsteps) as Hinv.
  split.
  - exact (RaftInv_single_leader st Hinv).
  - exact (ri_log_matching _ Hinv).
Qed.

Definition CommittedEntry (st : RaftState) (idx : LogIndex) (e : LogEntry) : Prop :=
  In (idx, e) st.(rs_committed).

(** Raft Leader Completeness Theorem: if an entry [(idx, e)] is committed in
    reachable state [st1], then in ANY future state [st2] ([RaftSteps st1 st2]),
    [(idx, e)] remains committed, remains present on every member of the
    committing quorum [q_c], and is present in the log of EVERY active leader
    [l'] of any term [t' >= t_c]. *)
Theorem raft_leader_completeness :
  forall members st1 st2 idx e,
    NoDup members ->
    RaftSteps (raft_init members) st1 ->
    RaftSteps st1 st2 ->
    CommittedEntry st1 idx e ->
    CommittedEntry st2 idx e /\
    exists t_c q_c,
      e.(le_term) <= t_c /\
      Quorum st2.(rs_members) q_c /\
      (forall c, In c q_c -> log_at (st2.(rs_logs) c) idx = Some e) /\
      (forall t' l' q',
         t_c <= t' ->
         In (t', l', q') st2.(rs_leaders) ->
         st2.(rs_cur_term) l' = t' ->
         log_at (st2.(rs_logs) l') idx = Some e).
Proof.
  intros members st1 st2 idx e Hnd Hreach1 Hsteps12 Hcom1.
  pose proof (raft_steps_inv _ _ (raft_init_inv members Hnd) Hreach1) as Hinv1.
  pose proof (raft_steps_inv _ _ Hinv1 Hsteps12) as Hinv2.
  pose proof (raft_steps_committed_monotone st1 st2 (idx, e) Hsteps12 Hcom1) as Hcom2.
  split; [exact Hcom2 |].
  destruct (ri_committed_witness _ Hinv2 idx e Hcom2)
    as [t_c [q_c [top_idx [e_top [Hle [Het [Hq_c [Hacks Hlogs]]]]]]]].
  assert (Hqa2 : QuorumAcked st2 t_c top_idx e_top)
    by (split; [exact Het | exists q_c; split; [exact Hq_c | exact Hacks]]).
  destruct (quorum_nonempty _ _ Hq_c) as [c0 Hc0].
  pose proof (quorum_acked_present_on_quorum st2 t_c top_idx e_top q_c Hinv2 Het Hq_c Hacks c0 Hc0)
    as Hc0_top.
  pose proof (Hlogs c0 Hc0) as Hc0_idx.
  assert (He_le_tc : e.(le_term) <= t_c).
  {
    rewrite <- Het.
    exact (ri_log_terms_mono _ Hinv2 c0 idx top_idx e e_top Hle Hc0_idx Hc0_top).
  }
  exists t_c, q_c.
  split; [exact He_le_tc |].
  split; [exact Hq_c |].
  split; [exact Hlogs |].
  intros t' l' q' Htc_le Hin_l' Hcur_l'.
  assert (Hl'_top : log_at (st2.(rs_logs) l') top_idx = Some e_top).
  {
    destruct (nat_lt_trichotomy t_c t') as [Hlt | [Heq | Hgt]].
    - destruct (ri_leader_has_term_init _ Hinv2 t' l' q' Hin_l') as [q_e [init_log Hti]].
      pose proof (term_init_has_quorum_acked st2 t_c top_idx e_top Hinv2 Hqa2 t' Hlt l' q_e init_log Hti)
        as Hin_init.
      destruct (ri_term_init_leader _ Hinv2 t' l' q_e init_log Hti) as [_ [_ [Hpref _]]].
      exact (Hpref Hcur_l' top_idx e_top Hin_init).
    - rewrite <- Heq in Hin_l', Hcur_l'.
      destruct (ri_ack_meta _ Hinv2 t_c c0 top_idx e_top (Hacks c0 Hc0)) as [_ [_ [_ Hmeta_l]]].
      exact (Hmeta_l l' q' Hin_l' Hcur_l').
    - exfalso. exact (nat_lt_not_le _ _ Hgt Htc_le).
  }
  rewrite <- Hc0_idx.
  exact (ri_log_matching _ Hinv2 l' c0 top_idx e_top e_top Hl'_top Hc0_top eq_refl idx Hle).
Qed.

(** Cross-state Committed Entry Uniqueness: for ANY reachable [st1] and ANY
    subsequent state [st2] ([RaftSteps st1 st2]), if [(idx, e1)] is committed
    in [st1] and [(idx, e2)] is committed in [st2], then [e1 = e2] (exact same
    term and command across arbitrary leader elections and transitions). *)
Theorem raft_committed_entry_unique :
  forall members st1 st2 idx e1 e2,
    NoDup members ->
    RaftSteps (raft_init members) st1 ->
    RaftSteps st1 st2 ->
    CommittedEntry st1 idx e1 ->
    CommittedEntry st2 idx e2 ->
    e1 = e2.
Proof.
  intros members st1 st2 idx e1 e2 Hnd Hreach1 Hsteps12 Hcom1 Hcom2.
  pose proof (raft_steps_inv _ _ (raft_init_inv members Hnd) Hreach1) as Hinv1.
  pose proof (raft_steps_inv _ _ Hinv1 Hsteps12) as Hinv2.
  pose proof (raft_steps_committed_monotone st1 st2 (idx, e1) Hsteps12 Hcom1) as Hcom1_in2.
  destruct (ri_committed_witness _ Hinv2 idx e1 Hcom1_in2)
    as [t1 [q1 [_ [_ [_ [_ [Hq1 [_ Hlogs1]]]]]]]].
  destruct (ri_committed_witness _ Hinv2 idx e2 Hcom2)
    as [t2 [q2 [_ [_ [_ [_ [Hq2 [_ Hlogs2]]]]]]]].
  destruct (quorum_intersection st2.(rs_members) q1 q2 (ri_members_nodup _ Hinv2) Hq1 Hq2)
    as [v [Hv1 Hv2]].
  pose proof (Hlogs1 v Hv1) as He1.
  pose proof (Hlogs2 v Hv2) as He2.
  rewrite He1 in He2.
  inversion He2. reflexivity.
Qed.

(** ** 7. Linearizable [KeyTable] State Machine Safety (Cross-State) *)

Fixpoint replay_log
    (apply_cmd : KeyTable -> CoordCmd -> KeyTable)
    (init_kt : KeyTable)
    (log : RaftLog) : KeyTable :=
  match log with
  | nil => init_kt
  | e :: rest => replay_log apply_cmd (apply_cmd init_kt e.(le_cmd)) rest
  end.

(** Relaxed monotonic [ApplyCmdWF]: every applied command preserves
    [WF_KeyTable commit_fn] and is epoch-monotone
    ([kt.(kt_epoch) <= (apply_cmd kt cmd).(kt_epoch)]), matching
    [BumpEpoch] (multi-step jumps) and rejected/no-op commands (+0) in
    [coord/raft/raftstore.go]. *)
Definition ApplyCmdWF
    (commit_fn : MLKEMPubKey -> MLKEMCommit)
    (apply_cmd : KeyTable -> CoordCmd -> KeyTable) : Prop :=
  forall kt cmd,
    WF_KeyTable commit_fn kt ->
    WF_KeyTable commit_fn (apply_cmd kt cmd) /\
    kt.(kt_epoch) <= (apply_cmd kt cmd).(kt_epoch).

Lemma replay_log_wf_and_monotone :
  forall commit_fn apply_cmd log init_kt,
    ApplyCmdWF commit_fn apply_cmd ->
    WF_KeyTable commit_fn init_kt ->
    WF_KeyTable commit_fn (replay_log apply_cmd init_kt log) /\
    init_kt.(kt_epoch) <= (replay_log apply_cmd init_kt log).(kt_epoch).
Proof.
  intros commit_fn apply_cmd log.
  induction log as [| e rest IH]; intros init_kt Happly Hwf; simpl.
  - split; [exact Hwf | apply nat_le_refl].
  - destruct (Happly init_kt e.(le_cmd) Hwf) as [Hwf' Hep'].
    destruct (IH (apply_cmd init_kt e.(le_cmd)) Happly Hwf') as [Hwf_end Hep_end].
    split; [exact Hwf_end |].
    exact (nat_le_trans _ _ _ Hep' Hep_end).
Qed.

Lemma replay_log_app :
  forall apply_cmd l1 l2 init_kt,
    replay_log apply_cmd init_kt (l1 ++ l2) =
    replay_log apply_cmd (replay_log apply_cmd init_kt l1) l2.
Proof.
  intros apply_cmd l1.
  induction l1 as [| e rest IH]; intros l2 init_kt; simpl.
  - reflexivity.
  - apply IH.
Qed.

Lemma take_log_split_le :
  forall k1 k2 l,
    k1 <= k2 ->
    exists tail, take_log k2 l = take_log k1 l ++ tail.
Proof.
  induction k1 as [| k1 IH]; intros k2 l Hle; simpl.
  - exists (take_log k2 l). reflexivity.
  - destruct k2 as [| k2]; [inversion Hle |].
    destruct l as [| a rest]; simpl.
    + exists nil. reflexivity.
    + destruct (IH k2 rest (le_S_n _ _ Hle)) as [tail Htail].
      exists tail. rewrite Htail. reflexivity.
Qed.

(** True Cross-State Raft State Machine Safety for Split [coord] Replicas:
    For ANY reachable state [st1] and ANY subsequent state [st2]
    ([RaftSteps st1 st2]), if [(idx, e1)] is committed in [st1] and [(idx, e2)]
    is committed in [st2], and replica [c1] holds [e1] at [idx] in [st1] while
    replica [c2] holds [e2] at [idx] in [st2], then:
    1. [e1 = e2] (exact same [(le_term, le_cmd)] across states);
    2. For every prefix length [k <= S idx], [take_log k (st1.(rs_logs) c1) =
       take_log k (st2.(rs_logs) c2)] (identical committed command prefix across
       transitions and leader changes);
    3. Replaying [p1] and [p2] yields the exact same linearizable [KeyTable],
       satisfying [WF_KeyTable commit_fn] and monotonic [kt_epoch] across all
       prefix lengths [k1 <= k2 <= S idx]. *)
Theorem raft_state_machine_safety :
  forall commit_fn apply_cmd init_kt members st1 st2 c1 c2 idx e1 e2,
    NoDup members ->
    RaftSteps (raft_init members) st1 ->
    RaftSteps st1 st2 ->
    WF_KeyTable commit_fn init_kt ->
    ApplyCmdWF commit_fn apply_cmd ->
    CommittedEntry st1 idx e1 ->
    CommittedEntry st2 idx e2 ->
    log_at (st1.(rs_logs) c1) idx = Some e1 ->
    log_at (st2.(rs_logs) c2) idx = Some e2 ->
    e1 = e2 /\
    forall k,
      k <= S idx ->
      let p1 := take_log k (st1.(rs_logs) c1) in
      let p2 := take_log k (st2.(rs_logs) c2) in
      p1 = p2 /\
      replay_log apply_cmd init_kt p1 = replay_log apply_cmd init_kt p2 /\
      WF_KeyTable commit_fn (replay_log apply_cmd init_kt p1) /\
      init_kt.(kt_epoch) <= (replay_log apply_cmd init_kt p1).(kt_epoch) /\
      length p1 = k /\
      (forall k1,
         k1 <= k ->
         (replay_log apply_cmd init_kt (take_log k1 (st1.(rs_logs) c1))).(kt_epoch) <=
         (replay_log apply_cmd init_kt p1).(kt_epoch)).
Proof.
  intros commit_fn apply_cmd init_kt members st1 st2 c1 c2 idx e1 e2
         Hnd Hreach1 Hsteps12 Hwf0 Happly Hcom1 Hcom2 Hlog1 Hlog2.
  pose proof (raft_committed_entry_unique members st1 st2 idx e1 e2
                Hnd Hreach1 Hsteps12 Hcom1 Hcom2) as Heq_e.
  split; [exact Heq_e |].
  subst e2.
  pose proof (raft_steps_inv _ _ (raft_init_inv members Hnd) Hreach1) as Hinv1.
  pose proof (raft_steps_inv _ _ Hinv1 Hsteps12) as Hinv2.
  destruct (ri_committed_witness _ Hinv1 idx e1 Hcom1)
    as [t_c [q_c [top_idx [e_top [Hle [Het [Hq_c [Hacks Hlogs_q1]]]]]]]].
  destruct (quorum_nonempty _ _ Hq_c) as [q0 Hq0].
  pose proof (Hlogs_q1 q0 Hq0) as Hq0_1.
  assert (Hq0_imm : forall j, j <= idx -> log_at (st2.(rs_logs) q0) j = log_at (st1.(rs_logs) q0) j).
  {
    intros j Hj.
    exact (quorum_member_prefix_immutable st1 st2 t_c q_c top_idx e_top q0
             Hinv1 Hsteps12 Het Hq_c Hacks Hq0 j (nat_le_trans j idx top_idx Hj Hle)).
  }
  assert (Hq0_2 : log_at (st2.(rs_logs) q0) idx = Some e1).
  { rewrite (Hq0_imm idx (nat_le_refl idx)). exact Hq0_1. }
  intro k; intro Hk.
  assert (Hlen1 : S idx <= length (st1.(rs_logs) c1)) by exact (log_at_some_lt _ _ _ Hlog1).
  assert (Hlen2 : S idx <= length (st2.(rs_logs) c2)) by exact (log_at_some_lt _ _ _ Hlog2).
  assert (Hk1 : k <= length (st1.(rs_logs) c1)) by exact (nat_le_trans _ _ _ Hk Hlen1).
  assert (Hk2 : k <= length (st2.(rs_logs) c2)) by exact (nat_le_trans _ _ _ Hk Hlen2).
  assert (Hp_eq : take_log k (st1.(rs_logs) c1) = take_log k (st2.(rs_logs) c2)).
  {
    apply take_log_eq_from_prefix; [exact Hk1 | exact Hk2 |].
    intros j Hj.
    assert (Hj_le : j <= idx) by (apply le_S_n; exact (nat_lt_le_trans j k (S idx) Hj Hk)).
    rewrite (ri_log_matching _ Hinv1 c1 q0 idx e1 e1 Hlog1 Hq0_1 eq_refl j Hj_le).
    rewrite <- (Hq0_imm j Hj_le).
    exact (ri_log_matching _ Hinv2 q0 c2 idx e1 e1 Hq0_2 Hlog2 eq_refl j Hj_le).
  }
  destruct (replay_log_wf_and_monotone commit_fn apply_cmd
              (take_log k (st1.(rs_logs) c1)) init_kt Happly Hwf0)
    as [Hwf_p Hep_p].
  simpl.
  split; [exact Hp_eq |].
  split; [rewrite Hp_eq; reflexivity |].
  split; [exact Hwf_p |].
  split; [exact Hep_p |].
  split; [exact (length_take_log_le k (st1.(rs_logs) c1) Hk1) |].
  intros k0 Hk0.
  destruct (take_log_split_le k0 k (st1.(rs_logs) c1) Hk0) as [tail Hsplit].
  rewrite Hsplit, replay_log_app.
  destruct (replay_log_wf_and_monotone commit_fn apply_cmd
              (take_log k0 (st1.(rs_logs) c1)) init_kt Happly Hwf0)
    as [Hwf_k0 _].
  exact (proj2 (replay_log_wf_and_monotone commit_fn apply_cmd tail _ Happly Hwf_k0)).
Qed.


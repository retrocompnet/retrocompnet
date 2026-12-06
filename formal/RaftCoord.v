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
    2. Raft Election Safety ([raft_election_safety]): at most one leader per
       term under [SingleVotePerTerm].
    3. Small-step Raft log replication semantics and Log Matching Property
       ([raft_log_matching_prefix]).
    4. Committed entry uniqueness ([raft_committed_entry_unique]) and
       linearizable [KeyTable] State Machine Safety ([raft_state_machine_safety]). *)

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

(** ** 4. Raft Logs, Prefix Operations, and Log Matching Semantics *)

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

Definition LogMatchingProperty (logs : CoordId -> RaftLog) : Prop :=
  forall c1 c2 idx e1 e2,
    log_at (logs c1) idx = Some e1 ->
    log_at (logs c2) idx = Some e2 ->
    e1.(le_term) = e2.(le_term) ->
    forall j, j <= idx -> log_at (logs c1) j = log_at (logs c2) j.

Record RaftState := mkRaftState {
  rs_members : list CoordId;
  rs_votes : list VoteRecord;
  rs_leaders : list LeaderGrant;
  rs_logs : CoordId -> RaftLog;
  rs_cur_term : CoordId -> Term;
}.

Definition raft_init (members : list CoordId) : RaftState :=
  mkRaftState members nil nil (fun _ => nil) (fun _ => 0).

Definition update_log
    (logs : CoordId -> RaftLog) (c : CoordId) (l : RaftLog) : CoordId -> RaftLog :=
  fun c' => if Nat.eqb c c' then l else logs c'.

Definition update_term
    (terms : CoordId -> Term) (c : CoordId) (t : Term) : CoordId -> Term :=
  fun c' => if Nat.eqb c c' then t else terms c'.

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
    - single-vote-per-term elections ([RStep_Vote], [RStep_Elect]),
    - leader append-only log extension ([RStep_LeaderAppend]), and
    - [AppendEntries] replication guarded by [(prev_idx, prev_term)] matching
      ([RStep_AppendEntriesZero], [RStep_AppendEntriesMatch]). *)
Inductive RaftStep : RaftState -> RaftState -> Prop :=
| RStep_Vote : forall st v t cand,
    (forall c', In (v, t, c') st.(rs_votes) -> c' = cand) ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         ((v, t, cand) :: st.(rs_votes))
         st.(rs_leaders)
         st.(rs_logs)
         st.(rs_cur_term))
| RStep_Elect : forall st t l q,
    ValidLeaderGrant st.(rs_members) st.(rs_votes) (t, l, q) ->
    st.(rs_cur_term) l <= t ->
    (forall l' q', ~ In (t, l', q') st.(rs_leaders)) ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         ((t, l, q) :: st.(rs_leaders))
         st.(rs_logs)
         (update_term st.(rs_cur_term) l t))
| RStep_LeaderAppend : forall st t l q cmd,
    In (t, l, q) st.(rs_leaders) ->
    st.(rs_cur_term) l = t ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         st.(rs_leaders)
         (update_log st.(rs_logs) l (st.(rs_logs) l ++ [mkLogEntry t cmd]))
         st.(rs_cur_term))
| RStep_AppendEntriesZero : forall st t_src src q dst e0,
    In (t_src, src, q) st.(rs_leaders) ->
    st.(rs_cur_term) src = t_src ->
    dst <> src ->
    st.(rs_cur_term) dst <= t_src ->
    log_at (st.(rs_logs) src) 0 = Some e0 ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         st.(rs_leaders)
         (update_log st.(rs_logs) dst [e0])
         (update_term st.(rs_cur_term) dst t_src))
| RStep_AppendEntriesMatch : forall st t_src src q dst prev_idx e_dst e_src e_new,
    In (t_src, src, q) st.(rs_leaders) ->
    st.(rs_cur_term) src = t_src ->
    dst <> src ->
    st.(rs_cur_term) dst <= t_src ->
    log_at (st.(rs_logs) dst) prev_idx = Some e_dst ->
    log_at (st.(rs_logs) src) prev_idx = Some e_src ->
    e_dst.(le_term) = e_src.(le_term) ->
    log_at (st.(rs_logs) src) (S prev_idx) = Some e_new ->
    RaftStep st
      (mkRaftState
         st.(rs_members)
         st.(rs_votes)
         st.(rs_leaders)
         (update_log st.(rs_logs) dst
           (take_log (S prev_idx) (st.(rs_logs) dst) ++ [e_new]))
         (update_term st.(rs_cur_term) dst t_src)).

Inductive RaftSteps : RaftState -> RaftState -> Prop :=
| RSteps_Refl : forall st, RaftSteps st st
| RSteps_Trans : forall st1 st2 st3,
    RaftStep st1 st2 -> RaftSteps st2 st3 -> RaftSteps st1 st3.

Definition RaftInv (st : RaftState) : Prop :=
  NoDup st.(rs_members) /\
  SingleVotePerTerm st.(rs_votes) /\
  (forall g, In g st.(rs_leaders) -> ValidLeaderGrant st.(rs_members) st.(rs_votes) g) /\
  (forall t l q, In (t, l, q) st.(rs_leaders) -> t <= st.(rs_cur_term) l) /\
  (forall c idx e,
     log_at (st.(rs_logs) c) idx = Some e ->
     exists l q, In (e.(le_term), l, q) st.(rs_leaders)) /\
  (forall t l q,
     In (t, l, q) st.(rs_leaders) ->
     st.(rs_cur_term) l = t ->
     forall c idx e,
       log_at (st.(rs_logs) c) idx = Some e ->
       e.(le_term) = t ->
       idx < length (st.(rs_logs) l) /\ log_at (st.(rs_logs) l) idx = Some e) /\
  LogMatchingProperty st.(rs_logs).

Lemma RaftInv_single_leader :
  forall st, RaftInv st -> SingleLeaderPerTerm st.(rs_leaders).
Proof.
  intros st [Hnd [Hsv [Hvg _]]] t l1 q1 l2 q2 Hin1 Hin2.
  exact (raft_election_safety st.(rs_members) st.(rs_votes) t l1 q1 l2 q2
           Hnd Hsv (Hvg _ Hin1) (Hvg _ Hin2)).
Qed.

Lemma raft_init_inv :
  forall members, NoDup members -> RaftInv (raft_init members).
Proof.
  intros members Hnd.
  unfold RaftInv, raft_init; simpl.
  split; [exact Hnd |].
  split; [intros v t c1 c2 H; contradiction |].
  split; [intros g H; contradiction |].
  split; [intros t l q H; contradiction |].
  split; [intros c idx e H; destruct idx; discriminate |].
  split; [intros t l q H; contradiction |].
  intros c1 c2 idx e1 e2 H1; destruct idx; discriminate.
Qed.

(** Helper: replacing [dst]'s log with a prefix [take_log n (logs src)]
    preserves [LogMatchingProperty]. *)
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

Lemma nat_lt_sub_neq_0 : forall x y, x < y -> y - x <> 0.
Proof.
  induction x as [| x IH]; intros [| y] Hxy; simpl in *.
  - inversion Hxy.
  - discriminate.
  - inversion Hxy.
  - apply IH. apply le_S_n. exact Hxy.
Qed.

Lemma raft_step_inv :
  forall st1 st2, RaftInv st1 -> RaftStep st1 st2 -> RaftInv st2.
Proof.
  intros st1 st2 Hinv Hstep.
  pose proof (RaftInv_single_leader st1 Hinv) as Hsl.
  destruct Hinv as [Hnd [Hsv [Hvg [Htb [Hef [Hlo Hlm]]]]]].
  destruct Hstep as
    [ st1 v t cand Hvote
    | st1 t l q Hvalid Hcur_le Hfresh
    | st1 t l q cmd Hin_l Hcur_l
    | st1 t_src src q dst e0 Hin_src Hcur_src Hneq_ds Hcur_dst Hsrc0
    | st1 t_src src q dst prev_idx e_dst e_src e_new
      Hin_src Hcur_src Hneq_ds Hcur_dst Hdst_p Hsrc_p Hterm_p Hsrc_next ];
    unfold RaftInv; cbn [rs_members rs_votes rs_leaders rs_logs rs_cur_term].
  - (* RStep_Vote *)
    split; [exact Hnd |].
    split.
    + intros v0 t0 c1 c2 H1 H2.
      destruct H1 as [H1 | H1]; destruct H2 as [H2 | H2].
      * inversion H1; inversion H2; subst. reflexivity.
      * inversion H1; subst. symmetry. exact (Hvote c2 H2).
      * inversion H2; subst. exact (Hvote c1 H1).
      * exact (Hsv v0 t0 c1 c2 H1 H2).
    + split.
      * intros [[tg lg] qg] Hg.
        destruct (Hvg _ Hg) as [Hq Hv].
        split; [exact Hq | intros v0 Hv0; right; exact (Hv v0 Hv0)].
      * split; [exact Htb |].
        split; [exact Hef |].
        split; [exact Hlo | exact Hlm].
  - (* RStep_Elect *)
    split; [exact Hnd |].
    split; [exact Hsv |].
    split.
    + intros g [<- | Hg]; [exact Hvalid | exact (Hvg g Hg)].
    + split.
      * intros t0 l0 q0 [Heq | Hin].
        -- inversion Heq; subst. rewrite update_term_eq. apply nat_le_refl.
        -- destruct (nat_eq_dec l l0) as [-> | Hneq].
           ++ rewrite update_term_eq.
              exact (nat_le_trans t0 (rs_cur_term st1 l0) t (Htb t0 l0 q0 Hin) Hcur_le).
           ++ rewrite (update_term_neq _ _ _ _ Hneq).
              exact (Htb t0 l0 q0 Hin).
      * split.
        -- intros c idx e Hlog.
           destruct (Hef c idx e Hlog) as [l0 [q0 Hin]].
           exists l0, q0. right; exact Hin.
        -- split.
           ++ intros t0 l0 q0 [Heq | Hin] Hcur c idx e Hlog Hterm.
              ** inversion Heq; subst t0 l0 q0.
                 exfalso.
                 destruct (Hef c idx e Hlog) as [l' [q' Hin']].
                 rewrite Hterm, update_term_eq in Hin'.
                 exact (Hfresh l' q' Hin').
              ** destruct (nat_eq_dec l l0) as [-> | Hneq].
                 --- rewrite update_term_eq in Hcur. subst t0.
                     exfalso. exact (Hfresh l0 q0 Hin).
                 --- rewrite (update_term_neq _ _ _ _ Hneq) in Hcur.
                     exact (Hlo t0 l0 q0 Hin Hcur c idx e Hlog Hterm).
           ++ exact Hlm.
  - (* RStep_LeaderAppend *)
    split; [exact Hnd |].
    split; [exact Hsv |].
    split; [exact Hvg |].
    split; [exact Htb |].
    split.
    + intros c idx e Hlog.
      destruct (nat_eq_dec l c) as [<- | Hneq].
      * rewrite update_log_eq in Hlog.
        destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
        -- rewrite (log_at_app_ge _ _ _ Hge) in Hlog.
           destruct (idx - length (rs_logs st1 l)) as [| k]; simpl in Hlog.
           ++ inversion Hlog; subst e; simpl.
              exists l, q. exact Hin_l.
           ++ destruct k; discriminate.
        -- rewrite (log_at_app_lt _ _ _ Hlt) in Hlog.
           exact (Hef l idx e Hlog).
      * rewrite (update_log_neq _ _ _ _ Hneq) in Hlog.
        exact (Hef c idx e Hlog).
    + split.
      * intros t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm.
        destruct (nat_eq_dec l l0) as [<- | Hneq_ll].
        -- (* l0 = l, so t0 = t *)
           rewrite Hcur_l in Hcur0. subst t0.
           rewrite update_log_eq.
           rewrite length_app; simpl.
           destruct (nat_eq_dec l c) as [<- | Hneq_lc].
           ++ rewrite update_log_eq in Hlog.
              destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
              ** rewrite (log_at_app_ge _ _ _ Hge) in Hlog.
                 destruct (idx - length (rs_logs st1 l)) as [| k] eqn:Ediff; simpl in Hlog.
                 --- inversion Hlog; subst e.
                     assert (Hidx : idx = length (rs_logs st1 l)).
                     {
                       destruct (nat_lt_trichotomy idx (length (rs_logs st1 l))) as [H1 | [H1 | H1]].
                       - exfalso. exact (nat_lt_not_le _ _ H1 Hge).
                       - exact H1.
                       - exfalso. exact (nat_lt_sub_neq_0 _ _ H1 Ediff).
                     }
                     subst idx.
                     split.
                     +++ rewrite nat_add_succ_r, nat_add_0_r. apply nat_le_refl.
                     +++ exact (log_at_snoc_eq (rs_logs st1 l) (mkLogEntry t cmd)).
                 --- destruct k; discriminate.
              ** rewrite (log_at_app_lt _ _ _ Hlt) in Hlog.
                 split.
                 --- apply nat_lt_le_trans with (m := length (rs_logs st1 l));
                       [exact Hlt | apply nat_le_add_r].
                 --- rewrite (log_at_app_lt _ _ _ Hlt). exact Hlog.
           ++ rewrite (update_log_neq _ _ _ _ Hneq_lc) in Hlog.
              destruct (Hlo t l q Hin_l Hcur_l c idx e Hlog Hterm) as [Hlt Hlat].
              split.
              ** apply nat_lt_le_trans with (m := length (rs_logs st1 l));
                   [exact Hlt | apply nat_le_add_r].
              ** rewrite (log_at_app_lt _ _ _ Hlt). exact Hlat.
        -- (* l0 <> l, so t0 <> t *)
           assert (Htneq : t <> t0).
           { intro Heq. rewrite <- Heq in Hin0. apply Hneq_ll. exact (Hsl t l q l0 q0 Hin_l Hin0). }
           rewrite (update_log_neq _ _ _ _ Hneq_ll).
           destruct (nat_eq_dec l c) as [<- | Hneq_lc].
           ++ rewrite update_log_eq in Hlog.
              destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
              ** rewrite (log_at_app_ge _ _ _ Hge) in Hlog.
                 destruct (idx - length (rs_logs st1 l)) as [| k]; simpl in Hlog.
                 --- inversion Hlog; subst e; simpl in Hterm.
                     exfalso. exact (Htneq Hterm).
                 --- destruct k; discriminate.
              ** rewrite (log_at_app_lt _ _ _ Hlt) in Hlog.
                 exact (Hlo t0 l0 q0 Hin0 Hcur0 l idx e Hlog Hterm).
           ++ rewrite (update_log_neq _ _ _ _ Hneq_lc) in Hlog.
              exact (Hlo t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm).
      * (* LogMatchingProperty for RStep_LeaderAppend *)
        intros c1 c2 idx e1 e2 H1 H2 Hterm j Hji.
        destruct (nat_eq_dec l c1) as [<- | Hc1];
        destruct (nat_eq_dec l c2) as [<- | Hc2].
        -- reflexivity.
        -- rewrite update_log_eq in H1 |- *.
           rewrite (update_log_neq _ _ _ _ Hc2) in H2 |- *.
           destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
           ++ rewrite (log_at_app_ge _ _ _ Hge) in H1.
              destruct (idx - length (rs_logs st1 l)) as [| k]; simpl in H1;
                [| destruct k; discriminate].
              inversion H1; subst e1; simpl in Hterm.
              symmetry in Hterm.
              destruct (Hlo t l q Hin_l Hcur_l c2 idx e2 H2 Hterm) as [Hlt2 _].
              exfalso. exact (nat_lt_not_le _ _ Hlt2 Hge).
           ++ rewrite (log_at_app_lt _ _ _ Hlt) in H1.
              assert (Hjlt : j < length (rs_logs st1 l))
                by (exact (nat_le_lt_trans j idx _ Hji Hlt)).
              rewrite (log_at_app_lt _ _ _ Hjlt).
              exact (Hlm l c2 idx e1 e2 H1 H2 Hterm j Hji).
        -- rewrite (update_log_neq _ _ _ _ Hc1) in H1 |- *.
           rewrite update_log_eq in H2 |- *.
           destruct (nat_le_lt_dec (length (rs_logs st1 l)) idx) as [Hge | Hlt].
           ++ rewrite (log_at_app_ge _ _ _ Hge) in H2.
              destruct (idx - length (rs_logs st1 l)) as [| k]; simpl in H2;
                [| destruct k; discriminate].
              inversion H2; subst e2; simpl in Hterm.
              destruct (Hlo t l q Hin_l Hcur_l c1 idx e1 H1 Hterm) as [Hlt1 _].
              exfalso. exact (nat_lt_not_le _ _ Hlt1 Hge).
           ++ rewrite (log_at_app_lt _ _ _ Hlt) in H2.
              assert (Hjlt : j < length (rs_logs st1 l))
                by (exact (nat_le_lt_trans j idx _ Hji Hlt)).
              rewrite (log_at_app_lt _ _ _ Hjlt).
              exact (Hlm c1 l idx e1 e2 H1 H2 Hterm j Hji).
        -- rewrite (update_log_neq _ _ _ _ Hc1) in H1 |- *.
           rewrite (update_log_neq _ _ _ _ Hc2) in H2 |- *.
           exact (Hlm c1 c2 idx e1 e2 H1 H2 Hterm j Hji).
  - (* RStep_AppendEntriesZero *)
    assert (Hpref : [e0] = take_log 1 (rs_logs st1 src)).
    { destruct (rs_logs st1 src) as [| a rest] eqn:Es; simpl in Hsrc0; [discriminate |].
      inversion Hsrc0; subst a. reflexivity. }
    split; [exact Hnd |].
    split; [exact Hsv |].
    split; [exact Hvg |].
    split.
    + intros t0 l0 q0 Hin0.
      destruct (nat_eq_dec dst l0) as [-> | Hneq].
      * rewrite update_term_eq.
        exact (nat_le_trans _ _ _ (Htb t0 l0 q0 Hin0) Hcur_dst).
      * rewrite (update_term_neq _ _ _ _ Hneq).
        exact (Htb t0 l0 q0 Hin0).
    + split.
      * intros c idx e Hlog.
        destruct (nat_eq_dec dst c) as [<- | Hneq].
        -- rewrite update_log_eq, Hpref in Hlog.
           destruct (nat_le_lt_dec 1 idx) as [Hge | Hlt].
           ++ rewrite (log_at_take_ge 1 _ idx Hge) in Hlog. discriminate.
           ++ rewrite (log_at_take_lt 1 _ idx Hlt) in Hlog.
              exact (Hef src idx e Hlog).
        -- rewrite (update_log_neq _ _ _ _ Hneq) in Hlog.
           exact (Hef c idx e Hlog).
      * split.
        -- intros t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm.
           destruct (nat_eq_dec dst l0) as [-> | Hneq_dl].
           ++ rewrite update_term_eq in Hcur0. subst t0.
              exfalso. apply Hneq_ds. exact (Hsl t_src l0 q0 src q Hin0 Hin_src).
           ++ rewrite (update_term_neq _ _ _ _ Hneq_dl) in Hcur0.
              rewrite (update_log_neq _ _ _ _ Hneq_dl).
              destruct (nat_eq_dec dst c) as [<- | Hneq_dc].
              ** rewrite update_log_eq, Hpref in Hlog.
                 destruct (nat_le_lt_dec 1 idx) as [Hge | Hlt].
                 --- rewrite (log_at_take_ge 1 _ idx Hge) in Hlog. discriminate.
                 --- rewrite (log_at_take_lt 1 _ idx Hlt) in Hlog.
                     exact (Hlo t0 l0 q0 Hin0 Hcur0 src idx e Hlog Hterm).
              ** rewrite (update_log_neq _ _ _ _ Hneq_dc) in Hlog.
                 exact (Hlo t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm).
        -- rewrite Hpref.
           exact (log_matching_update_prefix (rs_logs st1) src dst 1 Hlm).
  - (* RStep_AppendEntriesMatch *)
    assert (Hpref_eq :
      take_log (S prev_idx) (rs_logs st1 dst) =
      take_log (S prev_idx) (rs_logs st1 src)).
    {
      apply take_log_eq_from_prefix.
      - exact (log_at_some_lt _ _ _ Hdst_p).
      - exact (log_at_some_lt _ _ _ Hsrc_p).
      - intros j Hj.
        apply (Hlm dst src prev_idx e_dst e_src Hdst_p Hsrc_p Hterm_p j).
        apply le_S_n. exact Hj.
    }
    assert (Hpref :
      take_log (S prev_idx) (rs_logs st1 dst) ++ [e_new] =
      take_log (S (S prev_idx)) (rs_logs st1 src)).
    {
      rewrite Hpref_eq.
      symmetry. exact (take_log_S_snoc (rs_logs st1 src) (S prev_idx) e_new Hsrc_next).
    }
    split; [exact Hnd |].
    split; [exact Hsv |].
    split; [exact Hvg |].
    split.
    + intros t0 l0 q0 Hin0.
      destruct (nat_eq_dec dst l0) as [-> | Hneq].
      * rewrite update_term_eq.
        exact (nat_le_trans _ _ _ (Htb t0 l0 q0 Hin0) Hcur_dst).
      * rewrite (update_term_neq _ _ _ _ Hneq).
        exact (Htb t0 l0 q0 Hin0).
    + split.
      * intros c idx e Hlog.
        destruct (nat_eq_dec dst c) as [<- | Hneq].
        -- rewrite update_log_eq, Hpref in Hlog.
           destruct (nat_le_lt_dec (S (S prev_idx)) idx) as [Hge | Hlt].
           ++ rewrite (log_at_take_ge _ _ idx Hge) in Hlog. discriminate.
           ++ rewrite (log_at_take_lt _ _ idx Hlt) in Hlog.
              exact (Hef src idx e Hlog).
        -- rewrite (update_log_neq _ _ _ _ Hneq) in Hlog.
           exact (Hef c idx e Hlog).
      * split.
        -- intros t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm.
           destruct (nat_eq_dec dst l0) as [-> | Hneq_dl].
           ++ rewrite update_term_eq in Hcur0. subst t0.
              exfalso. apply Hneq_ds. exact (Hsl t_src l0 q0 src q Hin0 Hin_src).
           ++ rewrite (update_term_neq _ _ _ _ Hneq_dl) in Hcur0.
              rewrite (update_log_neq _ _ _ _ Hneq_dl).
              destruct (nat_eq_dec dst c) as [<- | Hneq_dc].
              ** rewrite update_log_eq, Hpref in Hlog.
                 destruct (nat_le_lt_dec (S (S prev_idx)) idx) as [Hge | Hlt].
                 --- rewrite (log_at_take_ge _ _ idx Hge) in Hlog. discriminate.
                 --- rewrite (log_at_take_lt _ _ idx Hlt) in Hlog.
                     exact (Hlo t0 l0 q0 Hin0 Hcur0 src idx e Hlog Hterm).
              ** rewrite (update_log_neq _ _ _ _ Hneq_dc) in Hlog.
                 exact (Hlo t0 l0 q0 Hin0 Hcur0 c idx e Hlog Hterm).
        -- rewrite Hpref.
           exact (log_matching_update_prefix (rs_logs st1) src dst (S (S prev_idx)) Hlm).
Qed.

Lemma raft_steps_inv :
  forall st1 st2, RaftInv st1 -> RaftSteps st1 st2 -> RaftInv st2.
Proof.
  intros st1 st2 Hinv Hsteps.
  induction Hsteps as [st | st1 st2 st3 Hstep Hrest IH].
  - exact Hinv.
  - apply IH. exact (raft_step_inv st1 st2 Hinv Hstep).
Qed.

(** Raft Log Matching Theorem: in every reachable cluster state, each term has
    at most one elected leader ([SingleLeaderPerTerm]), and any two coordinator
    logs sharing an entry with the same index and term agree on all entries at
    indices [<= idx]. *)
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
  - destruct Hinv as [_ [_ [_ [_ [_ [_ Hlm]]]]]]. exact Hlm.
Qed.

(** ** 5. Committed Entries & Linearizable [KeyTable] State Machine Safety *)

Definition CommittedEntry (st : RaftState) (idx : LogIndex) (e : LogEntry) : Prop :=
  exists q,
    Quorum st.(rs_members) q /\
    forall c, In c q -> log_at (st.(rs_logs) c) idx = Some e.

Theorem raft_committed_entry_unique :
  forall members st idx e1 e2,
    NoDup members ->
    RaftSteps (raft_init members) st ->
    CommittedEntry st idx e1 ->
    CommittedEntry st idx e2 ->
    e1 = e2.
Proof.
  intros members st idx e1 e2 Hnd Hsteps [q1 [Hq1 Hlog1]] [q2 [Hq2 Hlog2]].
  pose proof (raft_steps_inv _ _ (raft_init_inv members Hnd) Hsteps) as [Hnd_m _].
  destruct (quorum_intersection st.(rs_members) q1 q2 Hnd_m Hq1 Hq2) as [v [Hv1 Hv2]].
  pose proof (Hlog1 v Hv1) as He1.
  pose proof (Hlog2 v Hv2) as He2.
  rewrite He1 in He2.
  inversion He2. reflexivity.
Qed.

Fixpoint replay_log
    (apply_cmd : KeyTable -> CoordCmd -> KeyTable)
    (init_kt : KeyTable)
    (log : RaftLog) : KeyTable :=
  match log with
  | nil => init_kt
  | e :: rest => replay_log apply_cmd (apply_cmd init_kt e.(le_cmd)) rest
  end.

Definition ApplyCmdWF
    (commit_fn : MLKEMPubKey -> MLKEMCommit)
    (apply_cmd : KeyTable -> CoordCmd -> KeyTable) : Prop :=
  forall kt cmd,
    WF_KeyTable commit_fn kt ->
    WF_KeyTable commit_fn (apply_cmd kt cmd) /\
    (apply_cmd kt cmd).(kt_epoch) = S kt.(kt_epoch).

Lemma replay_log_wf_and_epoch :
  forall commit_fn apply_cmd log init_kt,
    ApplyCmdWF commit_fn apply_cmd ->
    WF_KeyTable commit_fn init_kt ->
    WF_KeyTable commit_fn (replay_log apply_cmd init_kt log) /\
    (replay_log apply_cmd init_kt log).(kt_epoch) = init_kt.(kt_epoch) + length log.
Proof.
  intros commit_fn apply_cmd log.
  induction log as [| e rest IH]; intros init_kt Happly Hwf; simpl.
  - split; [exact Hwf | rewrite nat_add_0_r; reflexivity].
  - destruct (Happly init_kt e.(le_cmd) Hwf) as [Hwf' Hep'].
    destruct (IH (apply_cmd init_kt e.(le_cmd)) Happly Hwf') as [Hwf_end Hep_end].
    split; [exact Hwf_end |].
    rewrite Hep_end, Hep'.
    simpl. rewrite nat_add_succ_r. reflexivity.
Qed.

(** Raft State Machine Safety for Split [coord] Replicas:
    replaying any committed prefix [k <= S idx] across any two coordinator
    replicas [c1] and [c2] yields the exact same linearizable [KeyTable]
    sequence satisfying [WF_KeyTable commit_fn] and
    [kt_epoch = length committed_prefix = k]. *)
Theorem raft_state_machine_safety :
  forall commit_fn apply_cmd init_kt members st c1 c2 idx e1 e2,
    NoDup members ->
    RaftSteps (raft_init members) st ->
    WF_KeyTable commit_fn init_kt ->
    init_kt.(kt_epoch) = 0 ->
    ApplyCmdWF commit_fn apply_cmd ->
    CommittedEntry st idx e1 ->
    CommittedEntry st idx e2 ->
    log_at (st.(rs_logs) c1) idx = Some e1 ->
    log_at (st.(rs_logs) c2) idx = Some e2 ->
    forall k,
      k <= S idx ->
      let p1 := take_log k (st.(rs_logs) c1) in
      let p2 := take_log k (st.(rs_logs) c2) in
      p1 = p2 /\
      replay_log apply_cmd init_kt p1 = replay_log apply_cmd init_kt p2 /\
      WF_KeyTable commit_fn (replay_log apply_cmd init_kt p1) /\
      (replay_log apply_cmd init_kt p1).(kt_epoch) = length p1 /\
      length p1 = k.
Proof.
  intros commit_fn apply_cmd init_kt members st c1 c2 idx e1 e2
         Hnd Hsteps Hwf0 Hep0 Happly Hcom1 Hcom2 Hlog1 Hlog2 k Hk.
  pose proof (raft_committed_entry_unique members st idx e1 e2 Hnd Hsteps Hcom1 Hcom2) as Heq_e.
  subst e2.
  destruct (raft_log_matching_prefix members st Hnd Hsteps) as [_ Hlm].
  assert (Hlen1 : S idx <= length (st.(rs_logs) c1)) by (exact (log_at_some_lt _ _ _ Hlog1)).
  assert (Hlen2 : S idx <= length (st.(rs_logs) c2)) by (exact (log_at_some_lt _ _ _ Hlog2)).
  assert (Hk1 : k <= length (st.(rs_logs) c1)) by (exact (nat_le_trans _ _ _ Hk Hlen1)).
  assert (Hk2 : k <= length (st.(rs_logs) c2)) by (exact (nat_le_trans _ _ _ Hk Hlen2)).
  assert (Hp_eq : take_log k (st.(rs_logs) c1) = take_log k (st.(rs_logs) c2)).
  {
    apply take_log_eq_from_prefix; [exact Hk1 | exact Hk2 |].
    intros j Hj.
    apply (Hlm c1 c2 idx e1 e1 Hlog1 Hlog2 eq_refl j).
    apply le_S_n. exact (nat_lt_le_trans j k (S idx) Hj Hk).
  }
  destruct (replay_log_wf_and_epoch commit_fn apply_cmd
              (take_log k (st.(rs_logs) c1)) init_kt Happly Hwf0)
    as [Hwf_p Hep_p].
  rewrite Hep0 in Hep_p. simpl in Hep_p.
  simpl.
  split; [exact Hp_eq |].
  split; [rewrite Hp_eq; reflexivity |].
  split; [exact Hwf_p |].
  split; [exact Hep_p |].
  exact (length_take_log_le k (st.(rs_logs) c1) Hk1).
Qed.

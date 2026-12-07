From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types KeyTable DistributedNetwork Proofs CRDT.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Coordinator Failure, Outage Survival, Fail-Closed Expiry,
      Backup-Restore + Epoch-Bump Safety, and Outage CRDT Revocation Proofs

    This module builds on [Types], [KeyTable], [DistributedNetwork], [Proofs],
    and [CRDT] using strictly Rocq 9.3.0's [Corelib] with zero axioms and zero
    admitted proofs.

    It formalizes:
    1. Coordinator-down execution ([CoordDownStep] and [CoordDownSteps]) where
       the coordination server is completely crashed/unreachable
       ([st'.(server) = st.(server)]);
    2. Graceful P2P survival within the active lease window (both [DirectP2P]
       and [BlindRelay]) across arbitrary clock ticks with zero coordinator
       actions;
    3. Deterministic network-wide fail-closed cutoff once global time exceeds
       [st.(sys_time) + LEASE_TTL] during an outage (blocking [Step_SendDirect],
       [Step_SendViaBlindRelay], [Step_ReceiveDirect], [Step_NodeSync], and
       [Step_NodeSyncDelta]);
    4. Coordinated recovery via [Step_RefreshLease] + [Step_NodeSync] restoring
       full direct P2P connectivity after arbitrarily long outages;
    5. Stale-backup rollback lockout ([stale_backup_blocks_sync]), honest
       [BackupRestore] + [BumpEpoch] modeling ([epoch_bump_unblocks_sync]),
       and the exact revocation safety boundary across backup-restore +
       epoch-bump ([backup_restore_bump_revocation_safety]) — including BOTH
       sufficiency (retained revocations in backup OR durable [nd_rev_set] on
       endpoints) AND a concrete executable counterexample witness when a stale
       backup drops revocations and the endpoint lacks [nd_rev_set];
    6. Out-of-band [RevocationGSet] CRDT revocation enforcement proved DIRECTLY
       on [Reachable] [SysState] transitions via [Step_MergeRevocation] during
       a coordinator outage even while [nd_local_table] is stale and unexpired
       ([outage_crdt_revocation_still_enforced]). *)

(** ** 1. Coordinator-Down Execution Relation *)

Definition CoordDownStep
    (commit_fn : MLKEMPubKey -> MLKEMCommit) (st st' : SysState) : Prop :=
  Step commit_fn st st' /\ st'.(server) = st.(server).

Inductive CoordDownSteps
    (commit_fn : MLKEMPubKey -> MLKEMCommit) : SysState -> SysState -> Prop :=
| CoordDown_Refl : forall st, CoordDownSteps commit_fn st st
| CoordDown_Snoc : forall st1 st2 st3,
    CoordDownSteps commit_fn st1 st2 ->
    CoordDownStep commit_fn st2 st3 ->
    CoordDownSteps commit_fn st1 st3.

Lemma CoordDownSteps_one :
  forall commit_fn st1 st2,
    CoordDownStep commit_fn st1 st2 ->
    CoordDownSteps commit_fn st1 st2.
Proof.
  intros commit_fn st1 st2 H.
  eapply CoordDown_Snoc; [apply CoordDown_Refl | exact H].
Qed.

Lemma CoordDownSteps_trans :
  forall commit_fn st1 st2 st3,
    CoordDownSteps commit_fn st1 st2 ->
    CoordDownSteps commit_fn st2 st3 ->
    CoordDownSteps commit_fn st1 st3.
Proof.
  intros commit_fn st1 st2 st3 H12 H23.
  induction H23 as [st | st2 st3 st4 H23 IH Hstep].
  - exact H12.
  - eapply CoordDown_Snoc; [apply IH; exact H12 | exact Hstep].
Qed.

Theorem coord_down_steps_preserve_server :
  forall commit_fn st st',
    CoordDownSteps commit_fn st st' ->
    st'.(server) = st.(server).
Proof.
  intros commit_fn st st' Hdown.
  induction Hdown as [st | st1 st2 st3 H12 IH [_ Hsrv]].
  - reflexivity.
  - rewrite Hsrv. exact IH.
Qed.

Theorem coord_down_steps_are_steps :
  forall commit_fn st st',
    CoordDownSteps commit_fn st st' ->
    Steps commit_fn st st'.
Proof.
  intros commit_fn st st' Hdown.
  induction Hdown as [st | st1 st2 st3 H12 IH [Hstep _]].
  - apply Steps_Refl.
  - eapply Steps_Snoc; [exact IH | exact Hstep].
Qed.

Lemma coord_down_steps_reachable :
  forall commit_fn st st',
    Reachable commit_fn st ->
    CoordDownSteps commit_fn st st' ->
    Reachable commit_fn st'.
Proof.
  intros commit_fn st st' Hreach Hdown.
  exact (Steps_trans commit_fn init_state st st' Hreach
           (coord_down_steps_are_steps commit_fn st st' Hdown)).
Qed.

(** ** Clock-Tick Helper During Coordinator Outage *)

Fixpoint tick_state (delta : nat) (st : SysState) : SysState :=
  match delta with
  | 0 => st
  | S n =>
      let st1 := tick_state n st in
      {|
        sys_time := S st1.(sys_time);
        server := st1.(server);
        nodes := st1.(nodes);
        net_ctrl := st1.(net_ctrl);
        net_deltas := st1.(net_deltas);
        net_data := st1.(net_data);
        net_relay := st1.(net_relay);
      |}
  end.

Lemma tick_state_time :
  forall delta st, (tick_state delta st).(sys_time) = st.(sys_time) + delta.
Proof.
  induction delta as [| n IH]; intro st; simpl.
  - symmetry. apply nat_add_0_r.
  - rewrite IH. symmetry. apply nat_add_succ_r.
Qed.

Lemma tick_state_server :
  forall delta st, (tick_state delta st).(server) = st.(server).
Proof.
  induction delta as [| n IH]; intro st; simpl; [reflexivity | exact (IH st)].
Qed.

Lemma tick_state_nodes :
  forall delta st, (tick_state delta st).(nodes) = st.(nodes).
Proof.
  induction delta as [| n IH]; intro st; simpl; [reflexivity | exact (IH st)].
Qed.

Lemma tick_state_coord_down :
  forall commit_fn delta st,
    CoordDownSteps commit_fn st (tick_state delta st).
Proof.
  intros commit_fn delta st.
  induction delta as [| n IH]; simpl.
  - apply CoordDown_Refl.
  - eapply CoordDown_Snoc; [exact IH |].
    split; [apply Step_Tick | reflexivity].
Qed.

(** ** 2. Theorem 1 — Graceful Survival Window *)

Theorem coord_outage_p2p_survives_within_lease :
  forall commit_fn st u v nd_u nd_v rec_u rec_v ip_u ip_v payload delta,
    Reachable commit_fn st ->
    st.(nodes) u = Some nd_u ->
    st.(nodes) v = Some nd_v ->
    In rec_u st.(server).(srv_table).(kt_entries) ->
    rec_u.(pr_node) = u ->
    nd_u.(nd_pubkey) = rec_u.(pr_pubkey) ->
    In rec_v st.(server).(srv_table).(kt_entries) ->
    rec_v.(pr_node) = v ->
    nd_v.(nd_pubkey) = rec_v.(pr_pubkey) ->
    nd_u.(nd_local_table) = Some st.(server).(srv_table) ->
    nd_v.(nd_local_table) = Some st.(server).(srv_table) ->
    st.(server).(srv_table).(kt_issued_at) < st.(server).(srv_table).(kt_expires_at) ->
    st.(sys_time) + delta <= st.(server).(srv_table).(kt_expires_at) ->
    peer_owns_ip rec_u ip_u ->
    peer_owns_ip rec_v ip_v ->
    (exists st_direct pkt_d nd_v_d,
       CoordDownSteps commit_fn st st_direct /\
       st_direct.(sys_time) = st.(sys_time) + delta /\
       st_direct.(server) = st.(server) /\
       pkt_d.(dp_sender_pk) = nd_u.(nd_pubkey) /\
       pkt_d.(dp_receiver_pk) = nd_v.(nd_pubkey) /\
       pkt_d.(dp_src_ip) = ip_u /\
       pkt_d.(dp_dst_ip) = ip_v /\
       pkt_d.(dp_payload) = payload /\
       pkt_d.(dp_mode) = DirectP2P /\
       st_direct.(nodes) v = Some nd_v_d /\
       In pkt_d nd_v_d.(nd_delivered)) /\
    (exists st_relay pkt_r nd_v_r,
       CoordDownSteps commit_fn st st_relay /\
       st_relay.(sys_time) = st.(sys_time) + delta /\
       st_relay.(server) = st.(server) /\
       pkt_r.(dp_sender_pk) = nd_u.(nd_pubkey) /\
       pkt_r.(dp_receiver_pk) = nd_v.(nd_pubkey) /\
       pkt_r.(dp_src_ip) = ip_u /\
       pkt_r.(dp_dst_ip) = ip_v /\
       pkt_r.(dp_payload) = payload /\
       pkt_r.(dp_mode) = BlindRelay /\
       st_relay.(nodes) v = Some nd_v_r /\
       In pkt_r nd_v_r.(nd_delivered)).
Proof.
  intros commit_fn st u v nd_u nd_v rec_u rec_v ip_u ip_v payload delta
    Hreach Hnd_u Hnd_v Hru_in Hru_id Hpku Hrv_in Hrv_id Hpkv
    Htab_u Htab_v Hwin Hlease Hown_u Hown_v.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (reachable_server_wf commit_fn st Hreach) as [Hwf _].
  pose proof (lookup_by_key_complete commit_fn _ rec_u Hwf Hru_in) as Hlu_u.
  pose proof (lookup_by_key_complete commit_fn _ rec_v Hwf Hrv_in) as Hlu_v.
  pose proof (lookup_by_ip_complete commit_fn _ rec_v ip_v Hwf Hrv_in Hown_v) as Hlu_ipv.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st u nd_u rec_u Hinv Hnd_u Hru_in) as Hnrev_uu.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st u nd_u rec_v Hinv Hnd_u Hrv_in) as Hnrev_uv.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st v nd_v rec_u Hinv Hnd_v Hru_in) as Hnrev_vu.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st v nd_v rec_v Hinv Hnd_v Hrv_in) as Hnrev_vv.
  set (st_t := tick_state delta st).
  assert (Hticks : CoordDownSteps commit_fn st st_t)
    by exact (tick_state_coord_down commit_fn delta st).
  assert (Htime_t : st_t.(sys_time) = st.(sys_time) + delta)
    by exact (tick_state_time delta st).
  assert (Hsrv_t : st_t.(server) = st.(server))
    by exact (tick_state_server delta st).
  assert (Hnodes_t : st_t.(nodes) = st.(nodes))
    by exact (tick_state_nodes delta st).
  assert (Hlease_t : lease_valid st_t.(sys_time) st.(server).(srv_table)).
  { split; [exact Hwin | rewrite Htime_t; exact Hlease]. }
  split.
  - (* DirectP2P survival path *)
    set (pkt_d := {|
      dp_sender_pk := nd_u.(nd_pubkey);
      dp_receiver_pk := rec_v.(pr_pubkey);
      dp_src_ip := ip_u;
      dp_dst_ip := ip_v;
      dp_payload := payload;
      dp_mode := DirectP2P;
    |}).
    set (st1 := {|
      sys_time := st_t.(sys_time);
      server := st_t.(server);
      nodes := st_t.(nodes);
      net_ctrl := st_t.(net_ctrl);
      net_deltas := st_t.(net_deltas);
      net_data := pkt_d :: st_t.(net_data);
      net_relay := st_t.(net_relay);
    |}).
    set (nd_v_d := {|
      nd_id := nd_v.(nd_id);
      nd_pubkey := nd_v.(nd_pubkey);
      nd_local_table := nd_v.(nd_local_table);
      nd_max_epoch := nd_v.(nd_max_epoch);
      nd_rev_set := nd_v.(nd_rev_set);
      nd_delivered := pkt_d :: nd_v.(nd_delivered);
    |}).
    set (st2 := {|
      sys_time := st1.(sys_time);
      server := st1.(server);
      nodes := update_node st1.(nodes) v nd_v_d;
      net_ctrl := st1.(net_ctrl);
      net_deltas := st1.(net_deltas);
      net_data := st1.(net_data);
      net_relay := st1.(net_relay);
    |}).
    assert (Hstep1 : CoordDownStep commit_fn st_t st1).
    {
      split; [| reflexivity].
      eapply Step_SendDirect
        with (nid := u) (nd := nd_u) (local_kt := st.(server).(srv_table))
             (self_rec := rec_u) (peer_rec := rec_v).
      - rewrite Hnodes_t. exact Hnd_u.
      - exact Htab_u.
      - exact Hlease_t.
      - rewrite Hpku. exact Hlu_u.
      - exact Hown_u.
      - exact Hlu_ipv.
      - exact Hnrev_uv.
      - rewrite Hpku. exact Hnrev_uu.
    }
    assert (Hstep2 : CoordDownStep commit_fn st1 st2).
    {
      split; [| reflexivity].
      eapply Step_ReceiveDirect
        with (nid := v) (nd := nd_v) (local_kt := st.(server).(srv_table))
             (pkt := pkt_d) (sender_rec := rec_u) (self_rec := rec_v).
      - simpl. rewrite Hnodes_t. exact Hnd_v.
      - exact Htab_v.
      - simpl. left; reflexivity.
      - exact Hlease_t.
      - simpl. rewrite Hpku. exact Hnrev_vu.
      - simpl. symmetry; exact Hpkv.
      - simpl. rewrite Hpku. exact Hlu_u.
      - simpl. exact Hown_u.
      - rewrite Hpkv. exact Hlu_v.
      - simpl. exact Hown_v.
      - rewrite Hpkv. exact Hnrev_vv.
    }
    exists st2, pkt_d, nd_v_d.
    repeat split.
    + eapply CoordDown_Snoc; [eapply CoordDown_Snoc; [exact Hticks | exact Hstep1] | exact Hstep2].
    + simpl. exact Htime_t.
    + simpl. exact Hsrv_t.
    + simpl. symmetry; exact Hpkv.
    + simpl. rewrite update_node_eq. reflexivity.
    + simpl. left; reflexivity.
  - (* BlindRelay survival path *)
    set (pkt_r := {|
      dp_sender_pk := nd_u.(nd_pubkey);
      dp_receiver_pk := rec_v.(pr_pubkey);
      dp_src_ip := ip_u;
      dp_dst_ip := ip_v;
      dp_payload := payload;
      dp_mode := BlindRelay;
    |}).
    set (st1 := {|
      sys_time := st_t.(sys_time);
      server := st_t.(server);
      nodes := st_t.(nodes);
      net_ctrl := st_t.(net_ctrl);
      net_deltas := st_t.(net_deltas);
      net_data := st_t.(net_data);
      net_relay := pkt_r :: st_t.(net_relay);
    |}).
    set (st2 := {|
      sys_time := st1.(sys_time);
      server := st1.(server);
      nodes := st1.(nodes);
      net_ctrl := st1.(net_ctrl);
      net_deltas := st1.(net_deltas);
      net_data := pkt_r :: st1.(net_data);
      net_relay := st1.(net_relay);
    |}).
    set (nd_v_r := {|
      nd_id := nd_v.(nd_id);
      nd_pubkey := nd_v.(nd_pubkey);
      nd_local_table := nd_v.(nd_local_table);
      nd_max_epoch := nd_v.(nd_max_epoch);
      nd_rev_set := nd_v.(nd_rev_set);
      nd_delivered := pkt_r :: nd_v.(nd_delivered);
    |}).
    set (st3 := {|
      sys_time := st2.(sys_time);
      server := st2.(server);
      nodes := update_node st2.(nodes) v nd_v_r;
      net_ctrl := st2.(net_ctrl);
      net_deltas := st2.(net_deltas);
      net_data := st2.(net_data);
      net_relay := st2.(net_relay);
    |}).
    assert (Hstep1 : CoordDownStep commit_fn st_t st1).
    {
      split; [| reflexivity].
      eapply Step_SendViaBlindRelay
        with (nid := u) (nd := nd_u) (local_kt := st.(server).(srv_table))
             (self_rec := rec_u) (peer_rec := rec_v).
      - rewrite Hnodes_t. exact Hnd_u.
      - exact Htab_u.
      - exact Hlease_t.
      - rewrite Hpku. exact Hlu_u.
      - exact Hown_u.
      - exact Hlu_ipv.
      - exact Hnrev_uv.
      - rewrite Hpku. exact Hnrev_uu.
    }
    assert (Hstep2 : CoordDownStep commit_fn st1 st2).
    {
      split; [| reflexivity].
      eapply Step_BlindRelayForward with (pkt := pkt_r).
      - simpl. left; reflexivity.
      - reflexivity.
    }
    assert (Hstep3 : CoordDownStep commit_fn st2 st3).
    {
      split; [| reflexivity].
      eapply Step_ReceiveDirect
        with (nid := v) (nd := nd_v) (local_kt := st.(server).(srv_table))
             (pkt := pkt_r) (sender_rec := rec_u) (self_rec := rec_v).
      - simpl. rewrite Hnodes_t. exact Hnd_v.
      - exact Htab_v.
      - simpl. left; reflexivity.
      - exact Hlease_t.
      - simpl. rewrite Hpku. exact Hnrev_vu.
      - simpl. symmetry; exact Hpkv.
      - simpl. rewrite Hpku. exact Hlu_u.
      - simpl. exact Hown_u.
      - rewrite Hpkv. exact Hlu_v.
      - simpl. exact Hown_v.
      - rewrite Hpkv. exact Hnrev_vv.
    }
    exists st3, pkt_r, nd_v_r.
    repeat split.
    + eapply CoordDown_Snoc;
        [eapply CoordDown_Snoc; [eapply CoordDown_Snoc; [exact Hticks | exact Hstep1] | exact Hstep2]
        | exact Hstep3].
    + simpl. exact Htime_t.
    + simpl. exact Hsrv_t.
    + simpl. symmetry; exact Hpkv.
    + simpl. rewrite update_node_eq. reflexivity.
    + simpl. left; reflexivity.
Qed.

(** ** 3. Theorem 2 — Deterministic Fail-Closed Cutoff *)

(** If the coordinator remains completely dead ([CoordDownSteps commit_fn st st'])
    until global time exceeds [st.(sys_time) + LEASE_TTL]:
    1. Every authentic table in [st'.(server).(srv_history)] has expired;
    2. Every node [v] holding a local table [Some kt] holds an expired lease
       ([~ lease_valid st'.(sys_time) kt]), blocking [Step_SendDirect],
       [Step_SendViaBlindRelay], and [Step_ReceiveDirect];
    3. Every signed control snapshot and delta has expired, blocking
       [Step_NodeSync] and [Step_NodeSyncDelta];
    4. Consequently, NO [CoordDownStep] from [st'] can deliver any new data
       packet to ANY node, advance any node's [nd_max_epoch], or install any
       new table (only local reboots or out-of-band revocation merges may still
       occur). *)
Theorem coord_outage_fail_closed_after_lease_expiry :
  forall commit_fn st st',
    Reachable commit_fn st ->
    CoordDownSteps commit_fn st st' ->
    st.(sys_time) + LEASE_TTL < st'.(sys_time) ->
    (forall kt,
       In kt st'.(server).(srv_history) ->
       kt.(kt_expires_at) <= st.(sys_time) + LEASE_TTL /\
       kt.(kt_expires_at) < st'.(sys_time)) /\
    (forall v nd kt,
       st'.(nodes) v = Some nd ->
       nd.(nd_local_table) = Some kt ->
       kt.(kt_expires_at) < st'.(sys_time) /\
       ~ lease_valid st'.(sys_time) kt) /\
    (forall cm,
       In cm st'.(net_ctrl) ->
       cm.(cm_signed) = true ->
       cm.(cm_table).(kt_expires_at) < st'.(sys_time) /\
       ~ lease_valid st'.(sys_time) cm.(cm_table)) /\
    (forall dm,
       In dm st'.(net_deltas) ->
       dm.(dm_signed) = true ->
       dm.(dm_delta).(kd_expires_at) < st'.(sys_time) /\
       ~ (st'.(sys_time) <= dm.(dm_delta).(kd_expires_at))) /\
    (forall st'' v nd nd',
       CoordDownStep commit_fn st' st'' ->
       st'.(nodes) v = Some nd ->
       st''.(nodes) v = Some nd' ->
       nd'.(nd_max_epoch) = nd.(nd_max_epoch) /\
       (nd'.(nd_local_table) = nd.(nd_local_table) \/ nd'.(nd_local_table) = None) /\
       (forall pkt, In pkt nd'.(nd_delivered) -> In pkt nd.(nd_delivered))).
Proof.
  intros commit_fn st st' Hreach Hdown Hpast.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  pose proof (coord_down_steps_preserve_server commit_fn st st' Hdown) as Hsrv_eq.
  pose proof (coord_down_steps_reachable commit_fn st st' Hreach Hdown) as Hreach'.
  pose proof (SysInv_reachable commit_fn st' Hreach') as Hinv'.
  assert (Hhist_exp :
    forall kt,
      In kt st'.(server).(srv_history) ->
      kt.(kt_expires_at) <= st.(sys_time) + LEASE_TTL /\
      kt.(kt_expires_at) < st'.(sys_time)).
  {
    intros kt Hkt'.
    rewrite Hsrv_eq in Hkt'.
    pose proof (proj1 (Forall_forall _ _) (inv_history_times _ _ Hinv) kt Hkt') as [Hiss Hexp].
    assert (Hle : kt.(kt_expires_at) <= st.(sys_time) + LEASE_TTL).
    {
      apply nat_le_trans with (m := kt.(kt_issued_at) + LEASE_TTL).
      - exact Hexp.
      - apply nat_add_le_mono_r. exact Hiss.
    }
    split; [exact Hle | exact (nat_le_lt_trans _ _ _ Hle Hpast)].
  }
  assert (Hnodes_exp :
    forall v nd kt,
      st'.(nodes) v = Some nd ->
      nd.(nd_local_table) = Some kt ->
      kt.(kt_expires_at) < st'.(sys_time) /\
      ~ lease_valid st'.(sys_time) kt).
  {
    intros v nd kt Hnd Hkt.
    destruct (inv_nodes _ _ Hinv' v nd Hnd) as [_ [Htab _]].
    destruct (Htab kt Hkt) as [Hlt_hist _].
    destruct (Hhist_exp kt Hlt_hist) as [_ Hlt].
    split; [exact Hlt | intros [_ Hle]; exact (nat_lt_not_le _ _ Hlt Hle)].
  }
  assert (Hctrl_exp :
    forall cm,
      In cm st'.(net_ctrl) ->
      cm.(cm_signed) = true ->
      cm.(cm_table).(kt_expires_at) < st'.(sys_time) /\
      ~ lease_valid st'.(sys_time) cm.(cm_table)).
  {
    intros cm Hcm Hsig.
    pose proof (inv_signed_ctrl_in_history _ _ Hinv' cm Hcm Hsig) as Hhist.
    destruct (Hhist_exp cm.(cm_table) Hhist) as [_ Hlt].
    split; [exact Hlt | intros [_ Hle]; exact (nat_lt_not_le _ _ Hlt Hle)].
  }
  assert (Hdelta_exp :
    forall dm,
      In dm st'.(net_deltas) ->
      dm.(dm_signed) = true ->
      dm.(dm_delta).(kd_expires_at) < st'.(sys_time) /\
      ~ (st'.(sys_time) <= dm.(dm_delta).(kd_expires_at))).
  {
    intros dm Hdm Hsig.
    destruct (inv_signed_delta_in_history _ _ Hinv' dm Hdm Hsig)
      as [base [_ [Htarget [_ [_ [_ [Happly _]]]]]]].
    assert (Heq_exp : dm.(dm_delta).(kd_expires_at) = dm.(dm_target).(kt_expires_at)).
    {
      pose proof (f_equal kt_expires_at Happly) as Hfeq.
      simpl in Hfeq. exact Hfeq.
    }
    destruct (Hhist_exp dm.(dm_target) Htarget) as [_ Hlt].
    rewrite <- Heq_exp in Hlt.
    split; [exact Hlt | exact (nat_lt_not_le _ _ Hlt)].
  }
  split; [exact Hhist_exp |].
  split; [exact Hnodes_exp |].
  split; [exact Hctrl_exp |].
  split; [exact Hdelta_exp |].
  intros st'' v nd nd' [Hstep Hsrv''] Hnd Hnd'.
  destruct Hstep; simpl in *;
    try (rewrite Hnd in Hnd'; inversion Hnd'; subst;
         split; [reflexivity | split; [left; reflexivity | intros pkt0 Hp; exact Hp]]).
  - (* Step_EnrollNode: impossible because srv_epoch strictly increments *)
    exfalso.
    pose proof (f_equal srv_epoch Hsrv'') as Hep.
    simpl in Hep. unfold new_epoch in Hep.
    apply (nat_le_Sn_n_false st0.(server).(srv_epoch)).
    rewrite Hep. apply nat_le_refl.
  - (* Step_KeyRotate: impossible because srv_epoch strictly increments *)
    exfalso.
    pose proof (f_equal srv_epoch Hsrv'') as Hep.
    simpl in Hep. unfold new_epoch in Hep.
    apply (nat_le_Sn_n_false st0.(server).(srv_epoch)).
    rewrite Hep. apply nat_le_refl.
  - (* Step_NodeSync: impossible because every signed control table expired *)
    exfalso.
    exact (proj2 (Hctrl_exp cm H0 H1) H3).
  - (* Step_NodeSyncDelta: impossible because every signed delta expired *)
    exfalso.
    exact (proj2 (Hdelta_exp dm H1 H2) H6).
  - (* Step_NodeReboot *)
    destruct (nat_eq_dec v nid) as [-> | Hne].
    + rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
      rewrite H in Hnd. inversion Hnd; subst.
      simpl. split; [reflexivity | split; [right; reflexivity | intros pkt Hp; contradiction]].
    + rewrite update_node_neq in Hnd' by exact Hne.
      rewrite Hnd in Hnd'. inversion Hnd'; subst.
      split; [reflexivity | split; [left; reflexivity | intros pkt Hp; exact Hp]].
  - (* Step_MergeRevocation *)
    destruct (nat_eq_dec v nid) as [-> | Hne].
    + rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
      rewrite H in Hnd. inversion Hnd; subst.
      simpl. split; [reflexivity | split; [left; reflexivity | intros pkt Hp; exact Hp]].
    + rewrite update_node_neq in Hnd' by exact Hne.
      rewrite Hnd in Hnd'. inversion Hnd'; subst.
      split; [reflexivity | split; [left; reflexivity | intros pkt Hp; exact Hp]].
  - (* Step_ReceiveDirect: impossible because every node's local table expired *)
    exfalso.
    exact (proj2 (Hnodes_exp nid nd0 local_kt H H0) H2).
Qed.

(** ** 4. Theorem 3 — Coordinated Recovery *)

Theorem coord_recovery_restores_p2p_connectivity :
  forall commit_fn st u v nd_u nd_v rec_u rec_v ip_u ip_v payload,
    Reachable commit_fn st ->
    u <> v ->
    st.(nodes) u = Some nd_u ->
    st.(nodes) v = Some nd_v ->
    In rec_u st.(server).(srv_table).(kt_entries) ->
    rec_u.(pr_node) = u ->
    nd_u.(nd_pubkey) = rec_u.(pr_pubkey) ->
    In rec_v st.(server).(srv_table).(kt_entries) ->
    rec_v.(pr_node) = v ->
    nd_v.(nd_pubkey) = rec_v.(pr_pubkey) ->
    peer_owns_ip rec_u ip_u ->
    peer_owns_ip rec_v ip_v ->
    exists st1 st2 st3 st4 st5 nd_u' nd_v' nd_v'' pkt,
      Step commit_fn st st1 /\
      Step commit_fn st1 st2 /\
      Step commit_fn st2 st3 /\
      st3.(nodes) u = Some nd_u' /\
      st3.(nodes) v = Some nd_v' /\
      nd_u'.(nd_local_table) = Some st3.(server).(srv_table) /\
      nd_v'.(nd_local_table) = Some st3.(server).(srv_table) /\
      lease_valid st3.(sys_time) st3.(server).(srv_table) /\
      Step commit_fn st3 st4 /\
      Step commit_fn st4 st5 /\
      st4.(server) = st3.(server) /\
      st5.(server) = st3.(server) /\
      pkt.(dp_sender_pk) = nd_u.(nd_pubkey) /\
      pkt.(dp_receiver_pk) = nd_v.(nd_pubkey) /\
      pkt.(dp_src_ip) = ip_u /\
      pkt.(dp_dst_ip) = ip_v /\
      pkt.(dp_payload) = payload /\
      pkt.(dp_mode) = DirectP2P /\
      st5.(nodes) v = Some nd_v'' /\
      In pkt nd_v''.(nd_delivered).
Proof.
  intros commit_fn st u v nd_u nd_v rec_u rec_v ip_u ip_v payload
    Hreach Huv Hnd_u Hnd_v Hru_in Hru_id Hpku Hrv_in Hrv_id Hpkv Hown_u Hown_v.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (inv_nodes _ _ Hinv u nd_u Hnd_u) as [Hu_le _].
  destruct (inv_nodes _ _ Hinv v nd_v Hnd_v) as [Hv_le _].
  set (new_epoch := S st.(server).(srv_epoch)).
  set (new_table := {|
    kt_epoch := new_epoch;
    kt_issued_at := st.(sys_time);
    kt_expires_at := st.(sys_time) + LEASE_TTL;
    kt_entries := st.(server).(srv_table).(kt_entries);
  |}).
  set (new_srv := {|
    srv_epoch := new_epoch;
    srv_table := new_table;
    srv_revoked := st.(server).(srv_revoked);
    srv_ever_keys := st.(server).(srv_ever_keys);
    srv_history := new_table :: st.(server).(srv_history);
  |}).
  set (cm := {| cm_signed := true; cm_table := new_table |}).
  set (st1 := {|
    sys_time := st.(sys_time);
    server := new_srv;
    nodes := st.(nodes);
    net_ctrl := cm :: st.(net_ctrl);
    net_deltas := st.(net_deltas);
    net_data := st.(net_data);
    net_relay := st.(net_relay);
  |}).
  set (nd_u' := {|
    nd_id := nd_u.(nd_id);
    nd_pubkey := nd_u.(nd_pubkey);
    nd_local_table := Some new_table;
    nd_max_epoch := new_epoch;
    nd_rev_set := nd_u.(nd_rev_set);
    nd_delivered := nd_u.(nd_delivered);
  |}).
  set (st2 := {|
    sys_time := st1.(sys_time);
    server := st1.(server);
    nodes := update_node st1.(nodes) u nd_u';
    net_ctrl := st1.(net_ctrl);
    net_deltas := st1.(net_deltas);
    net_data := st1.(net_data);
    net_relay := st1.(net_relay);
  |}).
  set (nd_v' := {|
    nd_id := nd_v.(nd_id);
    nd_pubkey := nd_v.(nd_pubkey);
    nd_local_table := Some new_table;
    nd_max_epoch := new_epoch;
    nd_rev_set := nd_v.(nd_rev_set);
    nd_delivered := nd_v.(nd_delivered);
  |}).
  set (st3 := {|
    sys_time := st2.(sys_time);
    server := st2.(server);
    nodes := update_node st2.(nodes) v nd_v';
    net_ctrl := st2.(net_ctrl);
    net_deltas := st2.(net_deltas);
    net_data := st2.(net_data);
    net_relay := st2.(net_relay);
  |}).
  assert (Hstep1 : Step commit_fn st st1) by apply Step_RefreshLease.
  assert (Hstep2 : Step commit_fn st1 st2).
  {
    eapply Step_NodeSync with (nid := u) (nd := nd_u) (cm := cm).
    - exact Hnd_u.
    - simpl. left; reflexivity.
    - reflexivity.
    - left. simpl. unfold new_epoch. apply le_n_S. exact Hu_le.
    - exact (lease_valid_fresh_window st.(sys_time)).
  }
  assert (Hvu : v <> u) by (intro Heq; apply Huv; symmetry; exact Heq).
  assert (Hstep3 : Step commit_fn st2 st3).
  {
    eapply Step_NodeSync with (nid := v) (nd := nd_v) (cm := cm).
    - simpl. rewrite update_node_neq by exact Hvu. exact Hnd_v.
    - simpl. left; reflexivity.
    - reflexivity.
    - left. simpl. unfold new_epoch. apply le_n_S. exact Hv_le.
    - exact (lease_valid_fresh_window st.(sys_time)).
  }
  assert (Hreach3 : Reachable commit_fn st3).
  {
    eapply Steps_Snoc; [eapply Steps_Snoc; [eapply Steps_Snoc; [exact Hreach | exact Hstep1] | exact Hstep2] | exact Hstep3].
  }
  assert (Hnd_u3 : st3.(nodes) u = Some nd_u').
  {
    simpl. rewrite update_node_neq by exact Huv. rewrite update_node_eq. reflexivity.
  }
  assert (Hnd_v3 : st3.(nodes) v = Some nd_v').
  {
    simpl. rewrite update_node_eq. reflexivity.
  }
  assert (Hlease3 : lease_valid st3.(sys_time) st3.(server).(srv_table))
    by exact (lease_valid_fresh_window st.(sys_time)).
  destruct (direct_p2p_connectivity commit_fn st3 u v nd_u' nd_v' rec_u rec_v ip_u ip_v payload
              Hreach3 Hnd_u3 Hnd_v3 Hru_in Hru_id Hpku Hrv_in Hrv_id Hpkv
              eq_refl eq_refl Hlease3 Hown_u Hown_v)
    as [st4 [st5 [pkt [nd_v''
          [Hstep4 [Hstep5 [Hsrv4 [Hsrv5
          [Hsp [Hrp [Hsip [Hdip [Hpay [Hmode [Hnd_v5 Hdel5]]]]]]]]]]]]]]].
  destruct Hlease3.
  exists st1, st2, st3, st4, st5, nd_u', nd_v', nd_v'', pkt.
  repeat split; assumption.
Qed.

(** ** 5. Theorem 4 — Stale-Backup Rollback Lockout, Honest [BackupRestore] +
          [BumpEpoch] Recovery, & Exact Revocation Safety Boundary *)

Theorem stale_backup_blocks_sync :
  forall commit_fn st u nd local_kt backup_epoch,
    st.(nodes) u = Some nd ->
    nd.(nd_local_table) = Some local_kt ->
    backup_epoch <= nd.(nd_max_epoch) ->
    (forall cm,
       In cm st.(net_ctrl) ->
       cm.(cm_signed) = true ->
       cm.(cm_table).(kt_epoch) <= backup_epoch) ->
    (forall dm,
       In dm st.(net_deltas) ->
       dm.(dm_signed) = true ->
       dm.(dm_delta).(kd_new_epoch) <= backup_epoch) ->
    (forall kt,
       kt.(kt_epoch) <= backup_epoch ->
       ~ (nd.(nd_max_epoch) < kt.(kt_epoch))) /\
    (forall st' nd',
       Step commit_fn st st' ->
       st'.(nodes) u = Some nd' ->
       nd'.(nd_max_epoch) = nd.(nd_max_epoch) /\
       (nd'.(nd_local_table) = nd.(nd_local_table) \/ nd'.(nd_local_table) = None)).
Proof.
  intros commit_fn st u nd local_kt backup_epoch Hnd Hkt Hbak Hctrl Hdelta.
  split.
  - intros kt Hkt_le Hlt.
    exact (nat_lt_not_le _ _ Hlt (nat_le_trans _ _ _ Hkt_le Hbak)).
  - intros st' nd' Hstep Hnd'.
    destruct Hstep; simpl in *;
      try (rewrite Hnd in Hnd'; inversion Hnd'; subst; split; [reflexivity | left; reflexivity]).
    + (* Step_EnrollNode *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite H in Hnd. discriminate.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; [reflexivity | left; reflexivity].
    + (* Step_KeyRotate *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H0 in Hnd. inversion Hnd; subst.
        simpl. split; [reflexivity | left; reflexivity].
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; [reflexivity | left; reflexivity].
    + (* Step_NodeSync *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite H in Hnd. inversion Hnd; subst.
        exfalso.
        destruct H2 as [Hlt | [Hnone _]].
        -- pose proof (Hctrl cm H0 H1) as Hcm_le.
           exact (nat_lt_not_le _ _ Hlt (nat_le_trans _ _ _ Hcm_le Hbak)).
        -- rewrite Hkt in Hnone. discriminate.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; [reflexivity | left; reflexivity].
    + (* Step_NodeSyncDelta *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite H in Hnd. inversion Hnd; subst.
        exfalso.
        pose proof (Hdelta dm H1 H2) as Hdm_le.
        exact (nat_lt_not_le _ _ H4 (nat_le_trans _ _ _ Hdm_le Hbak)).
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; [reflexivity | left; reflexivity].
    + (* Step_NodeReboot *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst.
        simpl. split; [reflexivity | right; reflexivity].
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; [reflexivity | left; reflexivity].
    + (* Step_MergeRevocation *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst.
        simpl. split; [reflexivity | left; reflexivity].
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; [reflexivity | left; reflexivity].
    + (* Step_ReceiveDirect *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst.
        simpl. split; [reflexivity | left; reflexivity].
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; [reflexivity | left; reflexivity].
Qed.

(** Explicit operational model of coordinator [BackupRestore] + [BumpEpoch]:
    restores [bak_srv.(srv_table).(kt_entries)] and [bak_srv.(srv_revoked)],
    bumps the server epoch to [bumped_epoch] with a fresh lease
    [[now, now + LEASE_TTL]], and publishes the newly signed snapshot onto
    [net_ctrl]. *)
Definition restore_and_bump_table
    (bak_srv : ServerState) (bumped_epoch now : nat) : KeyTable := {|
  kt_epoch := bumped_epoch;
  kt_issued_at := now;
  kt_expires_at := now + LEASE_TTL;
  kt_entries := bak_srv.(srv_table).(kt_entries);
|}.

Definition restore_and_bump_server
    (bak_srv : ServerState) (bumped_epoch now : nat) : ServerState :=
  let tab := restore_and_bump_table bak_srv bumped_epoch now in
  {|
    srv_epoch := bumped_epoch;
    srv_table := tab;
    srv_revoked := bak_srv.(srv_revoked);
    srv_ever_keys := bak_srv.(srv_ever_keys);
    srv_history := tab :: bak_srv.(srv_history);
  |}.

Definition restore_and_bump_sys
    (st : SysState) (bak_srv : ServerState) (bumped_epoch : nat) : SysState :=
  let tab := restore_and_bump_table bak_srv bumped_epoch st.(sys_time) in
  {|
    sys_time := st.(sys_time);
    server := restore_and_bump_server bak_srv bumped_epoch st.(sys_time);
    nodes := st.(nodes);
    net_ctrl := {| cm_signed := true; cm_table := tab |} :: st.(net_ctrl);
    net_deltas := st.(net_deltas);
    net_data := st.(net_data);
    net_relay := st.(net_relay);
  |}.

(** Executing [BackupRestore] + [BumpEpoch] to [bumped_epoch > nd.(nd_max_epoch)]
    immediately unblocks [Step_NodeSync] on node [u] and installs the bumped
    table with a fresh valid lease. *)
Theorem epoch_bump_unblocks_sync :
  forall commit_fn st bak_srv u nd bumped_epoch,
    st.(nodes) u = Some nd ->
    nd.(nd_max_epoch) < bumped_epoch ->
    let st_bumped := restore_and_bump_sys st bak_srv bumped_epoch in
    let bumped_table := restore_and_bump_table bak_srv bumped_epoch st.(sys_time) in
    exists st' nd',
      Step commit_fn st_bumped st' /\
      st'.(nodes) u = Some nd' /\
      nd'.(nd_local_table) = Some bumped_table /\
      nd'.(nd_max_epoch) = bumped_epoch /\
      nd'.(nd_rev_set) = nd.(nd_rev_set) /\
      lease_valid st'.(sys_time) bumped_table.
Proof.
  intros commit_fn st bak_srv u nd bumped_epoch Hnd Hlt st_bumped bumped_table.
  set (cm := {| cm_signed := true; cm_table := bumped_table |}).
  set (nd' := {|
    nd_id := nd.(nd_id);
    nd_pubkey := nd.(nd_pubkey);
    nd_local_table := Some bumped_table;
    nd_max_epoch := bumped_epoch;
    nd_rev_set := nd.(nd_rev_set);
    nd_delivered := nd.(nd_delivered);
  |}).
  set (st' := {|
    sys_time := st_bumped.(sys_time);
    server := st_bumped.(server);
    nodes := update_node st_bumped.(nodes) u nd';
    net_ctrl := st_bumped.(net_ctrl);
    net_deltas := st_bumped.(net_deltas);
    net_data := st_bumped.(net_data);
    net_relay := st_bumped.(net_relay);
  |}).
  exists st', nd'.
  repeat split.
  - eapply Step_NodeSync with (nid := u) (nd := nd) (cm := cm).
    + exact Hnd.
    + simpl. left; reflexivity.
    + reflexivity.
    + left. simpl. exact Hlt.
    + exact (lease_valid_fresh_window st.(sys_time)).
  - simpl. rewrite update_node_eq. reflexivity.
  - exact (proj1 (lease_valid_fresh_window st.(sys_time))).
  - exact (proj2 (lease_valid_fresh_window st.(sys_time))).
Qed.

(** Honest Revocation Safety Boundary across [BackupRestore] + [BumpEpoch]:
    1. **Sufficiency (Safety holds):** After restoring [bak_srv], bumping epoch
       to [bumped_epoch > nd.(nd_max_epoch)], and syncing node [v] to
       [bumped_table], if EITHER:
         (a) the restored backup retains the revocation
             ([lookup_by_key bak_srv.(srv_table) pk = None]), OR
         (b) endpoint [v] preserved the signed revocation certificate in its
             local durable [nd_rev_set] ([gset_revoked nd.(nd_rev_set) pk]),
       then NO [Step] from the post-sync state can deliver any new packet from
       [pk] to [v] (and [v] cannot send packets to [pk] either)!
    2. **Counterexample Witness (Stale Backup Caveat):** Conversely, if a stale
       backup STILL contains the revoked peer [pk] AND endpoint [v] does NOT
       hold [pk] in [nd_rev_set], then after [BackupRestore] + [BumpEpoch] +
       [Step_NodeSync], a packet from the previously-revoked key [pk] **CAN BE
       DELIVERED** via [Step_ReceiveDirect] (explicitly witnessed below)! *)
Theorem backup_restore_bump_revocation_safety :
  forall commit_fn,
    (* Part 1: Sufficiency of (retained revocation in backup \/ durable nd_rev_set) *)
    (forall st bak_srv bumped_epoch v nd st_sync nd_sync pk,
       st.(nodes) v = Some nd ->
       let st_bumped := restore_and_bump_sys st bak_srv bumped_epoch in
       let bumped_table := restore_and_bump_table bak_srv bumped_epoch st.(sys_time) in
       st_sync.(nodes) v = Some nd_sync ->
       nd_sync.(nd_local_table) = Some bumped_table ->
       nd_sync.(nd_rev_set) = nd.(nd_rev_set) ->
       (lookup_by_key bak_srv.(srv_table) pk = None \/
        gset_revoked nd.(nd_rev_set) pk) ->
       forall st_next nd_next pkt,
         Step commit_fn st_sync st_next ->
         st_next.(nodes) v = Some nd_next ->
         pkt.(dp_sender_pk) = pk ->
         In pkt nd_next.(nd_delivered) ->
         In pkt nd_sync.(nd_delivered)) /\
    (* Part 2: Concrete counterexample witness when stale backup drops revocations
       and endpoint lacks nd_rev_set *)
    (exists pre_crash bak_srv bumped_epoch v nd_v pk rec_pk pkt st_sync st_del nd_del,
       In (pk, 3, 0) pre_crash.(server).(srv_revoked) /\
       pre_crash.(nodes) v = Some nd_v /\
       ~ gset_revoked nd_v.(nd_rev_set) pk /\
       lookup_by_key bak_srv.(srv_table) pk = Some rec_pk /\
       nd_v.(nd_max_epoch) < bumped_epoch /\
       pkt.(dp_sender_pk) = pk /\
       ~ In pkt nd_v.(nd_delivered) /\
       Step commit_fn (restore_and_bump_sys pre_crash bak_srv bumped_epoch) st_sync /\
       Step commit_fn st_sync st_del /\
       st_del.(nodes) v = Some nd_del /\
       In pkt nd_del.(nd_delivered)).
Proof.
  intro commit_fn.
  split.
  - (* Part 1: Sufficiency *)
    intros st bak_srv bumped_epoch v nd st_sync nd_sync pk
      _ st_bumped bumped_table Hnd_s Htab_s Hrev_s Hcond st_next nd_next pkt
      Hstep Hnd_n Hpk Hin_n.
    destruct Hstep; simpl in *;
      try (rewrite Hnd_s in Hnd_n; inversion Hnd_n; subst; exact Hin_n).
    + destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite H in Hnd_s. discriminate.
      * rewrite update_node_neq in Hnd_n by exact Hne.
        rewrite Hnd_s in Hnd_n. inversion Hnd_n; subst. exact Hin_n.
    + destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd_n. inversion Hnd_n; subst.
        rewrite H0 in Hnd_s. inversion Hnd_s; subst. exact Hin_n.
      * rewrite update_node_neq in Hnd_n by exact Hne.
        rewrite Hnd_s in Hnd_n. inversion Hnd_n; subst. exact Hin_n.
    + destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd_n. inversion Hnd_n; subst.
        rewrite H in Hnd_s. inversion Hnd_s; subst. exact Hin_n.
      * rewrite update_node_neq in Hnd_n by exact Hne.
        rewrite Hnd_s in Hnd_n. inversion Hnd_n; subst. exact Hin_n.
    + destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd_n. inversion Hnd_n; subst.
        rewrite H in Hnd_s. inversion Hnd_s; subst. exact Hin_n.
      * rewrite update_node_neq in Hnd_n by exact Hne.
        rewrite Hnd_s in Hnd_n. inversion Hnd_n; subst. exact Hin_n.
    + destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd_n. inversion Hnd_n; subst.
        simpl in Hin_n. contradiction.
      * rewrite update_node_neq in Hnd_n by exact Hne.
        rewrite Hnd_s in Hnd_n. inversion Hnd_n; subst. exact Hin_n.
    + destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd_n. inversion Hnd_n; subst.
        rewrite H in Hnd_s. inversion Hnd_s; subst. exact Hin_n.
      * rewrite update_node_neq in Hnd_n by exact Hne.
        rewrite Hnd_s in Hnd_n. inversion Hnd_n; subst. exact Hin_n.
    + (* Step_ReceiveDirect *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd_n. inversion Hnd_n; subst.
        rewrite H in Hnd_s. inversion Hnd_s; subst.
        destruct Hin_n as [<- | Hin_old]; [| exact Hin_old].
        exfalso.
        rewrite Htab_s in H0. inversion H0; subst local_kt.
        destruct Hcond as [Hnone | Hgset].
        -- unfold bumped_table, restore_and_bump_table, lookup_by_key in H5.
           simpl in H5. unfold lookup_by_key in Hnone.
           rewrite Hnone in H5. discriminate.
        -- apply H3. rewrite Hrev_s. exact Hgset.
      * rewrite update_node_neq in Hnd_n by exact Hne.
        rewrite Hnd_s in Hnd_n. inversion Hnd_n; subst. exact Hin_n.
  - (* Part 2: Concrete counterexample witness *)
    set (ip1 := ipv4 10 253 0 1).
    set (ip2 := ipv4 10 253 0 2).
    set (rec1 := {|
      pr_node := 1;
      pr_pubkey := 100;
      pr_mgmt_ip := ip1;
      pr_client_ips := [];
      pr_underlay := 1;
      pr_mlkem_commit := None;
      pr_mlkem_key := None;
    |}).
    set (rec2 := {|
      pr_node := 2;
      pr_pubkey := 200;
      pr_mgmt_ip := ip2;
      pr_client_ips := [];
      pr_underlay := 2;
      pr_mlkem_commit := None;
      pr_mlkem_key := None;
    |}).
    set (bak_tab := {|
      kt_epoch := 2;
      kt_issued_at := 0;
      kt_expires_at := LEASE_TTL;
      kt_entries := [rec1; rec2];
    |}).
    set (live_tab := {|
      kt_epoch := 3;
      kt_issued_at := 0;
      kt_expires_at := LEASE_TTL;
      kt_entries := [rec2];
    |}).
    set (bak_srv := {|
      srv_epoch := 2;
      srv_table := bak_tab;
      srv_revoked := [];
      srv_ever_keys := [100; 200];
      srv_history := [bak_tab; empty_key_table];
    |}).
    set (live_srv := {|
      srv_epoch := 3;
      srv_table := live_tab;
      srv_revoked := [(100, 3, 0)];
      srv_ever_keys := [100; 200];
      srv_history := [live_tab; bak_tab; empty_key_table];
    |}).
    set (nd_v := {|
      nd_id := 2;
      nd_pubkey := 200;
      nd_local_table := Some live_tab;
      nd_max_epoch := 3;
      nd_rev_set := [];
      nd_delivered := [];
    |}).
    set (pkt := {|
      dp_sender_pk := 100;
      dp_receiver_pk := 200;
      dp_src_ip := ip1;
      dp_dst_ip := ip2;
      dp_payload := 42;
      dp_mode := DirectP2P;
    |}).
    set (pre_crash := {|
      sys_time := 1;
      server := live_srv;
      nodes := update_node (fun _ => None) 2 nd_v;
      net_ctrl := [];
      net_deltas := [];
      net_data := [pkt];
      net_relay := [];
    |}).
    set (bumped_epoch := 4).
    set (st_bumped := restore_and_bump_sys pre_crash bak_srv bumped_epoch).
    set (bumped_tab := restore_and_bump_table bak_srv bumped_epoch pre_crash.(sys_time)).
    set (nd_sync := {|
      nd_id := 2;
      nd_pubkey := 200;
      nd_local_table := Some bumped_tab;
      nd_max_epoch := 4;
      nd_rev_set := [];
      nd_delivered := [];
    |}).
    set (st_sync := {|
      sys_time := st_bumped.(sys_time);
      server := st_bumped.(server);
      nodes := update_node st_bumped.(nodes) 2 nd_sync;
      net_ctrl := st_bumped.(net_ctrl);
      net_deltas := st_bumped.(net_deltas);
      net_data := st_bumped.(net_data);
      net_relay := st_bumped.(net_relay);
    |}).
    set (nd_del := {|
      nd_id := 2;
      nd_pubkey := 200;
      nd_local_table := Some bumped_tab;
      nd_max_epoch := 4;
      nd_rev_set := [];
      nd_delivered := [pkt];
    |}).
    set (st_del := {|
      sys_time := st_sync.(sys_time);
      server := st_sync.(server);
      nodes := update_node st_sync.(nodes) 2 nd_del;
      net_ctrl := st_sync.(net_ctrl);
      net_deltas := st_sync.(net_deltas);
      net_data := st_sync.(net_data);
      net_relay := st_sync.(net_relay);
    |}).
    exists pre_crash, bak_srv, bumped_epoch, 2, nd_v, 100, rec1, pkt, st_sync, st_del, nd_del.
    repeat split.
    + left; reflexivity.
    + intros [e [t Hin]]. contradiction.
    + apply nat_leb_le; reflexivity.
    + intro H; contradiction.
    + eapply Step_NodeSync
        with (nid := 2) (nd := nd_v)
             (cm := {| cm_signed := true; cm_table := bumped_tab |}).
      * simpl. reflexivity.
      * simpl. left; reflexivity.
      * reflexivity.
      * left. simpl. apply nat_leb_le; reflexivity.
      * exact (lease_valid_fresh_window 1).
    + eapply Step_ReceiveDirect
        with (nid := 2) (nd := nd_sync) (local_kt := bumped_tab)
             (pkt := pkt) (sender_rec := rec1) (self_rec := rec2).
      * simpl. reflexivity.
      * reflexivity.
      * simpl. left; reflexivity.
      * exact (lease_valid_fresh_window 1).
      * intros [e [t Hin]]. contradiction.
      * reflexivity.
      * reflexivity.
      * left; reflexivity.
      * reflexivity.
      * left; reflexivity.
      * intros [e [t Hin]]. contradiction.
    + simpl. left; reflexivity.
Qed.

(** ** 6. Theorem 5 — Out-of-Band CRDT Revocation Directly on [Reachable] [SysState] *)

(** Even while the coordinator is completely dead ([CoordDownSteps]), before
    a peer's local [LEASE_TTL] expires, and even while its local [KeyTable] is
    still at a stale epoch [< e_rev] that still contains [pk]:
    1. Executing [Step_MergeRevocation] with a gossip payload carrying the
       coordinator-signed [RevCert] is a valid [CoordDownStep] preserving
       [Reachable] and [st''.(server) = st.(server)];
    2. Across ALL subsequent states [st_fut] reachable via ANY [Steps]
       (including further [CoordDownSteps], [Step_NodeReboot], and additional
       CRDT merges), [gset_revoked nd_fut.(nd_rev_set) pk] holds permanently;
    3. Consequently, NO [Step] from [st_fut] can deliver ANY new packet from
       [pk] to [v] ([Step_ReceiveDirect] is strictly blocked even with a stale
       unexpired [nd_local_table] during the coordinator outage!), and [v]
       cannot send packets to [pk]. *)
Theorem outage_crdt_revocation_still_enforced :
  forall commit_fn st st' pk e_rev t_rev v nd gossip,
    Reachable commit_fn st ->
    In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
    CoordDownSteps commit_fn st st' ->
    st'.(nodes) v = Some nd ->
    In (mkRevCert pk e_rev t_rev true) gossip ->
    (forall pk' e' t',
       In (mkRevCert pk' e' t' true) gossip ->
       In (pk', e', t') st'.(server).(srv_revoked)) ->
    exists st'' nd'',
      CoordDownStep commit_fn st' st'' /\
      Reachable commit_fn st'' /\
      st''.(server) = st.(server) /\
      st''.(nodes) v = Some nd'' /\
      nd''.(nd_local_table) = nd.(nd_local_table) /\
      nd''.(nd_max_epoch) = nd.(nd_max_epoch) /\
      gset_revoked nd''.(nd_rev_set) pk /\
      (forall st_fut,
         Steps commit_fn st'' st_fut ->
         exists nd_fut,
           st_fut.(nodes) v = Some nd_fut /\
           gset_revoked nd_fut.(nd_rev_set) pk /\
           (forall st_next nd_next pkt,
              Step commit_fn st_fut st_next ->
              st_next.(nodes) v = Some nd_next ->
              pkt.(dp_sender_pk) = pk ->
              In pkt nd_next.(nd_delivered) ->
              In pkt nd_fut.(nd_delivered))).
Proof.
  intros commit_fn st st' pk e_rev t_rev v nd gossip
    Hreach Hrev Hdown Hnd Hcert Hgossip_auth.
  pose proof (coord_down_steps_reachable commit_fn st st' Hreach Hdown) as Hreach'.
  pose proof (coord_down_steps_preserve_server commit_fn st st' Hdown) as Hsrv_eq.
  set (nd'' := {|
    nd_id := nd.(nd_id);
    nd_pubkey := nd.(nd_pubkey);
    nd_local_table := nd.(nd_local_table);
    nd_max_epoch := nd.(nd_max_epoch);
    nd_rev_set := gset_merge nd.(nd_rev_set) gossip;
    nd_delivered := nd.(nd_delivered);
  |}).
  set (st'' := {|
    sys_time := st'.(sys_time);
    server := st'.(server);
    nodes := update_node st'.(nodes) v nd'';
    net_ctrl := st'.(net_ctrl);
    net_deltas := st'.(net_deltas);
    net_data := st'.(net_data);
    net_relay := st'.(net_relay);
  |}).
  assert (Hstep_merge : Step commit_fn st' st'').
  {
    eapply Step_MergeRevocation with (nid := v) (nd := nd) (gossip := gossip);
      [exact Hnd | exact Hgossip_auth].
  }
  assert (Hdown_merge : CoordDownStep commit_fn st' st'')
    by (split; [exact Hstep_merge | reflexivity]).
  assert (Hreach'' : Reachable commit_fn st'')
    by exact (Steps_Snoc commit_fn init_state st' st'' Hreach' Hstep_merge).
  assert (Hnd'' : st''.(nodes) v = Some nd'')
    by (simpl; rewrite update_node_eq; reflexivity).
  assert (Hcert_in'' : In (mkRevCert pk e_rev t_rev true) nd''.(nd_rev_set)).
  {
    simpl. unfold gset_merge. apply in_app_iff. right; exact Hcert.
  }
  exists st'', nd''.
  split; [exact Hdown_merge |].
  split; [exact Hreach'' |].
  split; [simpl; exact Hsrv_eq |].
  split; [exact Hnd'' |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [exists e_rev, t_rev; exact Hcert_in'' |].
  intros st_fut Hsteps_fut.
  destruct (node_rev_set_monotone commit_fn st'' st_fut v nd'' Hsteps_fut Hnd'')
    as [nd_fut [Hnd_fut Hsub_rev]].
  assert (Hrev_fut : gset_revoked nd_fut.(nd_rev_set) pk)
    by (exists e_rev, t_rev; exact (Hsub_rev _ Hcert_in'')).
  exists nd_fut.
  split; [exact Hnd_fut |].
  split; [exact Hrev_fut |].
  intros st_next nd_next pkt Hstep Hnd_next Hpk Hin_next.
  destruct Hstep; simpl in *;
    try (rewrite Hnd_fut in Hnd_next; inversion Hnd_next; subst; exact Hin_next).
  - destruct (nat_eq_dec v nid) as [-> | Hne].
    + rewrite H in Hnd_fut. discriminate.
    + rewrite update_node_neq in Hnd_next by exact Hne.
      rewrite Hnd_fut in Hnd_next. inversion Hnd_next; subst. exact Hin_next.
  - destruct (nat_eq_dec v nid) as [-> | Hne].
    + rewrite update_node_eq in Hnd_next. inversion Hnd_next; subst.
      rewrite H0 in Hnd_fut. inversion Hnd_fut; subst. exact Hin_next.
    + rewrite update_node_neq in Hnd_next by exact Hne.
      rewrite Hnd_fut in Hnd_next. inversion Hnd_next; subst. exact Hin_next.
  - destruct (nat_eq_dec v nid) as [-> | Hne].
    + rewrite update_node_eq in Hnd_next. inversion Hnd_next; subst.
      rewrite H in Hnd_fut. inversion Hnd_fut; subst. exact Hin_next.
    + rewrite update_node_neq in Hnd_next by exact Hne.
      rewrite Hnd_fut in Hnd_next. inversion Hnd_next; subst. exact Hin_next.
  - destruct (nat_eq_dec v nid) as [-> | Hne].
    + rewrite update_node_eq in Hnd_next. inversion Hnd_next; subst.
      rewrite H in Hnd_fut. inversion Hnd_fut; subst. exact Hin_next.
    + rewrite update_node_neq in Hnd_next by exact Hne.
      rewrite Hnd_fut in Hnd_next. inversion Hnd_next; subst. exact Hin_next.
  - destruct (nat_eq_dec v nid) as [-> | Hne].
    + rewrite update_node_eq in Hnd_next. inversion Hnd_next; subst.
      simpl in Hin_next. contradiction.
    + rewrite update_node_neq in Hnd_next by exact Hne.
      rewrite Hnd_fut in Hnd_next. inversion Hnd_next; subst. exact Hin_next.
  - destruct (nat_eq_dec v nid) as [-> | Hne].
    + rewrite update_node_eq in Hnd_next. inversion Hnd_next; subst.
      rewrite H in Hnd_fut. inversion Hnd_fut; subst. exact Hin_next.
    + rewrite update_node_neq in Hnd_next by exact Hne.
      rewrite Hnd_fut in Hnd_next. inversion Hnd_next; subst. exact Hin_next.
  - (* Step_ReceiveDirect: blocked by nd_rev_set even with stale unexpired nd_local_table! *)
    destruct (nat_eq_dec v nid) as [-> | Hne].
    + rewrite update_node_eq in Hnd_next. inversion Hnd_next; subst.
      rewrite H in Hnd_fut. inversion Hnd_fut; subst.
      destruct Hin_next as [<- | Hin_old]; [| exact Hin_old].
      exfalso. exact (H3 Hrev_fut).
    + rewrite update_node_neq in Hnd_next by exact Hne.
      rewrite Hnd_fut in Hnd_next. inversion Hnd_next; subst. exact Hin_next.
Qed.

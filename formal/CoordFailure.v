From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types KeyTable DistributedNetwork Proofs CRDT.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Coordinator Failure, Outage Survival, Fail-Closed Expiry,
      Stale-Backup Rollback Lockout, and Recovery Proofs for RCN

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
    5. Stale-backup rollback lockout ([stale_backup_blocks_sync]) and
       epoch-bump recovery ([epoch_bump_unblocks_sync]);
    6. Out-of-band [RevocationGSet] CRDT revocation enforcement during a
       coordinator outage prior to [LEASE_TTL] expiration. *)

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

(** While the coordinator is completely dead for [delta] clock ticks, as long as
    [st.(sys_time) + delta <= st.(server).(srv_table).(kt_expires_at)], active
    synced peers [u] and [v] retain full authenticated P2P connectivity — both
    directly ([DirectP2P]) and via the untrusted blind relay ([BlindRelay]) —
    using strictly [CoordDownSteps] with zero coordinator actions. *)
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
    nd_u.(nd_local_table) = st.(server).(srv_table) ->
    nd_v.(nd_local_table) = st.(server).(srv_table) ->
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
    Htab_u Htab_v Hlease Hown_u Hown_v.
  destruct (reachable_server_wf commit_fn st Hreach) as [Hwf _].
  pose proof (lookup_by_key_complete commit_fn _ rec_u Hwf Hru_in) as Hlu_u.
  pose proof (lookup_by_key_complete commit_fn _ rec_v Hwf Hrv_in) as Hlu_v.
  pose proof (lookup_by_ip_complete commit_fn _ rec_v ip_v Hwf Hrv_in Hown_v) as Hlu_ipv.
  set (st_t := tick_state delta st).
  assert (Hticks : CoordDownSteps commit_fn st st_t)
    by exact (tick_state_coord_down commit_fn delta st).
  assert (Htime_t : st_t.(sys_time) = st.(sys_time) + delta)
    by exact (tick_state_time delta st).
  assert (Hsrv_t : st_t.(server) = st.(server))
    by exact (tick_state_server delta st).
  assert (Hnodes_t : st_t.(nodes) = st.(nodes))
    by exact (tick_state_nodes delta st).
  assert (Hlease_t : st_t.(sys_time) <= st.(server).(srv_table).(kt_expires_at))
    by (rewrite Htime_t; exact Hlease).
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
      eapply Step_SendDirect with (nid := u) (nd := nd_u) (self_rec := rec_u) (peer_rec := rec_v).
      - rewrite Hnodes_t. exact Hnd_u.
      - rewrite Htab_u. exact Hlease_t.
      - rewrite Htab_u, Hpku. exact Hlu_u.
      - exact Hown_u.
      - rewrite Htab_u. exact Hlu_ipv.
    }
    assert (Hstep2 : CoordDownStep commit_fn st1 st2).
    {
      split; [| reflexivity].
      eapply Step_ReceiveDirect with (nid := v) (nd := nd_v) (pkt := pkt_d)
                                     (sender_rec := rec_u) (self_rec := rec_v).
      - simpl. rewrite Hnodes_t. exact Hnd_v.
      - simpl. left; reflexivity.
      - simpl. rewrite Htab_v. exact Hlease_t.
      - simpl. symmetry; exact Hpkv.
      - simpl. rewrite Htab_v, Hpku. exact Hlu_u.
      - simpl. exact Hown_u.
      - rewrite Htab_v, Hpkv. exact Hlu_v.
      - simpl. exact Hown_v.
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
      eapply Step_SendViaBlindRelay with (nid := u) (nd := nd_u) (self_rec := rec_u) (peer_rec := rec_v).
      - rewrite Hnodes_t. exact Hnd_u.
      - rewrite Htab_u. exact Hlease_t.
      - rewrite Htab_u, Hpku. exact Hlu_u.
      - exact Hown_u.
      - rewrite Htab_u. exact Hlu_ipv.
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
      eapply Step_ReceiveDirect with (nid := v) (nd := nd_v) (pkt := pkt_r)
                                     (sender_rec := rec_u) (self_rec := rec_v).
      - simpl. rewrite Hnodes_t. exact Hnd_v.
      - simpl. left; reflexivity.
      - simpl. rewrite Htab_v. exact Hlease_t.
      - simpl. symmetry; exact Hpkv.
      - simpl. rewrite Htab_v, Hpku. exact Hlu_u.
      - simpl. exact Hown_u.
      - rewrite Htab_v, Hpkv. exact Hlu_v.
      - simpl. exact Hown_v.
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
    2. Every node [v] in [st'] holds an expired local table, falsifying the
       lease guards of [Step_SendDirect], [Step_SendViaBlindRelay], and
       [Step_ReceiveDirect];
    3. Every signed control snapshot in [st'.(net_ctrl)] has expired,
       falsifying [Step_NodeSync];
    4. Every signed incremental delta in [st'.(net_deltas)] has expired,
       falsifying [Step_NodeSyncDelta];
    5. Consequently, NO [CoordDownStep] from [st'] can modify ANY node's state
       ([st''.(nodes) = st'.(nodes)]). *)
Theorem coord_outage_fail_closed_after_lease_expiry :
  forall commit_fn st st',
    Reachable commit_fn st ->
    CoordDownSteps commit_fn st st' ->
    st.(sys_time) + LEASE_TTL < st'.(sys_time) ->
    (forall kt,
       In kt st'.(server).(srv_history) ->
       kt.(kt_expires_at) <= st.(sys_time) + LEASE_TTL /\
       kt.(kt_expires_at) < st'.(sys_time)) /\
    (forall v nd,
       st'.(nodes) v = Some nd ->
       nd.(nd_local_table).(kt_expires_at) < st'.(sys_time) /\
       ~ (st'.(sys_time) <= nd.(nd_local_table).(kt_expires_at))) /\
    (forall cm,
       In cm st'.(net_ctrl) ->
       cm.(cm_signed) = true ->
       cm.(cm_table).(kt_expires_at) < st'.(sys_time) /\
       ~ (st'.(sys_time) <= cm.(cm_table).(kt_expires_at))) /\
    (forall dm,
       In dm st'.(net_deltas) ->
       dm.(dm_signed) = true ->
       dm.(dm_delta).(kd_expires_at) < st'.(sys_time) /\
       ~ (st'.(sys_time) <= dm.(dm_delta).(kd_expires_at))) /\
    (forall st'',
       CoordDownStep commit_fn st' st'' ->
       st''.(nodes) = st'.(nodes)).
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
    forall v nd,
      st'.(nodes) v = Some nd ->
      nd.(nd_local_table).(kt_expires_at) < st'.(sys_time) /\
      ~ (st'.(sys_time) <= nd.(nd_local_table).(kt_expires_at))).
  {
    intros v nd Hnd.
    destruct (inv_nodes _ _ Hinv' v nd Hnd) as [Hlt_hist _].
    destruct (Hhist_exp nd.(nd_local_table) Hlt_hist) as [_ Hlt].
    split; [exact Hlt | exact (nat_lt_not_le _ _ Hlt)].
  }
  assert (Hctrl_exp :
    forall cm,
      In cm st'.(net_ctrl) ->
      cm.(cm_signed) = true ->
      cm.(cm_table).(kt_expires_at) < st'.(sys_time) /\
      ~ (st'.(sys_time) <= cm.(cm_table).(kt_expires_at))).
  {
    intros cm Hcm Hsig.
    pose proof (inv_signed_ctrl_in_history _ _ Hinv' cm Hcm Hsig) as Hhist.
    destruct (Hhist_exp cm.(cm_table) Hhist) as [_ Hlt].
    split; [exact Hlt | exact (nat_lt_not_le _ _ Hlt)].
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
      as [base [_ [Htarget [_ [_ [Happly _]]]]]].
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
  intros st'' [Hstep Hsrv''].
  destruct Hstep; simpl in *; try reflexivity.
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
    exact (proj2 (Hdelta_exp dm H0 H1) H4).
  - (* Step_ReceiveDirect: impossible because every node's local table expired *)
    exfalso.
    exact (proj2 (Hnodes_exp nid nd H) H1).
Qed.

(** ** 4. Theorem 3 — Coordinated Recovery *)

(** From ANY reachable state [st] — even after an arbitrary multi-day
    coordinator outage where every node's lease has expired — once the
    coordinator recovers with its durable [srv_epoch] intact and executes
    [Step_RefreshLease] followed by [Step_NodeSync] on active peers [u] and
    [v] ([u <> v]), both peers immediately obtain fresh non-expired leases and
    full 2-step direct P2P connectivity ([Step_SendDirect] ->
    [Step_ReceiveDirect]) is restored. *)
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
      nd_u'.(nd_local_table) = st3.(server).(srv_table) /\
      nd_v'.(nd_local_table) = st3.(server).(srv_table) /\
      st3.(sys_time) <= nd_u'.(nd_local_table).(kt_expires_at) /\
      st3.(sys_time) <= nd_v'.(nd_local_table).(kt_expires_at) /\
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
  destruct (inv_nodes _ _ Hinv u nd_u Hnd_u) as [Hlu_hist [Hlu_ep _]].
  destruct (inv_nodes _ _ Hinv v nd_v Hnd_v) as [Hlv_hist [Hlv_ep _]].
  pose proof (proj1 (Forall_forall _ _) (inv_history_epochs _ _ Hinv) _ Hlu_hist) as Hu_le.
  pose proof (proj1 (Forall_forall _ _) (inv_history_epochs _ _ Hinv) _ Hlv_hist) as Hv_le.
  simpl in Hu_le, Hv_le.
  rewrite Hlu_ep in Hu_le.
  rewrite Hlv_ep in Hv_le.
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
    nd_local_table := new_table;
    nd_max_epoch := new_epoch;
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
    nd_local_table := new_table;
    nd_max_epoch := new_epoch;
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
    - simpl. unfold new_epoch. apply le_n_S. exact Hu_le.
    - simpl. apply nat_le_add_r.
  }
  assert (Hvu : v <> u) by (intro Heq; apply Huv; symmetry; exact Heq).
  assert (Hstep3 : Step commit_fn st2 st3).
  {
    eapply Step_NodeSync with (nid := v) (nd := nd_v) (cm := cm).
    - simpl. rewrite update_node_neq by exact Hvu. exact Hnd_v.
    - simpl. left; reflexivity.
    - reflexivity.
    - simpl. unfold new_epoch. apply le_n_S. exact Hv_le.
    - simpl. apply nat_le_add_r.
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
  assert (Hlease3 : st3.(sys_time) <= st3.(server).(srv_table).(kt_expires_at)).
  {
    simpl. apply nat_le_add_r.
  }
  destruct (direct_p2p_connectivity commit_fn st3 u v nd_u' nd_v' rec_u rec_v ip_u ip_v payload
              Hreach3 Hnd_u3 Hnd_v3 Hru_in Hru_id Hpku Hrv_in Hrv_id Hpkv
              eq_refl eq_refl Hlease3 Hown_u Hown_v)
    as [st4 [st5 [pkt [nd_v''
          [Hstep4 [Hstep5 [Hsrv4 [Hsrv5
          [Hsp [Hrp [Hsip [Hdip [Hpay [Hmode [Hnd_v5 Hdel5]]]]]]]]]]]]]]].
  exists st1, st2, st3, st4, st5, nd_u', nd_v', nd_v'', pkt.
  repeat split; assumption.
Qed.

(** ** 5. Theorem 4 — Stale-Backup Rollback Lockout & Epoch-Bump Recovery *)

(** If a coordinator is restored from a stale backup at
    [backup_epoch <= nd.(nd_max_epoch)], the anti-rollback invariant
    mathematically locks out stale backups:
    1. No table [kt] with [kt.(kt_epoch) <= backup_epoch] can satisfy the
       [Step_NodeSync] epoch guard [nd.(nd_max_epoch) < kt.(kt_epoch)];
    2. Whenever all signed control snapshots and deltas on the network are at
       or below [backup_epoch], NO [Step] transition can alter node [u]'s
       installed [nd_local_table] or [nd_max_epoch]. *)
Theorem stale_backup_blocks_sync :
  forall commit_fn st u nd backup_epoch,
    st.(nodes) u = Some nd ->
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
       nd'.(nd_local_table) = nd.(nd_local_table) /\
       nd'.(nd_max_epoch) = nd.(nd_max_epoch)).
Proof.
  intros commit_fn st u nd backup_epoch Hnd Hbak Hctrl Hdelta.
  split.
  - intros kt Hkt_le Hlt.
    exact (nat_lt_not_le _ _ Hlt (nat_le_trans _ _ _ Hkt_le Hbak)).
  - intros st' nd' Hstep Hnd'.
    destruct Hstep; simpl in *;
      try (rewrite Hnd in Hnd'; inversion Hnd'; subst; split; reflexivity).
    + (* Step_EnrollNode *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite H in Hnd. discriminate.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; reflexivity.
    + (* Step_KeyRotate *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H0 in Hnd. inversion Hnd; subst.
        simpl. split; reflexivity.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; reflexivity.
    + (* Step_NodeSync *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite H in Hnd. inversion Hnd; subst.
        exfalso.
        pose proof (Hctrl cm H0 H1) as Hcm_le.
        exact (nat_lt_not_le _ _ H2 (nat_le_trans _ _ _ Hcm_le Hbak)).
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; reflexivity.
    + (* Step_NodeSyncDelta *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite H in Hnd. inversion Hnd; subst.
        exfalso.
        pose proof (Hdelta dm H0 H1) as Hdm_le.
        exact (nat_lt_not_le _ _ H3 (nat_le_trans _ _ _ Hdm_le Hbak)).
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; reflexivity.
    + (* Step_ReceiveDirect *)
      destruct (nat_eq_dec u nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst.
        simpl. split; reflexivity.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. split; reflexivity.
Qed.

(** Conversely, if the recovered coordinator bumps [srv_epoch] strictly above
    [nd.(nd_max_epoch)] and issues a fresh signed table with
    [st.(sys_time) <= recovered_table.(kt_expires_at)], [Step_NodeSync]
    immediately succeeds and installs the recovered table. *)
Theorem epoch_bump_unblocks_sync :
  forall commit_fn st u nd recovered_epoch recovered_table,
    st.(nodes) u = Some nd ->
    st.(server).(srv_epoch) = recovered_epoch ->
    st.(server).(srv_table) = recovered_table ->
    recovered_table.(kt_epoch) = recovered_epoch ->
    nd.(nd_max_epoch) < recovered_epoch ->
    st.(sys_time) <= recovered_table.(kt_expires_at) ->
    In {| cm_signed := true; cm_table := recovered_table |} st.(net_ctrl) ->
    exists st' nd',
      Step commit_fn st st' /\
      st'.(nodes) u = Some nd' /\
      nd'.(nd_local_table) = recovered_table /\
      nd'.(nd_max_epoch) = recovered_epoch /\
      st'.(sys_time) <= nd'.(nd_local_table).(kt_expires_at).
Proof.
  intros commit_fn st u nd recovered_epoch recovered_table
    Hnd _ _ Hkt_ep Hlt Hlease Hcm.
  set (cm := {| cm_signed := true; cm_table := recovered_table |}).
  set (nd' := {|
    nd_id := nd.(nd_id);
    nd_pubkey := nd.(nd_pubkey);
    nd_local_table := recovered_table;
    nd_max_epoch := recovered_table.(kt_epoch);
    nd_delivered := nd.(nd_delivered);
  |}).
  set (st' := {|
    sys_time := st.(sys_time);
    server := st.(server);
    nodes := update_node st.(nodes) u nd';
    net_ctrl := st.(net_ctrl);
    net_deltas := st.(net_deltas);
    net_data := st.(net_data);
    net_relay := st.(net_relay);
  |}).
  exists st', nd'.
  repeat split.
  - eapply Step_NodeSync with (nid := u) (nd := nd) (cm := cm).
    + exact Hnd.
    + exact Hcm.
    + reflexivity.
    + simpl. rewrite Hkt_ep. exact Hlt.
    + simpl. exact Hlease.
  - simpl. rewrite update_node_eq. reflexivity.
  - simpl. exact Hkt_ep.
  - simpl. exact Hlease.
Qed.

(** ** 6. Theorem 5 — Out-of-Band CRDT Revocation During Coordinator Outage *)

(** Even while the coordinator is completely dead ([CoordDownSteps]) and before
    a peer's local [LEASE_TTL] expires (even while its local [KeyTable] is still
    at a stale epoch [< e_rev]), merging a previously coordinator-signed
    [RevCert] into the peer's [RevocationGSet] immediately blocks all packets
    from the revoked key — and keeps it permanently blocked across all further
    CRDT gossip merges. *)
Theorem outage_crdt_revocation_still_enforced :
  forall commit_fn st st' pk e_rev t_rev v nd peer_rev_set gossip_rev_set,
    Reachable commit_fn st ->
    In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
    CoordDownSteps commit_fn st st' ->
    st'.(nodes) v = Some nd ->
    In (mkRevCert pk e_rev t_rev true) gossip_rev_set ->
    let merged := gset_merge peer_rev_set gossip_rev_set in
    Reachable commit_fn st' /\
    st'.(server) = st.(server) /\
    In (pk, e_rev, t_rev) st'.(server).(srv_revoked) /\
    gset_revoked merged pk /\
    (forall ip, ~ packet_allowed_with_gset nd.(nd_local_table) merged pk ip) /\
    (forall extra_gossip ip,
       ~ packet_allowed_with_gset nd.(nd_local_table)
           (gset_merge merged extra_gossip) pk ip).
Proof.
  intros commit_fn st st' pk e_rev t_rev v nd peer_rev_set gossip_rev_set
    Hreach Hrev Hdown Hnd Hcert merged.
  pose proof (coord_down_steps_reachable commit_fn st st' Hreach Hdown) as Hreach'.
  pose proof (coord_down_steps_preserve_server commit_fn st st' Hdown) as Hsrv_eq.
  assert (Hrev_merged : gset_revoked merged pk).
  {
    exists e_rev, t_rev.
    unfold merged, gset_merge.
    apply in_app_iff. right; exact Hcert.
  }
  split; [exact Hreach' |].
  split; [exact Hsrv_eq |].
  split; [rewrite Hsrv_eq; exact Hrev |].
  split; [exact Hrev_merged |].
  split.
  - intros ip [_ Hnot_rev].
    exact (Hnot_rev Hrev_merged).
  - intros extra_gossip ip [_ Hnot_rev].
    apply Hnot_rev.
    exact (gset_revocation_monotone merged extra_gossip pk Hrev_merged).
Qed.

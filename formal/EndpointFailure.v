From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types KeyTable DistributedNetwork Proofs CRDT.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Endpoint Failure Modes, Durable Anti-Rollback, No-RTC Clock Skew,
      SD Card Loss & Key Replacement, and Compromised Endpoint Blast Radius

    This module builds on [Types], [KeyTable], [DistributedNetwork], [Proofs],
    and [CRDT] using strictly Rocq 9.3.0's [Corelib] with zero axioms and zero
    admitted proofs.

    It formalizes five core endpoint failure modes:
    1. Endpoint crash / offline isolation ([NodeOfflineStep], [NodeOfflineSteps],
       [endpoint_crash_isolates_other_peers]): a crashed endpoint [c] has zero
       blast radius on direct P2P ([DirectP2P]) or blind-relayed ([BlindRelay])
       connectivity between any other active synced peers [u <> v];
    2. Durable anti-rollback across endpoint reboots ([reboot_node],
       [reboot_sys_state], [endpoint_reboot_preserves_anti_rollback]): wiping
       volatile in-memory state while preserving durable SQLite [nd_max_epoch]
       strictly blocks replayed stale key tables and deltas across reboots;
    3. Raspberry Pi no-RTC clock-skew analysis
       ([pi_wall_clock_skew_bypass_diagnosis] and
       [monotonic_lease_defeats_rtc_skew]): constructively diagnoses how a
       wall-clock-only expiry check fails open when an RTC-less Pi boots at
       [wall_time = 0] (1970-01-01), and proves that a hardened dual-clock
       lease check ([lease_valid_dual]) guarantees fail-closed expiry in
       [<= LEASE_TTL] regardless of arbitrary wall-clock skew;
    4. SD card loss & key replacement safety
       ([sd_loss_revoke_and_reenroll_isolates_old_key]): revoking a lost/stolen
       Pi's key and enrolling a replacement Pi with a fresh key permanently
       isolates [old_pk] (once synced or past [t_rev + LEASE_TTL] even under
       partition) while restoring full bidirectional direct P2P connectivity
       for [new_pk];
    5. Byzantine / compromised endpoint blast radius
       ([AdversaryAction], [adversary_action_is_step],
       [compromised_endpoint_blast_radius_bounded]): bounds the impact of a
       rooted endpoint injecting forged control snapshots, forged deltas,
       outsider spoofs, and post-revocation direct/relayed floods. *)

(** ** 1. Endpoint Crash / Offline Isolation *)

(** Single-step execution while endpoint [c] is crashed/offline:
    [c]'s node state never changes ([st'.(nodes) c = st.(nodes) c]). *)
Definition NodeOfflineStep
    (commit_fn : MLKEMPubKey -> MLKEMCommit) (c : NodeId)
    (st st' : SysState) : Prop :=
  Step commit_fn st st' /\ st'.(nodes) c = st.(nodes) c.

Inductive NodeOfflineSteps
    (commit_fn : MLKEMPubKey -> MLKEMCommit) (c : NodeId)
    : SysState -> SysState -> Prop :=
| NodeOffline_Refl : forall st, NodeOfflineSteps commit_fn c st st
| NodeOffline_Snoc : forall st1 st2 st3,
    NodeOfflineSteps commit_fn c st1 st2 ->
    NodeOfflineStep commit_fn c st2 st3 ->
    NodeOfflineSteps commit_fn c st1 st3.

Lemma NodeOfflineSteps_one :
  forall commit_fn c st1 st2,
    NodeOfflineStep commit_fn c st1 st2 ->
    NodeOfflineSteps commit_fn c st1 st2.
Proof.
  intros commit_fn c st1 st2 H.
  eapply NodeOffline_Snoc; [apply NodeOffline_Refl | exact H].
Qed.

Lemma NodeOfflineSteps_trans :
  forall commit_fn c st1 st2 st3,
    NodeOfflineSteps commit_fn c st1 st2 ->
    NodeOfflineSteps commit_fn c st2 st3 ->
    NodeOfflineSteps commit_fn c st1 st3.
Proof.
  intros commit_fn c st1 st2 st3 H12 H23.
  induction H23 as [st | st2 st3 st4 H23 IH Hstep].
  - exact H12.
  - eapply NodeOffline_Snoc; [apply IH; exact H12 | exact Hstep].
Qed.

Theorem node_offline_steps_preserve_node :
  forall commit_fn c st st',
    NodeOfflineSteps commit_fn c st st' ->
    st'.(nodes) c = st.(nodes) c.
Proof.
  intros commit_fn c st st' Hoff.
  induction Hoff as [st | st1 st2 st3 H12 IH [_ Hnc]].
  - reflexivity.
  - rewrite Hnc. exact IH.
Qed.

Theorem node_offline_steps_are_steps :
  forall commit_fn c st st',
    NodeOfflineSteps commit_fn c st st' ->
    Steps commit_fn st st'.
Proof.
  intros commit_fn c st st' Hoff.
  induction Hoff as [st | st1 st2 st3 H12 IH [Hstep _]].
  - apply Steps_Refl.
  - eapply Steps_Snoc; [exact IH | exact Hstep].
Qed.

(** An endpoint crash / offline isolation of node [c] has ZERO blast radius on
    any other pair of distinct active synced peers [u <> v] ([u <> c], [v <> c]):
    both 2-step direct P2P connectivity ([Step_SendDirect] -> [Step_ReceiveDirect])
    and 3-step blind-relayed connectivity ([Step_SendViaBlindRelay] ->
    [Step_BlindRelayForward] -> [Step_ReceiveDirect]) succeed strictly via
    [NodeOfflineSteps commit_fn c] without touching [c] or [server]. *)
Theorem endpoint_crash_isolates_other_peers :
  forall commit_fn st c u v nd_u nd_v rec_u rec_v ip_u ip_v payload,
    Reachable commit_fn st ->
    u <> v ->
    u <> c ->
    v <> c ->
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
    st.(sys_time) <= st.(server).(srv_table).(kt_expires_at) ->
    peer_owns_ip rec_u ip_u ->
    peer_owns_ip rec_v ip_v ->
    (exists st_direct pkt_d nd_v_d,
       NodeOfflineSteps commit_fn c st st_direct /\
       st_direct.(nodes) c = st.(nodes) c /\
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
       NodeOfflineSteps commit_fn c st st_relay /\
       st_relay.(nodes) c = st.(nodes) c /\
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
  intros commit_fn st c u v nd_u nd_v rec_u rec_v ip_u ip_v payload
    Hreach _ _ Hvc Hnd_u Hnd_v Hru_in Hru_id Hpku Hrv_in Hrv_id Hpkv
    Htab_u Htab_v Hlease Hown_u Hown_v.
  assert (Hcv : c <> v) by (intro Heq; apply Hvc; symmetry; exact Heq).
  destruct (reachable_server_wf commit_fn st Hreach) as [Hwf _].
  pose proof (lookup_by_key_complete commit_fn _ rec_u Hwf Hru_in) as Hlu_u.
  pose proof (lookup_by_key_complete commit_fn _ rec_v Hwf Hrv_in) as Hlu_v.
  pose proof (lookup_by_ip_complete commit_fn _ rec_v ip_v Hwf Hrv_in Hown_v) as Hlu_ipv.
  split.
  - (* 2-step DirectP2P path with node c completely offline *)
    set (pkt_d := {|
      dp_sender_pk := nd_u.(nd_pubkey);
      dp_receiver_pk := rec_v.(pr_pubkey);
      dp_src_ip := ip_u;
      dp_dst_ip := ip_v;
      dp_payload := payload;
      dp_mode := DirectP2P;
    |}).
    set (st1 := {|
      sys_time := st.(sys_time);
      server := st.(server);
      nodes := st.(nodes);
      net_ctrl := st.(net_ctrl);
      net_deltas := st.(net_deltas);
      net_data := pkt_d :: st.(net_data);
      net_relay := st.(net_relay);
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
    assert (Hstep1 : NodeOfflineStep commit_fn c st st1).
    {
      split; [| reflexivity].
      eapply Step_SendDirect with (nid := u) (nd := nd_u) (self_rec := rec_u) (peer_rec := rec_v).
      - exact Hnd_u.
      - rewrite Htab_u. exact Hlease.
      - rewrite Htab_u, Hpku. exact Hlu_u.
      - exact Hown_u.
      - rewrite Htab_u. exact Hlu_ipv.
    }
    assert (Hstep2 : NodeOfflineStep commit_fn c st1 st2).
    {
      split.
      - eapply Step_ReceiveDirect with (nid := v) (nd := nd_v) (pkt := pkt_d)
                                       (sender_rec := rec_u) (self_rec := rec_v).
        + exact Hnd_v.
        + simpl. left; reflexivity.
        + simpl. rewrite Htab_v. exact Hlease.
        + simpl. symmetry; exact Hpkv.
        + simpl. rewrite Htab_v, Hpku. exact Hlu_u.
        + simpl. exact Hown_u.
        + rewrite Htab_v, Hpkv. exact Hlu_v.
        + simpl. exact Hown_v.
      - simpl. rewrite update_node_neq by exact Hcv. reflexivity.
    }
    exists st2, pkt_d, nd_v_d.
    repeat split.
    + eapply NodeOffline_Snoc; [apply NodeOfflineSteps_one; exact Hstep1 | exact Hstep2].
    + simpl. rewrite update_node_neq by exact Hcv. reflexivity.
    + simpl. symmetry; exact Hpkv.
    + simpl. rewrite update_node_eq. reflexivity.
    + simpl. left; reflexivity.
  - (* 3-step BlindRelay path with node c completely offline *)
    set (pkt_r := {|
      dp_sender_pk := nd_u.(nd_pubkey);
      dp_receiver_pk := rec_v.(pr_pubkey);
      dp_src_ip := ip_u;
      dp_dst_ip := ip_v;
      dp_payload := payload;
      dp_mode := BlindRelay;
    |}).
    set (st1 := {|
      sys_time := st.(sys_time);
      server := st.(server);
      nodes := st.(nodes);
      net_ctrl := st.(net_ctrl);
      net_deltas := st.(net_deltas);
      net_data := st.(net_data);
      net_relay := pkt_r :: st.(net_relay);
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
    assert (Hstep1 : NodeOfflineStep commit_fn c st st1).
    {
      split; [| reflexivity].
      eapply Step_SendViaBlindRelay with (nid := u) (nd := nd_u) (self_rec := rec_u) (peer_rec := rec_v).
      - exact Hnd_u.
      - rewrite Htab_u. exact Hlease.
      - rewrite Htab_u, Hpku. exact Hlu_u.
      - exact Hown_u.
      - rewrite Htab_u. exact Hlu_ipv.
    }
    assert (Hstep2 : NodeOfflineStep commit_fn c st1 st2).
    {
      split; [| reflexivity].
      eapply Step_BlindRelayForward with (pkt := pkt_r).
      - simpl. left; reflexivity.
      - reflexivity.
    }
    assert (Hstep3 : NodeOfflineStep commit_fn c st2 st3).
    {
      split.
      - eapply Step_ReceiveDirect with (nid := v) (nd := nd_v) (pkt := pkt_r)
                                       (sender_rec := rec_u) (self_rec := rec_v).
        + exact Hnd_v.
        + simpl. left; reflexivity.
        + simpl. rewrite Htab_v. exact Hlease.
        + simpl. symmetry; exact Hpkv.
        + simpl. rewrite Htab_v, Hpku. exact Hlu_u.
        + simpl. exact Hown_u.
        + rewrite Htab_v, Hpkv. exact Hlu_v.
        + simpl. exact Hown_v.
      - simpl. rewrite update_node_neq by exact Hcv. reflexivity.
    }
    exists st3, pkt_r, nd_v_r.
    repeat split.
    + eapply NodeOffline_Snoc;
        [eapply NodeOffline_Snoc; [apply NodeOfflineSteps_one; exact Hstep1 | exact Hstep2]
        | exact Hstep3].
    + simpl. rewrite update_node_neq by exact Hcv. reflexivity.
    + simpl. symmetry; exact Hpkv.
    + simpl. rewrite update_node_eq. reflexivity.
    + simpl. left; reflexivity.
Qed.

(** ** 2. Durable Anti-Rollback Across Endpoint Reboot *)

(** Empty volatile WireGuard peer table pinned at a persisted epoch [e]. *)
Definition empty_table_at_epoch (e : nat) : KeyTable := {|
  kt_epoch := e;
  kt_issued_at := 0;
  kt_expires_at := 0;
  kt_entries := [];
|}.

(** Durable endpoint reboot: wipes volatile in-memory state ([nd_delivered := []]
    and [nd_local_table := empty_table_at_epoch nd.(nd_max_epoch)]) while
    preserving durable SQLite state ([nd_id], [nd_pubkey], [nd_max_epoch]). *)
Definition reboot_node (nd : NodeState) : NodeState := {|
  nd_id := nd.(nd_id);
  nd_pubkey := nd.(nd_pubkey);
  nd_local_table := empty_table_at_epoch nd.(nd_max_epoch);
  nd_max_epoch := nd.(nd_max_epoch);
  nd_delivered := [];
|}.

Definition reboot_sys_state (st : SysState) (u : NodeId) (nd : NodeState) : SysState := {|
  sys_time := st.(sys_time);
  server := st.(server);
  nodes := update_node st.(nodes) u (reboot_node nd);
  net_ctrl := st.(net_ctrl);
  net_deltas := st.(net_deltas);
  net_data := st.(net_data);
  net_relay := st.(net_relay);
|}.

(** After rebooting endpoint [u] into [st_reboot := reboot_sys_state st u nd]:
    1. Durable identity and SQLite high-water mark ([nd_id], [nd_pubkey],
       [nd_max_epoch]) are preserved while volatile memory ([nd_delivered],
       [nd_local_table.(kt_entries)]) is cleared;
    2. NO table [kt] with [kt.(kt_epoch) <= nd.(nd_max_epoch)] can satisfy the
       [Step_NodeSync] guard (and no delta with [kd_new_epoch <= nd.(nd_max_epoch)]
       can satisfy [Step_NodeSyncDelta]);
    3. Across ANY multi-step post-reboot execution [Steps commit_fn st_reboot st'],
       [u]'s high-water mark remains [>= nd.(nd_max_epoch)], so NO replayed
       stale table with [kt.(kt_epoch) <= nd.(nd_max_epoch)] can EVER be
       accepted by [Step_NodeSync];
    4. In particular, if all signed control snapshots and deltas on the network
       are at or below [nd.(nd_max_epoch)], no [Step] from [st_reboot] can
       modify [u]'s [nd_local_table] or [nd_max_epoch]. *)
Theorem endpoint_reboot_preserves_anti_rollback :
  forall commit_fn st u nd,
    st.(nodes) u = Some nd ->
    let nd_r := reboot_node nd in
    let st_r := reboot_sys_state st u nd in
    (nd_r.(nd_id) = nd.(nd_id) /\
     nd_r.(nd_pubkey) = nd.(nd_pubkey) /\
     nd_r.(nd_max_epoch) = nd.(nd_max_epoch) /\
     nd_r.(nd_delivered) = [] /\
     nd_r.(nd_local_table).(kt_entries) = [] /\
     st_r.(nodes) u = Some nd_r) /\
    (forall kt,
       kt.(kt_epoch) <= nd.(nd_max_epoch) ->
       ~ (nd_r.(nd_max_epoch) < kt.(kt_epoch))) /\
    (forall d,
       d.(kd_new_epoch) <= nd.(nd_max_epoch) ->
       ~ (nd_r.(nd_max_epoch) < d.(kd_new_epoch))) /\
    (forall st',
       Steps commit_fn st_r st' ->
       exists nd',
         st'.(nodes) u = Some nd' /\
         nd.(nd_max_epoch) <= nd'.(nd_max_epoch) /\
         forall kt,
           kt.(kt_epoch) <= nd.(nd_max_epoch) ->
           ~ (nd'.(nd_max_epoch) < kt.(kt_epoch))) /\
    ((forall cm,
        In cm st.(net_ctrl) ->
        cm.(cm_signed) = true ->
        cm.(cm_table).(kt_epoch) <= nd.(nd_max_epoch)) ->
     (forall dm,
        In dm st.(net_deltas) ->
        dm.(dm_signed) = true ->
        dm.(dm_delta).(kd_new_epoch) <= nd.(nd_max_epoch)) ->
     forall st' nd',
       Step commit_fn st_r st' ->
       st'.(nodes) u = Some nd' ->
       nd'.(nd_local_table) = nd_r.(nd_local_table) /\
       nd'.(nd_max_epoch) = nd.(nd_max_epoch)).
Proof.
  intros commit_fn st u nd _.
  simpl.
  assert (Hnode_r : (reboot_sys_state st u nd).(nodes) u = Some (reboot_node nd)).
  {
    unfold reboot_sys_state. simpl. apply update_node_eq.
  }
  split.
  - repeat split; exact Hnode_r.
  - split.
    + intros kt Hle Hlt.
      simpl in Hlt.
      exact (nat_lt_not_le _ _ Hlt Hle).
    + split.
      * intros d Hle Hlt.
        simpl in Hlt.
        exact (nat_lt_not_le _ _ Hlt Hle).
      * split.
        -- intros st' Hsteps.
           destruct (node_epoch_monotone commit_fn (reboot_sys_state st u nd) st' u
                       (reboot_node nd) Hsteps Hnode_r) as [nd' [Hnd' Hle]].
           simpl in Hle.
           exists nd'.
           split; [exact Hnd' |].
           split; [exact Hle |].
           intros kt Hkt_le Hlt.
           exact (nat_lt_not_le _ _ Hlt (nat_le_trans _ _ _ Hkt_le Hle)).
        -- intros Hctrl Hdelta st' nd' Hstep Hnd'.
           assert (Hctrl_r :
             forall cm,
               In cm (reboot_sys_state st u nd).(net_ctrl) ->
               cm.(cm_signed) = true ->
               cm.(cm_table).(kt_epoch) <= nd.(nd_max_epoch)) by exact Hctrl.
           assert (Hdelta_r :
             forall dm,
               In dm (reboot_sys_state st u nd).(net_deltas) ->
               dm.(dm_signed) = true ->
               dm.(dm_delta).(kd_new_epoch) <= nd.(nd_max_epoch)) by exact Hdelta.
           set (st_r := reboot_sys_state st u nd) in *.
           clearbody st_r.
           destruct Hstep; simpl in *;
             try (rewrite Hnode_r in Hnd'; inversion Hnd'; subst; split; reflexivity).
           ++ (* Step_EnrollNode *)
              destruct (nat_eq_dec u nid) as [-> | Hne].
              ** rewrite H in Hnode_r. discriminate.
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnode_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
           ++ (* Step_KeyRotate *)
              destruct (nat_eq_dec u nid) as [-> | Hne].
              ** rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
                 rewrite H0 in Hnode_r. inversion Hnode_r; subst.
                 simpl. split; reflexivity.
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnode_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
           ++ (* Step_NodeSync *)
              destruct (nat_eq_dec u nid) as [-> | Hne].
              ** rewrite H in Hnode_r. inversion Hnode_r; subst.
                 exfalso.
                 pose proof (Hctrl_r cm H0 H1) as Hcm_le.
                 simpl in H2.
                 exact (nat_lt_not_le _ _ H2 Hcm_le).
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnode_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
           ++ (* Step_NodeSyncDelta *)
              destruct (nat_eq_dec u nid) as [-> | Hne].
              ** rewrite H in Hnode_r. inversion Hnode_r; subst.
                 exfalso.
                 pose proof (Hdelta_r dm H0 H1) as Hdm_le.
                 simpl in H3.
                 exact (nat_lt_not_le _ _ H3 Hdm_le).
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnode_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
           ++ (* Step_ReceiveDirect *)
              destruct (nat_eq_dec u nid) as [-> | Hne].
              ** rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
                 rewrite H in Hnode_r. inversion Hnode_r; subst.
                 simpl. split; reflexivity.
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnode_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
Qed.

(** ** 3. Raspberry Pi No-RTC Clock-Skew Diagnosis & Dual-Clock Remedy *)

(** Naive wall-clock-only lease check. *)
Definition lease_valid_wall_only (wall_time : nat) (kt : KeyTable) : Prop :=
  wall_time <= kt.(kt_expires_at).

(** Formal Diagnosis: under a wall-clock-only expiry check, if an RTC-less
    Raspberry Pi boots with [wall_time = 0] (1970-01-01) while true time is
    [true_time = kt.(kt_expires_at) + 100] (100 ticks past expiry), the table
    is strictly expired under [true_time], yet [lease_valid_wall_only 0 kt]
    falsely evaluates to [True] (fail-open RTC skew bypass). *)
Theorem pi_wall_clock_skew_bypass_diagnosis :
  forall kt,
    let wall_time := 0 in
    let true_time := kt.(kt_expires_at) + 100 in
    kt.(kt_expires_at) < true_time /\
    ~ lease_valid_wall_only true_time kt /\
    lease_valid_wall_only wall_time kt.
Proof.
  intro kt.
  simpl.
  assert (Hpos100 : 0 < 100) by (apply nat_leb_le; reflexivity).
  assert (Hlt : kt.(kt_expires_at) < kt.(kt_expires_at) + 100).
  {
    apply nat_le_lt_trans with (m := kt.(kt_expires_at) + 0).
    - rewrite nat_add_0_r. apply nat_le_refl.
    - apply nat_add_lt_mono_l. exact Hpos100.
  }
  repeat split.
  - exact Hlt.
  - unfold lease_valid_wall_only. exact (nat_lt_not_le _ _ Hlt).
  - unfold lease_valid_wall_only. apply nat_le_0_l.
Qed.

(** Hardened dual-clock lease check combining wall-clock expiry with a
    monotonic uptime bound against the table's nominal lease duration. *)
Definition lease_valid_dual (wall_time mono_elapsed : nat) (kt : KeyTable) : Prop :=
  wall_time <= kt.(kt_expires_at) /\
  mono_elapsed <= kt.(kt_expires_at) - kt.(kt_issued_at).

Lemma nat_le_add_sub :
  forall a b c, a <= b + c -> a - b <= c.
Proof.
  intros a b. revert a.
  induction b as [| b IH]; intros [| a] c H; simpl in *.
  - apply nat_le_0_l.
  - exact H.
  - apply nat_le_0_l.
  - apply IH. apply le_S_n. exact H.
Qed.

(** Formal Remedy:
    1. Under [SysInv] (hence in every [Reachable] state via [SysInv_reachable]),
       every authentic server-issued table [kt] in [srv_history] satisfies
       [kt.(kt_expires_at) - kt.(kt_issued_at) <= LEASE_TTL];
    2. Therefore, for ANY arbitrary wall-clock value [wall_time] (even
       [wall_time = 0] / 1970-01-01 or backwards NTP jumps!), once
       [LEASE_TTL < mono_elapsed], [~ lease_valid_dual wall_time mono_elapsed kt]
       holds unconditionally (fail-closed in [<= LEASE_TTL]);
    3. Conversely, if the Pi's wall clock runs fast ([kt.(kt_expires_at) < wall_time]),
       [~ lease_valid_dual wall_time mono_elapsed kt] fails closed safely for
       any [mono_elapsed]. *)
Theorem monotonic_lease_defeats_rtc_skew :
  forall commit_fn st kt,
    SysInv commit_fn st ->
    In kt st.(server).(srv_history) ->
    kt.(kt_expires_at) - kt.(kt_issued_at) <= LEASE_TTL /\
    (forall wall_time mono_elapsed,
       LEASE_TTL < mono_elapsed ->
       ~ lease_valid_dual wall_time mono_elapsed kt) /\
    (forall wall_time mono_elapsed,
       kt.(kt_expires_at) < wall_time ->
       ~ lease_valid_dual wall_time mono_elapsed kt).
Proof.
  intros commit_fn st kt Hinv Hhist.
  pose proof (proj1 (Forall_forall _ _) (inv_history_times _ _ Hinv) kt Hhist) as [_ Hexp].
  assert (Hspan : kt.(kt_expires_at) - kt.(kt_issued_at) <= LEASE_TTL).
  {
    apply nat_le_add_sub. exact Hexp.
  }
  split; [exact Hspan |].
  split.
  - intros wall_time mono_elapsed Hmono [_ Hmono_le].
    exact (nat_lt_not_le _ _ Hmono (nat_le_trans _ _ _ Hmono_le Hspan)).
  - intros wall_time mono_elapsed Hfast [Hwall_le _].
    exact (nat_lt_not_le _ _ Hfast Hwall_le).
Qed.

(** ** 4. SD Card Loss & Key Replacement Safety *)

Lemma srv_revoked_monotone_step :
  forall commit_fn st st' entry,
    Step commit_fn st st' ->
    In entry st.(server).(srv_revoked) ->
    In entry st'.(server).(srv_revoked).
Proof.
  intros commit_fn st st' entry Hstep Hin.
  destruct Hstep; simpl; try exact Hin; right; exact Hin.
Qed.

Lemma srv_revoked_monotone :
  forall commit_fn st st' entry,
    Steps commit_fn st st' ->
    In entry st.(server).(srv_revoked) ->
    In entry st'.(server).(srv_revoked).
Proof.
  intros commit_fn st st' entry Hsteps Hin.
  induction Hsteps.
  - exact Hin.
  - exact (srv_revoked_monotone_step commit_fn st2 st3 entry H (IHHsteps Hin)).
Qed.

(** When a Raspberry Pi's SD card dies or is stolen ([old_nid] / [old_pk]), NOC
    executes [Step_RevokeNode] (recording [(old_pk, e_rev, t_rev)]) and enrolls
    the replacement Pi ([new_nid] / [new_pk]) via [Step_EnrollNode]:
    1. Across EVERY subsequent state [st_fut] reachable from the post-enrollment
       state [st2], [(old_pk, e_rev, t_rev)] remains permanently revoked:
       - Every peer [v] synced to [e_rev <= nd_v.(nd_max_epoch)] can NEVER
         deliver any new packet from [old_pk] or route outbound traffic to
         [old_pk];
       - Even under complete network partition, once
         [t_rev + LEASE_TTL < st_fut.(sys_time)], EVERY peer [v] rejects every
         new packet from [old_pk] and (while unexpired) never routes traffic to
         [old_pk];
    2. Meanwhile, syncing the replacement Pi [new_nid] and an honest peer
       [peer_nid] ([st2 -> st3 -> st4]) immediately establishes full
       bidirectional 2-step direct P2P connectivity ([new_nid -> peer_nid] and
       [peer_nid -> new_nid]) for [new_pk] without touching [server]. *)
Theorem sd_loss_revoke_and_reenroll_isolates_old_key :
  forall commit_fn st old_nid old_rec new_nid new_pk new_mgmt_ip
         (new_underlay : UnderlayAddr) (commit_opt : option MLKEMCommit)
         peer_nid nd_peer rec_peer ip_peer payload_out payload_in,
    Reachable commit_fn st ->
    old_nid <> peer_nid ->
    new_nid <> old_nid ->
    new_nid <> peer_nid ->
    lookup_by_node st.(server).(srv_table) old_nid = Some old_rec ->
    st.(nodes) peer_nid = Some nd_peer ->
    In rec_peer st.(server).(srv_table).(kt_entries) ->
    rec_peer.(pr_node) = peer_nid ->
    nd_peer.(nd_pubkey) = rec_peer.(pr_pubkey) ->
    peer_owns_ip rec_peer ip_peer ->
    st.(nodes) new_nid = None ->
    lookup_by_node st.(server).(srv_table) new_nid = None ->
    ~ In new_pk st.(server).(srv_ever_keys) ->
    is_mgmt_ip new_mgmt_ip ->
    (forall r,
       In r st.(server).(srv_table).(kt_entries) ->
       r.(pr_node) <> old_nid ->
       ~ peer_owns_ip r new_mgmt_ip) ->
    exists st1 st2 st3 st4 e_rev t_rev,
      e_rev = S st.(server).(srv_epoch) /\
      t_rev = st.(sys_time) /\
      Step commit_fn st st1 /\
      Step commit_fn st1 st2 /\
      In (old_rec.(pr_pubkey), e_rev, t_rev) st2.(server).(srv_revoked) /\
      (* Permanent isolation of old_pk across all future states (synced or partitioned) *)
      (forall st_fut,
         Steps commit_fn st2 st_fut ->
         (forall v nd_v,
            st_fut.(nodes) v = Some nd_v ->
            e_rev <= nd_v.(nd_max_epoch) ->
            (forall st_next nd_v' pkt,
               Step commit_fn st_fut st_next ->
               st_next.(nodes) v = Some nd_v' ->
               pkt.(dp_sender_pk) = old_rec.(pr_pubkey) ->
               In pkt nd_v'.(nd_delivered) ->
               In pkt nd_v.(nd_delivered)) /\
            (forall dst_ip peer_rec,
               lookup_by_ip nd_v.(nd_local_table) dst_ip = Some peer_rec ->
               peer_rec.(pr_pubkey) <> old_rec.(pr_pubkey))) /\
         (t_rev + LEASE_TTL < st_fut.(sys_time) ->
          forall v nd_v,
            st_fut.(nodes) v = Some nd_v ->
            (forall st_next nd_v' pkt,
               Step commit_fn st_fut st_next ->
               st_next.(nodes) v = Some nd_v' ->
               pkt.(dp_sender_pk) = old_rec.(pr_pubkey) ->
               In pkt nd_v'.(nd_delivered) ->
               In pkt nd_v.(nd_delivered)) /\
            (st_fut.(sys_time) <= nd_v.(nd_local_table).(kt_expires_at) ->
             lookup_by_key nd_v.(nd_local_table) old_rec.(pr_pubkey) = None /\
             forall dst_ip peer_rec,
               lookup_by_ip nd_v.(nd_local_table) dst_ip = Some peer_rec ->
               peer_rec.(pr_pubkey) <> old_rec.(pr_pubkey)))) /\
      (* Sync & full bidirectional direct P2P connectivity for replacement new_pk *)
      Step commit_fn st2 st3 /\
      Step commit_fn st3 st4 /\
      (exists st5 st6 pkt_out nd_peer_after,
         Step commit_fn st4 st5 /\
         Step commit_fn st5 st6 /\
         st5.(server) = st4.(server) /\
         st6.(server) = st4.(server) /\
         pkt_out.(dp_sender_pk) = new_pk /\
         pkt_out.(dp_receiver_pk) = nd_peer.(nd_pubkey) /\
         pkt_out.(dp_src_ip) = new_mgmt_ip /\
         pkt_out.(dp_dst_ip) = ip_peer /\
         pkt_out.(dp_payload) = payload_out /\
         pkt_out.(dp_mode) = DirectP2P /\
         st6.(nodes) peer_nid = Some nd_peer_after /\
         In pkt_out nd_peer_after.(nd_delivered)) /\
      (exists st5' st6' pkt_in nd_new_after,
         Step commit_fn st4 st5' /\
         Step commit_fn st5' st6' /\
         st5'.(server) = st4.(server) /\
         st6'.(server) = st4.(server) /\
         pkt_in.(dp_sender_pk) = nd_peer.(nd_pubkey) /\
         pkt_in.(dp_receiver_pk) = new_pk /\
         pkt_in.(dp_src_ip) = ip_peer /\
         pkt_in.(dp_dst_ip) = new_mgmt_ip /\
         pkt_in.(dp_payload) = payload_in /\
         pkt_in.(dp_mode) = DirectP2P /\
         st6'.(nodes) new_nid = Some nd_new_after /\
         In pkt_in nd_new_after.(nd_delivered)).
Proof.
  intros commit_fn st old_nid old_rec new_nid new_pk new_mgmt_ip new_underlay commit_opt
    peer_nid nd_peer rec_peer ip_peer payload_out payload_in
    Hreach Hold_peer Hnew_old Hnew_peer Hold_lu Hnd_peer Hrec_peer_in Hrec_peer_id Hpk_peer
    Hown_peer Hnew_none Hnew_lu_none Hnew_pk_fresh Hmgmt_new Hip_unused_rest.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (inv_nodes _ _ Hinv peer_nid nd_peer Hnd_peer) as [Hlp_hist [Hlp_ep _]].
  pose proof (proj1 (Forall_forall _ _) (inv_history_epochs _ _ Hinv) _ Hlp_hist) as Hpeer_ep_le.
  simpl in Hpeer_ep_le. rewrite Hlp_ep in Hpeer_ep_le.
  assert (Hpeer_old : peer_nid <> old_nid) by (intro Heq; apply Hold_peer; symmetry; exact Heq).
  assert (Hpeer_new : peer_nid <> new_nid) by (intro Heq; apply Hnew_peer; symmetry; exact Heq).

  (* Step 1: NOC revokes lost/stolen SD card node old_nid *)
  set (e_rev := S st.(server).(srv_epoch)).
  set (t_rev := st.(sys_time)).
  set (tab1 := {|
    kt_epoch := e_rev;
    kt_issued_at := st.(sys_time);
    kt_expires_at := st.(sys_time) + LEASE_TTL;
    kt_entries := remove_peer_from_list old_nid st.(server).(srv_table).(kt_entries);
  |}).
  set (srv1 := {|
    srv_epoch := e_rev;
    srv_table := tab1;
    srv_revoked := (old_rec.(pr_pubkey), e_rev, t_rev) :: st.(server).(srv_revoked);
    srv_ever_keys := st.(server).(srv_ever_keys);
    srv_history := tab1 :: st.(server).(srv_history);
  |}).
  set (st1 := {|
    sys_time := st.(sys_time);
    server := srv1;
    nodes := st.(nodes);
    net_ctrl := {| cm_signed := true; cm_table := tab1 |} :: st.(net_ctrl);
    net_deltas := st.(net_deltas);
    net_data := st.(net_data);
    net_relay := st.(net_relay);
  |}).
  assert (Hstep1 : Step commit_fn st st1).
  {
    eapply Step_RevokeNode with (nid := old_nid) (r := old_rec).
    exact Hold_lu.
  }

  (* Step 2: NOC enrolls replacement Pi new_nid with fresh new_pk *)
  set (e_enroll := S e_rev).
  set (new_rec := {|
    pr_node := new_nid;
    pr_pubkey := new_pk;
    pr_mgmt_ip := new_mgmt_ip;
    pr_client_ips := [];
    pr_underlay := new_underlay;
    pr_mlkem_commit := commit_opt;
    pr_mlkem_key := None;
  |}).
  set (tab2 := {|
    kt_epoch := e_enroll;
    kt_issued_at := st1.(sys_time);
    kt_expires_at := st1.(sys_time) + LEASE_TTL;
    kt_entries := new_rec :: tab1.(kt_entries);
  |}).
  set (srv2 := {|
    srv_epoch := e_enroll;
    srv_table := tab2;
    srv_revoked := srv1.(srv_revoked);
    srv_ever_keys := new_pk :: srv1.(srv_ever_keys);
    srv_history := tab2 :: srv1.(srv_history);
  |}).
  set (nd_new_init := {|
    nd_id := new_nid;
    nd_pubkey := new_pk;
    nd_local_table := empty_key_table;
    nd_max_epoch := 0;
    nd_delivered := [];
  |}).
  set (cm2 := {| cm_signed := true; cm_table := tab2 |}).
  set (st2 := {|
    sys_time := st1.(sys_time);
    server := srv2;
    nodes := update_node st1.(nodes) new_nid nd_new_init;
    net_ctrl := cm2 :: st1.(net_ctrl);
    net_deltas := st1.(net_deltas);
    net_data := st1.(net_data);
    net_relay := st1.(net_relay);
  |}).
  assert (Hnew_lu1_none : lookup_by_node tab1 new_nid = None).
  {
    apply lookup_by_node_none_iff.
    intros r Hr. simpl in Hr.
    unfold remove_peer_from_list in Hr.
    apply filter_In in Hr. destruct Hr as [Hr_in _].
    exact (proj1 (lookup_by_node_none_iff _ _) Hnew_lu_none r Hr_in).
  }
  assert (Hip_unused1 : ip_unused tab1 new_mgmt_ip).
  {
    intros r Hr. simpl in Hr.
    unfold remove_peer_from_list in Hr.
    apply filter_In in Hr. destruct Hr as [Hr_in Hneg].
    apply Hip_unused_rest; [exact Hr_in |].
    apply nat_eqb_neq.
    destruct (Nat.eqb r.(pr_node) old_nid); simpl in Hneg; [discriminate | reflexivity].
  }
  assert (Hstep2 : Step commit_fn st1 st2).
  {
    eapply Step_EnrollNode
      with (nid := new_nid) (pk := new_pk) (mgmt_ip := new_mgmt_ip)
           (underlay := new_underlay) (commit_opt := commit_opt).
    - exact Hnew_none.
    - exact Hnew_lu1_none.
    - exact Hnew_pk_fresh.
    - exact Hmgmt_new.
    - exact Hip_unused1.
  }
  assert (Hreach2 : Reachable commit_fn st2).
  {
    eapply Steps_Snoc; [eapply Steps_Snoc; [exact Hreach | exact Hstep1] | exact Hstep2].
  }
  assert (Hrev2 : In (old_rec.(pr_pubkey), e_rev, t_rev) st2.(server).(srv_revoked)).
  {
    simpl. left; reflexivity.
  }

  (* Step 3: Replacement Pi new_nid syncs to tab2 *)
  set (nd_new_synced := {|
    nd_id := nd_new_init.(nd_id);
    nd_pubkey := nd_new_init.(nd_pubkey);
    nd_local_table := tab2;
    nd_max_epoch := e_enroll;
    nd_delivered := nd_new_init.(nd_delivered);
  |}).
  set (st3 := {|
    sys_time := st2.(sys_time);
    server := st2.(server);
    nodes := update_node st2.(nodes) new_nid nd_new_synced;
    net_ctrl := st2.(net_ctrl);
    net_deltas := st2.(net_deltas);
    net_data := st2.(net_data);
    net_relay := st2.(net_relay);
  |}).
  assert (Hstep3 : Step commit_fn st2 st3).
  {
    eapply Step_NodeSync with (nid := new_nid) (nd := nd_new_init) (cm := cm2).
    - simpl. apply update_node_eq.
    - simpl. left; reflexivity.
    - reflexivity.
    - simpl. unfold e_enroll, e_rev. apply le_n_S. apply nat_le_0_l.
    - simpl. apply nat_le_add_r.
  }

  (* Step 4: Honest peer peer_nid syncs to tab2 *)
  set (nd_peer_synced := {|
    nd_id := nd_peer.(nd_id);
    nd_pubkey := nd_peer.(nd_pubkey);
    nd_local_table := tab2;
    nd_max_epoch := e_enroll;
    nd_delivered := nd_peer.(nd_delivered);
  |}).
  set (st4 := {|
    sys_time := st3.(sys_time);
    server := st3.(server);
    nodes := update_node st3.(nodes) peer_nid nd_peer_synced;
    net_ctrl := st3.(net_ctrl);
    net_deltas := st3.(net_deltas);
    net_data := st3.(net_data);
    net_relay := st3.(net_relay);
  |}).
  assert (Hstep4 : Step commit_fn st3 st4).
  {
    eapply Step_NodeSync with (nid := peer_nid) (nd := nd_peer) (cm := cm2).
    - simpl.
      rewrite update_node_neq by exact Hpeer_new.
      rewrite update_node_neq by exact Hpeer_new.
      exact Hnd_peer.
    - simpl. left; reflexivity.
    - reflexivity.
    - simpl. unfold e_enroll, e_rev.
      apply le_S. apply le_n_S. exact Hpeer_ep_le.
    - simpl. apply nat_le_add_r.
  }
  assert (Hreach4 : Reachable commit_fn st4).
  {
    eapply Steps_Snoc; [eapply Steps_Snoc; [exact Hreach2 | exact Hstep3] | exact Hstep4].
  }
  assert (Hnd_new4 : st4.(nodes) new_nid = Some nd_new_synced).
  {
    simpl. rewrite update_node_neq by exact Hnew_peer. apply update_node_eq.
  }
  assert (Hnd_peer4 : st4.(nodes) peer_nid = Some nd_peer_synced).
  {
    simpl. apply update_node_eq.
  }
  assert (Hnew_rec_in4 : In new_rec st4.(server).(srv_table).(kt_entries)).
  {
    simpl. left; reflexivity.
  }
  assert (Hpeer_rec_in4 : In rec_peer st4.(server).(srv_table).(kt_entries)).
  {
    simpl. right. unfold remove_peer_from_list.
    apply filter_In. split; [exact Hrec_peer_in |].
    rewrite Hrec_peer_id.
    rewrite (proj2 (nat_eqb_neq _ _) Hpeer_old). reflexivity.
  }
  assert (Hown_new : peer_owns_ip new_rec new_mgmt_ip).
  {
    unfold peer_owns_ip, peer_allowed_ips. simpl. left; reflexivity.
  }
  assert (Hlease4 : st4.(sys_time) <= st4.(server).(srv_table).(kt_expires_at)).
  {
    simpl. apply nat_le_add_r.
  }
  (* Bidirectional direct P2P connectivity for the replacement Pi *)
  pose proof (direct_p2p_connectivity commit_fn st4 new_nid peer_nid
                nd_new_synced nd_peer_synced new_rec rec_peer new_mgmt_ip ip_peer payload_out
                Hreach4 Hnd_new4 Hnd_peer4 Hnew_rec_in4 eq_refl eq_refl
                Hpeer_rec_in4 Hrec_peer_id Hpk_peer eq_refl eq_refl Hlease4 Hown_new Hown_peer)
    as Hp2p_out.
  pose proof (direct_p2p_connectivity commit_fn st4 peer_nid new_nid
                nd_peer_synced nd_new_synced rec_peer new_rec ip_peer new_mgmt_ip payload_in
                Hreach4 Hnd_peer4 Hnd_new4 Hpeer_rec_in4 Hrec_peer_id Hpk_peer
                Hnew_rec_in4 eq_refl eq_refl eq_refl eq_refl Hlease4 Hown_peer Hown_new)
    as Hp2p_in.

  exists st1, st2, st3, st4, e_rev, t_rev.
  split; [reflexivity |].
  split; [reflexivity |].
  split; [exact Hstep1 |].
  split; [exact Hstep2 |].
  split; [exact Hrev2 |].
  split.
  - (* Permanent isolation of old_pk across all future states *)
    intros st_fut Hsteps_fut.
    assert (Hreach_fut : Reachable commit_fn st_fut)
      by exact (Steps_trans commit_fn init_state st2 st_fut Hreach2 Hsteps_fut).
    assert (Hrev_fut : In (old_rec.(pr_pubkey), e_rev, t_rev) st_fut.(server).(srv_revoked))
      by exact (srv_revoked_monotone commit_fn st2 st_fut _ Hsteps_fut Hrev2).
    split.
    + (* Synced peers reject old_pk *)
      intros v nd_v Hnd_v Hge.
      exact (proj2 (revocation_enforced_after_sync commit_fn st_fut
                      old_rec.(pr_pubkey) e_rev t_rev Hreach_fut Hrev_fut)
               v nd_v Hnd_v Hge).
    + (* Even partitioned peers reject old_pk past t_rev + LEASE_TTL *)
      intros Hpast v nd_v Hnd_v.
      destruct (bounded_revocation_under_partition commit_fn st_fut
                  old_rec.(pr_pubkey) e_rev t_rev Hreach_fut Hrev_fut Hpast v nd_v Hnd_v)
        as [_ [Hnodel Hnoroute]].
      split; [exact Hnodel | exact Hnoroute].
  - split; [exact Hstep3 |].
    split; [exact Hstep4 |].
    split; [exact Hp2p_out | exact Hp2p_in].
Qed.

(** ** 5. Byzantine / Compromised Endpoint Blast Radius *)

(** Explicit catalog of active adversary actions available to a rooted endpoint
    or network attacker: forged control tables, forged deltas, outsider packet
    spoofing, and post-revocation direct/relayed floods. *)
Inductive AdversaryAction
    (commit_fn : MLKEMPubKey -> MLKEMCommit) (st st' : SysState) : Prop :=
| Adv_ForgeControl :
    forall forged_table,
      st' = {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := {| cm_signed := false; cm_table := forged_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |} ->
      AdversaryAction commit_fn st st'
| Adv_ForgeDelta :
    forall forged_delta forged_target,
      st' = {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := {|
          dm_signed := false;
          dm_delta := forged_delta;
          dm_target := forged_target;
        |} :: st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |} ->
      AdversaryAction commit_fn st st'
| Adv_SpoofData :
    forall adv_pk recv_pk src_ip dst_ip payload mode,
      ~ In adv_pk st.(server).(srv_ever_keys) ->
      st' = {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := {|
          dp_sender_pk := adv_pk;
          dp_receiver_pk := recv_pk;
          dp_src_ip := src_ip;
          dp_dst_ip := dst_ip;
          dp_payload := payload;
          dp_mode := mode;
        |} :: st.(net_data);
        net_relay := st.(net_relay);
      |} ->
      AdversaryAction commit_fn st st'
| Adv_RevokedFlood :
    forall pk e_rev t_rev recv_pk src_ip dst_ip payload mode,
      In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
      st' = {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := {|
          dp_sender_pk := pk;
          dp_receiver_pk := recv_pk;
          dp_src_ip := src_ip;
          dp_dst_ip := dst_ip;
          dp_payload := payload;
          dp_mode := mode;
        |} :: st.(net_data);
        net_relay := st.(net_relay);
      |} ->
      AdversaryAction commit_fn st st'
| Adv_RevokedFloodRelay :
    forall pk e_rev t_rev recv_pk src_ip dst_ip payload,
      In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
      st' = {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := {|
          dp_sender_pk := pk;
          dp_receiver_pk := recv_pk;
          dp_src_ip := src_ip;
          dp_dst_ip := dst_ip;
          dp_payload := payload;
          dp_mode := BlindRelay;
        |} :: st.(net_relay);
      |} ->
      AdversaryAction commit_fn st st'.

Theorem adversary_action_is_step :
  forall commit_fn st st',
    AdversaryAction commit_fn st st' ->
    Step commit_fn st st' /\
    st'.(server) = st.(server) /\
    st'.(nodes) = st.(nodes).
Proof.
  intros commit_fn st st' Hadv.
  destruct Hadv; subst; repeat split.
  - apply Step_AdversaryForgeControl.
  - apply Step_AdversaryForgeDelta.
  - apply Step_AdversarySpoofData. exact H.
  - eapply Step_RevokedOrCompromisedSend. exact H.
  - eapply Step_RevokedOrCompromisedSendRelay. exact H.
Qed.

(** Bounded Byzantine / Compromised Endpoint Blast Radius:
    From ANY reachable state [st] across ANY subsequent execution
    [Steps commit_fn st st'] — including arbitrary interleaved control-table
    forgeries ([Step_AdversaryForgeControl]), forged deltas
    ([Step_AdversaryForgeDelta]), outsider spoofing ([Step_AdversarySpoofData]),
    and post-revocation direct/relayed floods ([Step_RevokedOrCompromisedSend]
    / [Step_RevokedOrCompromisedSendRelay]):
    1. Control-Plane Integrity: every honest node's [nd_local_table] remains an
       authentic [srv_history] table satisfying [WF_KeyTable commit_fn];
    2. No IP Spoofing: every packet delivered to any honest node is cryptokey-
       authenticated against an authentic [WF_KeyTable commit_fn] in
       [srv_history] where [dp_src_ip] uniquely maps to [dp_sender_pk] (and no
       outsider packet under an unregistered key is ever delivered);
    3. Post-Revocation Containment: once NOC revokes the rooted Pi at
       [(pk, e_rev, t_rev) ∈ st.(server).(srv_revoked)], every peer synced to
       [e_rev <= nd.(nd_max_epoch)] OR past [t_rev + LEASE_TTL < st'.(sys_time)]
       (even under complete network partition!) rejects every new packet from
       [pk] and (while unexpired) never routes outbound traffic to [pk]. *)
Theorem compromised_endpoint_blast_radius_bounded :
  forall commit_fn st st',
    Reachable commit_fn st ->
    Steps commit_fn st st' ->
    (* 1. Authentic & well-formed local tables on every honest node *)
    (forall v nd,
       st'.(nodes) v = Some nd ->
       In nd.(nd_local_table) st'.(server).(srv_history) /\
       WF_KeyTable commit_fn nd.(nd_local_table)) /\
    (* 2. No IP-spoofed or outsider packets accepted by any honest node *)
    (forall v nd pkt,
       st'.(nodes) v = Some nd ->
       In pkt nd.(nd_delivered) ->
       exists kt sender_rec,
         In kt st'.(server).(srv_history) /\
         WF_KeyTable commit_fn kt /\
         lookup_by_key kt pkt.(dp_sender_pk) = Some sender_rec /\
         lookup_by_ip kt pkt.(dp_src_ip) = Some sender_rec /\
         (forall r',
            In r' kt.(kt_entries) ->
            peer_owns_ip r' pkt.(dp_src_ip) ->
            r' = sender_rec)) /\
    (forall v nd pkt,
       st'.(nodes) v = Some nd ->
       ~ In pkt.(dp_sender_pk) st'.(server).(srv_ever_keys) ->
       ~ In pkt nd.(nd_delivered)) /\
    (* 3. Post-revocation containment: synced OR past LEASE_TTL even partitioned *)
    (forall pk e_rev t_rev,
       In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
       forall v nd,
         st'.(nodes) v = Some nd ->
         (e_rev <= nd.(nd_max_epoch) \/ t_rev + LEASE_TTL < st'.(sys_time)) ->
         (forall st'' nd' pkt,
            Step commit_fn st' st'' ->
            st''.(nodes) v = Some nd' ->
            pkt.(dp_sender_pk) = pk ->
            In pkt nd'.(nd_delivered) ->
            In pkt nd.(nd_delivered)) /\
         (st'.(sys_time) <= nd.(nd_local_table).(kt_expires_at) ->
          lookup_by_key nd.(nd_local_table) pk = None /\
          forall dst_ip peer_rec,
            lookup_by_ip nd.(nd_local_table) dst_ip = Some peer_rec ->
            peer_rec.(pr_pubkey) <> pk)).
Proof.
  intros commit_fn st st' Hreach Hsteps.
  assert (Hreach' : Reachable commit_fn st')
    by exact (Steps_trans commit_fn init_state st st' Hreach Hsteps).
  split.
  - intros v nd Hnd.
    exact (reachable_nodes_authentic_and_wf commit_fn st' v nd Hreach' Hnd).
  - split.
    + intros v nd pkt Hnd Hpkt.
      exact (delivered_packet_source_authenticated commit_fn st' v nd pkt Hreach' Hnd Hpkt).
    + split.
      * intros v nd pkt Hnd Hout.
        exact (outsider_cannot_deliver commit_fn st' v nd pkt Hreach' Hnd Hout).
      * intros pk e_rev t_rev Hrev v nd Hnd Hguard.
        assert (Hrev' : In (pk, e_rev, t_rev) st'.(server).(srv_revoked))
          by exact (srv_revoked_monotone commit_fn st st' _ Hsteps Hrev).
        destruct Hguard as [Hsynced | Hpast].
        -- pose proof (revocation_enforced_after_sync commit_fn st' pk e_rev t_rev Hreach' Hrev')
             as [Hhist_none Hnode_enf].
           destruct (Hnode_enf v nd Hnd Hsynced) as [Hnodel Hnoroute].
           split; [exact Hnodel |].
           intros _.
           pose proof (SysInv_reachable commit_fn st' Hreach') as Hinv'.
           destruct (inv_nodes _ _ Hinv' v nd Hnd) as [Hlt_hist [Hlt_ep _]].
           split.
           ++ apply Hhist_none; [exact Hlt_hist | rewrite Hlt_ep; exact Hsynced].
           ++ exact Hnoroute.
        -- destruct (bounded_revocation_under_partition commit_fn st' pk e_rev t_rev
                       Hreach' Hrev' Hpast v nd Hnd)
             as [_ [Hnodel Hnoroute]].
           split; [exact Hnodel | exact Hnoroute].
Qed.

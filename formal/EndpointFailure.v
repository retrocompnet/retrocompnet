From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types KeyTable DistributedNetwork Proofs CRDT.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Endpoint Failure Modes, Real [Step_NodeReboot] Anti-Rollback, No-RTC
      Clock Skew, SD Card Loss & Key Replacement, and Active Compromised
      Endpoint Blast Radius

    This module builds on [Types], [KeyTable], [DistributedNetwork], [Proofs],
    and [CRDT] using strictly Rocq 9.3.0's [Corelib] with zero axioms and zero
    admitted proofs.

    It formalizes five core endpoint failure modes:
    1. Endpoint crash / offline isolation ([NodeOfflineStep], [NodeOfflineSteps],
       [endpoint_crash_isolates_other_peers]): a crashed endpoint [c] has zero
       blast radius on direct P2P ([DirectP2P]) or blind-relayed ([BlindRelay])
       connectivity between any other active synced peers [u <> v];
    2. Real [Step_NodeReboot] durable anti-rollback and cold-boot re-hydration
       ([endpoint_reboot_preserves_anti_rollback]): executing [Step_NodeReboot]
       clears volatile [nd_local_table] to [None] and [nd_delivered] to [[]]
       while preserving [SysInv], persisted [nd_max_epoch], and [nd_rev_set];
       allows cold-boot re-hydration at [kt_epoch = nd_max_epoch] ONLY when
       [nd_local_table = None] while strictly rejecting [kt_epoch < nd_max_epoch]
       (matching [endpoint/syncer]);
    3. Raspberry Pi no-RTC clock-skew analysis
       ([pi_wall_clock_skew_bypass_diagnosis] and
       [monotonic_lease_defeats_rtc_skew]): constructively diagnoses how a
       wall-clock-only expiry check fails open when an RTC-less Pi boots at
       [wall_time = 0] (1970-01-01), and proves that [lease_valid_dual]
       rejects malformed tables ([kt_expires_at <= kt_issued_at]) and enforces
       fail-closed expiry within [<= LEASE_TTL] of table acceptance regardless
       of arbitrary wall-clock skew;
    4. SD card loss & key replacement safety
       ([sd_loss_revoke_and_reenroll_isolates_old_key]): revoking a lost/stolen
       Pi's key and enrolling a replacement Pi with a fresh key permanently
       isolates [old_pk] while restoring bidirectional direct P2P connectivity
       for [new_pk];
    5. Byzantine / compromised endpoint blast radius
       ([AdversaryAction], [adversary_action_is_step],
       [compromised_endpoint_blast_radius_bounded]): includes active enrolled
       unrevoked compromised-node IP spoofing ([Step_CompromisedActiveSpoof])
       and proves that honest receivers STILL strictly reject any packet whose
       [dp_src_ip] is not owned by the sender's authenticated [pr_pubkey]
       (WireGuard [AllowedIPs] cryptokey routing). *)

(** ** 1. Endpoint Crash / Offline Isolation *)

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
    nd_u.(nd_local_table) = Some st.(server).(srv_table) ->
    nd_v.(nd_local_table) = Some st.(server).(srv_table) ->
    lease_valid st.(sys_time) st.(server).(srv_table) ->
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
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (reachable_server_wf commit_fn st Hreach) as [Hwf _].
  pose proof (lookup_by_key_complete commit_fn _ rec_u Hwf Hru_in) as Hlu_u.
  pose proof (lookup_by_key_complete commit_fn _ rec_v Hwf Hrv_in) as Hlu_v.
  pose proof (lookup_by_ip_complete commit_fn _ rec_v ip_v Hwf Hrv_in Hown_v) as Hlu_ipv.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st u nd_u rec_u Hinv Hnd_u Hru_in) as Hnrev_uu.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st u nd_u rec_v Hinv Hnd_u Hrv_in) as Hnrev_uv.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st v nd_v rec_u Hinv Hnd_v Hru_in) as Hnrev_vu.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st v nd_v rec_v Hinv Hnd_v Hrv_in) as Hnrev_vv.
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
    assert (Hstep1 : NodeOfflineStep commit_fn c st st1).
    {
      split; [| reflexivity].
      eapply Step_SendDirect
        with (nid := u) (nd := nd_u) (local_kt := st.(server).(srv_table))
             (self_rec := rec_u) (peer_rec := rec_v).
      - exact Hnd_u.
      - exact Htab_u.
      - exact Hlease.
      - rewrite Hpku. exact Hlu_u.
      - exact Hown_u.
      - exact Hlu_ipv.
      - exact Hnrev_uv.
      - rewrite Hpku. exact Hnrev_uu.
    }
    assert (Hstep2 : NodeOfflineStep commit_fn c st1 st2).
    {
      split.
      - eapply Step_ReceiveDirect
          with (nid := v) (nd := nd_v) (local_kt := st.(server).(srv_table))
               (pkt := pkt_d) (sender_rec := rec_u) (self_rec := rec_v).
        + exact Hnd_v.
        + exact Htab_v.
        + simpl. left; reflexivity.
        + exact Hlease.
        + simpl. rewrite Hpku. exact Hnrev_vu.
        + simpl. symmetry; exact Hpkv.
        + simpl. rewrite Hpku. exact Hlu_u.
        + simpl. exact Hown_u.
        + rewrite Hpkv. exact Hlu_v.
        + simpl. exact Hown_v.
        + rewrite Hpkv. exact Hnrev_vv.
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
    assert (Hstep1 : NodeOfflineStep commit_fn c st st1).
    {
      split; [| reflexivity].
      eapply Step_SendViaBlindRelay
        with (nid := u) (nd := nd_u) (local_kt := st.(server).(srv_table))
             (self_rec := rec_u) (peer_rec := rec_v).
      - exact Hnd_u.
      - exact Htab_u.
      - exact Hlease.
      - rewrite Hpku. exact Hlu_u.
      - exact Hown_u.
      - exact Hlu_ipv.
      - exact Hnrev_uv.
      - rewrite Hpku. exact Hnrev_uu.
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
      - eapply Step_ReceiveDirect
          with (nid := v) (nd := nd_v) (local_kt := st.(server).(srv_table))
               (pkt := pkt_r) (sender_rec := rec_u) (self_rec := rec_v).
        + exact Hnd_v.
        + exact Htab_v.
        + simpl. left; reflexivity.
        + exact Hlease.
        + simpl. rewrite Hpku. exact Hnrev_vu.
        + simpl. symmetry; exact Hpkv.
        + simpl. rewrite Hpku. exact Hlu_u.
        + simpl. exact Hown_u.
        + rewrite Hpkv. exact Hlu_v.
        + simpl. exact Hown_v.
        + rewrite Hpkv. exact Hnrev_vv.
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

(** ** 2. Durable Anti-Rollback & Cold-Boot Re-Hydration Across [Step_NodeReboot] *)

(** Real [Step_NodeReboot] transition semantics:
    1. Executing [Step_NodeReboot] on any reachable state [st] produces a
       [Reachable] state [st_r] preserving [SysInv] where [nd_r] has cleared
       volatile state ([nd_local_table = None], [nd_delivered = []]) and
       preserved durable SQLite state ([nd_id], [nd_pubkey], [nd_max_epoch],
       [nd_rev_set]);
    2. Cold-boot re-hydration at exact persisted epoch
       [cm.(cm_table).(kt_epoch) = nd.(nd_max_epoch)] IS permitted by
       [Step_NodeSync] strictly while [nd_local_table = None] (and once
       re-hydrated to [Some kt], same-epoch replays are again rejected);
    3. Strictly older tables ([kt.(kt_epoch) < nd.(nd_max_epoch)]) are ALWAYS
       rejected by [Step_NodeSync], and across ANY subsequent multi-step
       execution [Steps commit_fn st_r st'], [u]'s high-water mark stays
       [>= nd.(nd_max_epoch)] and its [nd_rev_set] only grows;
    4. If all signed control snapshots on the network have
       [kt_epoch < nd.(nd_max_epoch)], NO [Step] from [st_r] can install any
       table onto [u]. *)
Theorem endpoint_reboot_preserves_anti_rollback :
  forall commit_fn st u nd,
    Reachable commit_fn st ->
    st.(nodes) u = Some nd ->
    exists st_r nd_r,
      Step commit_fn st st_r /\
      Reachable commit_fn st_r /\
      SysInv commit_fn st_r /\
      st_r.(nodes) u = Some nd_r /\
      nd_r.(nd_id) = nd.(nd_id) /\
      nd_r.(nd_pubkey) = nd.(nd_pubkey) /\
      nd_r.(nd_local_table) = None /\
      nd_r.(nd_max_epoch) = nd.(nd_max_epoch) /\
      nd_r.(nd_rev_set) = nd.(nd_rev_set) /\
      nd_r.(nd_delivered) = [] /\
      (* Cold-boot re-hydration at exact nd_max_epoch succeeds ONLY while None *)
      (forall cm,
         In cm st_r.(net_ctrl) ->
         cm.(cm_signed) = true ->
         cm.(cm_table).(kt_epoch) = nd.(nd_max_epoch) ->
         lease_valid st_r.(sys_time) cm.(cm_table) ->
         exists st_h nd_h,
           Step commit_fn st_r st_h /\
           Reachable commit_fn st_h /\
           st_h.(nodes) u = Some nd_h /\
           nd_h.(nd_local_table) = Some cm.(cm_table) /\
           nd_h.(nd_max_epoch) = nd.(nd_max_epoch) /\
           (* Once re-hydrated to Some, same-epoch sync is again rejected *)
           ~ (nd_h.(nd_max_epoch) < cm.(cm_table).(kt_epoch) \/
              (nd_h.(nd_local_table) = None /\
               nd_h.(nd_max_epoch) = cm.(cm_table).(kt_epoch)))) /\
      (* Strictly older tables are ALWAYS rejected, even across arbitrary future steps *)
      (forall st',
         Steps commit_fn st_r st' ->
         exists nd',
           st'.(nodes) u = Some nd' /\
           nd.(nd_max_epoch) <= nd'.(nd_max_epoch) /\
           (forall c, In c nd.(nd_rev_set) -> In c nd'.(nd_rev_set)) /\
           forall kt,
             kt.(kt_epoch) < nd.(nd_max_epoch) ->
             ~ (nd'.(nd_max_epoch) < kt.(kt_epoch) \/
                (nd'.(nd_local_table) = None /\
                 nd'.(nd_max_epoch) = kt.(kt_epoch)))) /\
      (* If all signed network snapshots are strictly older, no Step installs a table *)
      ((forall cm,
          In cm st.(net_ctrl) ->
          cm.(cm_signed) = true ->
          cm.(cm_table).(kt_epoch) < nd.(nd_max_epoch)) ->
       forall st' nd',
         Step commit_fn st_r st' ->
         st'.(nodes) u = Some nd' ->
         nd'.(nd_local_table) = None /\
         nd'.(nd_max_epoch) = nd.(nd_max_epoch)).
Proof.
  intros commit_fn st u nd Hreach Hnd.
  set (nd_r := {|
    nd_id := nd.(nd_id);
    nd_pubkey := nd.(nd_pubkey);
    nd_local_table := None;
    nd_max_epoch := nd.(nd_max_epoch);
    nd_rev_set := nd.(nd_rev_set);
    nd_delivered := [];
  |}).
  set (st_r := {|
    sys_time := st.(sys_time);
    server := st.(server);
    nodes := update_node st.(nodes) u nd_r;
    net_ctrl := st.(net_ctrl);
    net_deltas := st.(net_deltas);
    net_data := st.(net_data);
    net_relay := st.(net_relay);
  |}).
  assert (Hstep_r : Step commit_fn st st_r)
    by (eapply Step_NodeReboot; exact Hnd).
  assert (Hreach_r : Reachable commit_fn st_r)
    by exact (Steps_Snoc commit_fn init_state st st_r Hreach Hstep_r).
  assert (Hinv_r : SysInv commit_fn st_r)
    by exact (SysInv_reachable commit_fn st_r Hreach_r).
  assert (Hnd_r : st_r.(nodes) u = Some nd_r)
    by (simpl; rewrite update_node_eq; reflexivity).
  exists st_r, nd_r.
  split; [exact Hstep_r |].
  split; [exact Hreach_r |].
  split; [exact Hinv_r |].
  split; [exact Hnd_r |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split.
  - (* Cold-boot re-hydration at exact persisted epoch *)
    intros cm Hcm Hsig Hep Hlease.
    set (nd_h := {|
      nd_id := nd_r.(nd_id);
      nd_pubkey := nd_r.(nd_pubkey);
      nd_local_table := Some cm.(cm_table);
      nd_max_epoch := cm.(cm_table).(kt_epoch);
      nd_rev_set := nd_r.(nd_rev_set);
      nd_delivered := nd_r.(nd_delivered);
    |}).
    set (st_h := {|
      sys_time := st_r.(sys_time);
      server := st_r.(server);
      nodes := update_node st_r.(nodes) u nd_h;
      net_ctrl := st_r.(net_ctrl);
      net_deltas := st_r.(net_deltas);
      net_data := st_r.(net_data);
      net_relay := st_r.(net_relay);
    |}).
    assert (Hstep_h : Step commit_fn st_r st_h).
    {
      eapply Step_NodeSync with (nid := u) (nd := nd_r) (cm := cm).
      - exact Hnd_r.
      - exact Hcm.
      - exact Hsig.
      - right. split; [reflexivity | simpl; symmetry; exact Hep].
      - exact Hlease.
    }
    exists st_h, nd_h.
    split; [exact Hstep_h |].
    split; [exact (Steps_Snoc commit_fn init_state st_r st_h Hreach_r Hstep_h) |].
    split; [simpl; rewrite update_node_eq; reflexivity |].
    split; [reflexivity |].
    split; [simpl; exact Hep |].
    intros [Hlt | [Hnone _]].
    + simpl in Hlt. exact (nat_lt_irrefl _ Hlt).
    + simpl in Hnone. discriminate.
  - split.
    + (* Anti-rollback & rev_set durability across all future Steps *)
      intros st' Hsteps.
      destruct (node_epoch_monotone commit_fn st_r st' u nd_r Hsteps Hnd_r)
        as [nd' [Hnd' Hle]].
      destruct (node_rev_set_monotone commit_fn st_r st' u nd_r Hsteps Hnd_r)
        as [nd'' [Hnd'' Hsub]].
      rewrite Hnd' in Hnd''. inversion Hnd''; subst nd''.
      exists nd'.
      split; [exact Hnd' |].
      split; [exact Hle |].
      split; [exact Hsub |].
      intros kt Hkt_lt [Hgt | [_ Heq]].
      * exact (nat_lt_irrefl _ (nat_lt_le_trans _ _ _ Hkt_lt (nat_le_trans _ _ _ Hle (le_S_n _ _ (le_S _ _ Hgt))))).
      * rewrite <- Heq in Hkt_lt. exact (nat_lt_not_le _ _ Hkt_lt Hle).
    + (* Strictly older network snapshots cannot install any table after reboot *)
      intros Hctrl st' nd' Hstep Hnd'.
      assert (Hctrl_r :
        forall cm,
          In cm st_r.(net_ctrl) ->
          cm.(cm_signed) = true ->
          cm.(cm_table).(kt_epoch) < nd.(nd_max_epoch)) by exact Hctrl.
      clearbody st_r.
      destruct Hstep; simpl in *;
        try (rewrite Hnd_r in Hnd'; inversion Hnd'; subst; split; reflexivity).
      * (* Step_EnrollNode *)
        destruct (nat_eq_dec u nid) as [-> | Hne].
        -- rewrite H in Hnd_r. discriminate.
        -- rewrite update_node_neq in Hnd' by exact Hne.
           rewrite Hnd_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
      * (* Step_KeyRotate *)
        destruct (nat_eq_dec u nid) as [-> | Hne].
        -- rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
           rewrite H0 in Hnd_r. inversion Hnd_r; subst. split; reflexivity.
        -- rewrite update_node_neq in Hnd' by exact Hne.
           rewrite Hnd_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
      * (* Step_NodeSync *)
        destruct (nat_eq_dec u nid) as [-> | Hne].
        -- rewrite H in Hnd_r. inversion Hnd_r; subst.
           exfalso.
           pose proof (Hctrl_r cm H0 H1) as Hcm_lt.
           destruct H2 as [Hgt | [_ Heq]].
           ++ exact (nat_lt_irrefl _ (nat_lt_trans _ _ _ Hcm_lt Hgt)).
           ++ simpl in Heq. rewrite Heq in Hcm_lt. exact (nat_lt_irrefl _ Hcm_lt).
        -- rewrite update_node_neq in Hnd' by exact Hne.
           rewrite Hnd_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
      * (* Step_NodeSyncDelta: impossible because nd_local_table = None *)
        destruct (nat_eq_dec u nid) as [-> | Hne].
        -- rewrite H in Hnd_r. inversion Hnd_r; subst.
           simpl in H0. discriminate.
        -- rewrite update_node_neq in Hnd' by exact Hne.
           rewrite Hnd_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
      * (* Step_NodeReboot *)
        destruct (nat_eq_dec u nid) as [-> | Hne].
        -- rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
           rewrite H in Hnd_r. inversion Hnd_r; subst. split; reflexivity.
        -- rewrite update_node_neq in Hnd' by exact Hne.
           rewrite Hnd_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
      * (* Step_MergeRevocation *)
        destruct (nat_eq_dec u nid) as [-> | Hne].
        -- rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
           rewrite H in Hnd_r. inversion Hnd_r; subst. split; reflexivity.
        -- rewrite update_node_neq in Hnd' by exact Hne.
           rewrite Hnd_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
      * (* Step_ReceiveDirect: impossible because nd_local_table = None *)
        destruct (nat_eq_dec u nid) as [-> | Hne].
        -- rewrite H in Hnd_r. inversion Hnd_r; subst.
           simpl in H0. discriminate.
        -- rewrite update_node_neq in Hnd' by exact Hne.
           rewrite Hnd_r in Hnd'. inversion Hnd'; subst. split; reflexivity.
Qed.

(** ** 3. Raspberry Pi No-RTC Clock-Skew Diagnosis & Dual-Clock Remedy *)

Definition lease_valid_wall_only (wall_time : nat) (kt : KeyTable) : Prop :=
  wall_time <= kt.(kt_expires_at).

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

(** Hardened dual-clock lease check rejecting non-positive lease windows
    ([kt_expires_at <= kt_issued_at]) and bounding validity by BOTH wall time
    and monotonic elapsed time since table acceptance ([mono_elapsed <=
    kt_expires_at - kt_issued_at <= LEASE_TTL]). *)
Definition lease_valid_dual (wall_time mono_elapsed : nat) (kt : KeyTable) : Prop :=
  kt.(kt_issued_at) < kt.(kt_expires_at) /\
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
       ~ lease_valid_dual wall_time mono_elapsed kt) /\
    (forall bad_kt wall_time mono_elapsed,
       bad_kt.(kt_expires_at) <= bad_kt.(kt_issued_at) ->
       ~ lease_valid_dual wall_time mono_elapsed bad_kt).
Proof.
  intros commit_fn st kt Hinv Hhist.
  pose proof (proj1 (Forall_forall _ _) (inv_history_times _ _ Hinv) kt Hhist) as [_ Hexp].
  assert (Hspan : kt.(kt_expires_at) - kt.(kt_issued_at) <= LEASE_TTL)
    by exact (nat_le_add_sub _ _ _ Hexp).
  split; [exact Hspan |].
  split.
  - intros wall_time mono_elapsed Hmono [_ [_ Hmono_le]].
    exact (nat_lt_not_le _ _ Hmono (nat_le_trans _ _ _ Hmono_le Hspan)).
  - split.
    + intros wall_time mono_elapsed Hfast [_ [Hwall_le _]].
      exact (nat_lt_not_le _ _ Hfast Hwall_le).
    + intros bad_kt wall_time mono_elapsed Hbad [Hwin _].
      exact (nat_lt_not_le _ _ Hwin Hbad).
Qed.

(** ** 4. SD Card Loss & Key Replacement Safety *)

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
    (forall h, commit_opt = Some h ->
       forall r,
         In r st.(server).(srv_table).(kt_entries) ->
         r.(pr_node) <> old_nid ->
         r.(pr_mlkem_commit) <> Some h) ->
    exists st1 st2 st3 st4 e_rev t_rev,
      e_rev = S st.(server).(srv_epoch) /\
      t_rev = st.(sys_time) /\
      Step commit_fn st st1 /\
      Step commit_fn st1 st2 /\
      In (old_rec.(pr_pubkey), e_rev, t_rev) st2.(server).(srv_revoked) /\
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
            (forall local_kt dst_ip peer_rec,
               nd_v.(nd_local_table) = Some local_kt ->
               lookup_by_ip local_kt dst_ip = Some peer_rec ->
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
            (forall local_kt,
               nd_v.(nd_local_table) = Some local_kt ->
               lease_valid st_fut.(sys_time) local_kt ->
               lookup_by_key local_kt old_rec.(pr_pubkey) = None /\
               forall dst_ip peer_rec,
                 lookup_by_ip local_kt dst_ip = Some peer_rec ->
                 peer_rec.(pr_pubkey) <> old_rec.(pr_pubkey)))) /\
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
    Hown_peer Hnew_none Hnew_lu_none Hnew_pk_fresh Hmgmt_new Hip_unused_rest Hcm_unused_rest.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (inv_nodes _ _ Hinv peer_nid nd_peer Hnd_peer) as [Hpeer_ep_le _].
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
  assert (Hstep1 : Step commit_fn st st1)
    by (eapply Step_RevokeNode with (nid := old_nid) (r := old_rec); exact Hold_lu).

  (* Step 2: NOC enrolls replacement Pi new_nid with fresh new_pk (using canonical upsert_peer) *)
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
    kt_entries := upsert_peer new_rec tab1.(kt_entries);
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
    nd_local_table := None;
    nd_max_epoch := 0;
    nd_rev_set := [];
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
  assert (Hcm_unused1 :
    forall h, commit_opt = Some h ->
      forall r, In r tab1.(kt_entries) -> r.(pr_mlkem_commit) <> Some h).
  {
    intros h Hh r Hr. simpl in Hr.
    unfold remove_peer_from_list in Hr.
    apply filter_In in Hr. destruct Hr as [Hr_in Hneg].
    apply (Hcm_unused_rest h Hh r Hr_in).
    apply nat_eqb_neq.
    destruct (Nat.eqb r.(pr_node) old_nid); simpl in Hneg; [discriminate | reflexivity].
  }
  assert (Hstep2 : Step commit_fn st1 st2).
  {
    eapply Step_EnrollNode
      with (nid := new_nid) (pk := new_pk) (mgmt_ip := new_mgmt_ip)
           (underlay := new_underlay) (commit_opt := commit_opt);
      assumption.
  }
  assert (Hreach2 : Reachable commit_fn st2)
    by (eapply Steps_Snoc; [eapply Steps_Snoc; [exact Hreach | exact Hstep1] | exact Hstep2]).
  assert (Hrev2 : In (old_rec.(pr_pubkey), e_rev, t_rev) st2.(server).(srv_revoked))
    by (simpl; left; reflexivity).

  (* Step 3: Replacement Pi new_nid syncs to tab2 *)
  set (nd_new_synced := {|
    nd_id := nd_new_init.(nd_id);
    nd_pubkey := nd_new_init.(nd_pubkey);
    nd_local_table := Some tab2;
    nd_max_epoch := e_enroll;
    nd_rev_set := nd_new_init.(nd_rev_set);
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
    - left. simpl. unfold e_enroll, e_rev. apply le_n_S. apply nat_le_0_l.
    - exact (lease_valid_fresh_window st.(sys_time)).
  }

  (* Step 4: Honest peer peer_nid syncs to tab2 *)
  set (nd_peer_synced := {|
    nd_id := nd_peer.(nd_id);
    nd_pubkey := nd_peer.(nd_pubkey);
    nd_local_table := Some tab2;
    nd_max_epoch := e_enroll;
    nd_rev_set := nd_peer.(nd_rev_set);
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
    - left. simpl. unfold e_enroll, e_rev.
      apply le_S. apply le_n_S. exact Hpeer_ep_le.
    - exact (lease_valid_fresh_window st.(sys_time)).
  }
  assert (Hreach4 : Reachable commit_fn st4)
    by (eapply Steps_Snoc; [eapply Steps_Snoc; [exact Hreach2 | exact Hstep3] | exact Hstep4]).
  assert (Hnd_new4 : st4.(nodes) new_nid = Some nd_new_synced)
    by (simpl; rewrite update_node_neq by exact Hnew_peer; apply update_node_eq).
  assert (Hnd_peer4 : st4.(nodes) peer_nid = Some nd_peer_synced)
    by (simpl; apply update_node_eq).
  assert (Hnew_rec_in4 : In new_rec st4.(server).(srv_table).(kt_entries))
    by (simpl; apply upsert_peer_in_head).
  assert (Hpeer_rec_in4 : In rec_peer st4.(server).(srv_table).(kt_entries)).
  {
    simpl. apply upsert_peer_in_other.
    - unfold remove_peer_from_list. apply filter_In. split; [exact Hrec_peer_in |].
      rewrite Hrec_peer_id, (proj2 (nat_eqb_neq _ _) Hpeer_old). reflexivity.
    - simpl. rewrite Hrec_peer_id. exact Hpeer_new.
  }
  assert (Hown_new : peer_owns_ip new_rec new_mgmt_ip)
    by (unfold peer_owns_ip, peer_allowed_ips; simpl; left; reflexivity).
  assert (Hlease4 : lease_valid st4.(sys_time) st4.(server).(srv_table))
    by exact (lease_valid_fresh_window st.(sys_time)).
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
  - intros st_fut Hsteps_fut.
    assert (Hreach_fut : Reachable commit_fn st_fut)
      by exact (Steps_trans commit_fn init_state st2 st_fut Hreach2 Hsteps_fut).
    assert (Hrev_fut : In (old_rec.(pr_pubkey), e_rev, t_rev) st_fut.(server).(srv_revoked))
      by exact (srv_revoked_monotone commit_fn st2 st_fut _ Hsteps_fut Hrev2).
    split.
    + intros v nd_v Hnd_v Hge.
      exact (proj2 (revocation_enforced_after_sync commit_fn st_fut
                      old_rec.(pr_pubkey) e_rev t_rev Hreach_fut Hrev_fut)
               v nd_v Hnd_v Hge).
    + intros Hpast v nd_v Hnd_v.
      destruct (bounded_revocation_under_partition commit_fn st_fut
                  old_rec.(pr_pubkey) e_rev t_rev Hreach_fut Hrev_fut Hpast v nd_v Hnd_v)
        as [_ [Hnodel Hnoroute]].
      split; [exact Hnodel | exact Hnoroute].
  - split; [exact Hstep3 |].
    split; [exact Hstep4 |].
    split; [exact Hp2p_out | exact Hp2p_in].
Qed.

(** ** 5. Byzantine / Compromised Endpoint Blast Radius (Including Active Spoofing) *)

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
      mode <> CentralCoord ->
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
| Adv_CompromisedActiveSpoof :
    forall nid nd r recv_pk spoofed_src_ip dst_ip payload mode,
      st.(nodes) nid = Some nd ->
      In r st.(server).(srv_table).(kt_entries) ->
      r.(pr_node) = nid ->
      nd.(nd_pubkey) = r.(pr_pubkey) ->
      mode <> CentralCoord ->
      st' = {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := {|
          dp_sender_pk := nd.(nd_pubkey);
          dp_receiver_pk := recv_pk;
          dp_src_ip := spoofed_src_ip;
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
      mode <> CentralCoord ->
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
  destruct Hadv; subst st'; repeat split.
  - apply Step_AdversaryForgeControl.
  - apply Step_AdversaryForgeDelta.
  - apply Step_AdversarySpoofData; assumption.
  - eapply Step_CompromisedActiveSpoof; eassumption.
  - eapply Step_RevokedOrCompromisedSend; eassumption.
  - eapply Step_RevokedOrCompromisedSendRelay; eassumption.
Qed.

(** Bounded Byzantine / Compromised Endpoint Blast Radius (including active,
    enrolled, unrevoked compromised endpoints executing
    [Step_CompromisedActiveSpoof]):
    1. Control-Plane Integrity: every honest node's installed [Some kt] remains
       an authentic [srv_history] table satisfying [WF_KeyTable commit_fn];
    2. Cryptokey Source Authentication & No Outsider Delivery;
    3. Active Compromised-Endpoint IP-Spoofing Rejection: even BEFORE
       revocation, if an active compromised node crafts a packet with any
       [spoofed_src_ip] not owned by its authenticated [pr_pubkey] in honest
       receiver [v]'s local table [kt] (e.g., spoofing another peer's IP), NO
       [Step] can deliver that spoofed packet to [v] (WireGuard [AllowedIPs]
       cryptokey routing);
    4. Post-Revocation Containment (synced OR past [LEASE_TTL] even under
       partition). *)
Theorem compromised_endpoint_blast_radius_bounded :
  forall commit_fn st st',
    Reachable commit_fn st ->
    Steps commit_fn st st' ->
    (* 1. Authentic & well-formed local tables on every honest node *)
    (forall v nd kt,
       st'.(nodes) v = Some nd ->
       nd.(nd_local_table) = Some kt ->
       In kt st'.(server).(srv_history) /\
       WF_KeyTable commit_fn kt) /\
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
    (* 3. Active unrevoked compromised node spoofing a foreign/unowned src_ip is strictly rejected *)
    (forall v nd kt sender_rec pkt,
       st'.(nodes) v = Some nd ->
       nd.(nd_local_table) = Some kt ->
       lookup_by_key kt pkt.(dp_sender_pk) = Some sender_rec ->
       ~ peer_owns_ip sender_rec pkt.(dp_src_ip) ->
       forall st'' nd',
         Step commit_fn st' st'' ->
         st''.(nodes) v = Some nd' ->
         In pkt nd'.(nd_delivered) ->
         In pkt nd.(nd_delivered)) /\
    (* 4. Post-revocation containment: synced OR past LEASE_TTL even partitioned *)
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
         (forall local_kt,
            nd.(nd_local_table) = Some local_kt ->
            lease_valid st'.(sys_time) local_kt ->
            lookup_by_key local_kt pk = None /\
            forall dst_ip peer_rec,
              lookup_by_ip local_kt dst_ip = Some peer_rec ->
              peer_rec.(pr_pubkey) <> pk)).
Proof.
  intros commit_fn st st' Hreach Hsteps.
  assert (Hreach' : Reachable commit_fn st')
    by exact (Steps_trans commit_fn init_state st st' Hreach Hsteps).
  split.
  - intros v nd kt Hnd Hkt.
    exact (reachable_nodes_authentic_and_wf commit_fn st' v nd kt Hreach' Hnd Hkt).
  - split.
    + intros v nd pkt Hnd Hpkt.
      exact (delivered_packet_source_authenticated commit_fn st' v nd pkt Hreach' Hnd Hpkt).
    + split.
      * intros v nd pkt Hnd Hout.
        exact (outsider_cannot_deliver commit_fn st' v nd pkt Hreach' Hnd Hout).
      * split.
        -- (* Active compromised-node IP spoofing rejection *)
           intros v nd kt sender_rec pkt Hnd Hkt Hlu Hnot_own st'' nd' Hstep Hnd' Hin'.
           destruct Hstep; simpl in *;
             try (rewrite Hnd in Hnd'; inversion Hnd'; subst; exact Hin').
           ++ destruct (nat_eq_dec v nid) as [-> | Hne].
              ** rewrite H in Hnd. discriminate.
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
           ++ destruct (nat_eq_dec v nid) as [-> | Hne].
              ** rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
                 rewrite H0 in Hnd. inversion Hnd; subst. exact Hin'.
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
           ++ destruct (nat_eq_dec v nid) as [-> | Hne].
              ** rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
                 rewrite H in Hnd. inversion Hnd; subst. exact Hin'.
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
           ++ destruct (nat_eq_dec v nid) as [-> | Hne].
              ** rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
                 rewrite H in Hnd. inversion Hnd; subst. exact Hin'.
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
           ++ destruct (nat_eq_dec v nid) as [-> | Hne].
              ** rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
                 simpl in Hin'. contradiction.
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
           ++ destruct (nat_eq_dec v nid) as [-> | Hne].
              ** rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
                 rewrite H in Hnd. inversion Hnd; subst. exact Hin'.
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
           ++ (* Step_ReceiveDirect *)
              destruct (nat_eq_dec v nid) as [-> | Hne].
              ** rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
                 rewrite H in Hnd. inversion Hnd; subst.
                 destruct Hin' as [<- | Hin_old]; [| exact Hin_old].
                 exfalso.
                 rewrite Hkt in H0. inversion H0; subst local_kt.
                 rewrite Hlu in H5. inversion H5; subst sender_rec0.
                 exact (Hnot_own H6).
              ** rewrite update_node_neq in Hnd' by exact Hne.
                 rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
        -- (* Post-revocation containment *)
           intros pk e_rev t_rev Hrev v nd Hnd Hguard.
           assert (Hrev' : In (pk, e_rev, t_rev) st'.(server).(srv_revoked))
             by exact (srv_revoked_monotone commit_fn st st' _ Hsteps Hrev).
           destruct Hguard as [Hsynced | Hpast].
           ++ pose proof (revocation_enforced_after_sync commit_fn st' pk e_rev t_rev Hreach' Hrev')
                as [Hhist_none Hnode_enf].
              destruct (Hnode_enf v nd Hnd Hsynced) as [Hnodel Hnoroute].
              split; [exact Hnodel |].
              intros local_kt Hkt _.
              pose proof (SysInv_reachable commit_fn st' Hreach') as Hinv'.
              destruct (inv_nodes _ _ Hinv' v nd Hnd) as [_ [Htab _]].
              destruct (Htab local_kt Hkt) as [Hlt_hist Hlt_ep].
              split.
              ** apply Hhist_none; [exact Hlt_hist | rewrite Hlt_ep; exact Hsynced].
              ** intros dst_ip peer_rec Hlu. exact (Hnoroute local_kt dst_ip peer_rec Hkt Hlu).
           ++ destruct (bounded_revocation_under_partition commit_fn st' pk e_rev t_rev
                          Hreach' Hrev' Hpast v nd Hnd)
                as [_ [Hnodel Hnoroute]].
              split; [exact Hnodel | exact Hnoroute].
Qed.

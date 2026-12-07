From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types KeyTable.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Asynchronous Distributed Transition System for Retrocomp Network (RCN)

    Models:
    - A central control-plane server publishing canonically sorted,
      epoch-monotone, time-leased signed [KeyTable]s and signed incremental
      [KeyTableDelta]s bound to their authoritative target table
      ([full_table_sha384]);
    - In-person ML-KEM-1024 commitment enrollment, globally unique commitments,
      re-commitment clearing stale registered keys, and registration binding
      (Option A), parameterized over an arbitrary hash/commitment function
      [commit_fn : MLKEMPubKey -> MLKEMCommit];
    - A global discrete clock [sys_time] with fail-closed lease expiry
      ([lease_valid] enforcing [kt_issued_at < kt_expires_at]);
    - Per-node durable [nd_max_epoch] and out-of-band [RevocationGSet]
      ([nd_rev_set]) surviving [Step_NodeReboot], with cold-boot re-hydration
      allowed at [kt_epoch = nd_max_epoch] strictly when [nd_local_table = None];
    - Direct WireGuard P2P data transit ([DirectP2P]) and DERP-style untrusted
      blind encrypted relay fallback ([BlindRelay]) — with [CentralCoord]
      explicitly present in [TransitMode] and never produced on the data plane;
    - Dolev-Yao control-plane and delta forgery, outsider spoofing, active
      compromised-node source-IP spoofing ([Step_CompromisedActiveSpoof]),
      packet loss, and revoked/compromised peer flooding (direct or relayed). *)

Record ServerState := {
  srv_epoch : nat;
  srv_table : KeyTable;
  srv_revoked : list (PubKey * nat * nat);
  srv_ever_keys : list PubKey;
  srv_history : list KeyTable;
}.

Record ControlMsg := {
  cm_signed : bool;
  cm_table : KeyTable;
}.

Record DeltaMsg := {
  dm_signed : bool;
  dm_delta : KeyTableDelta;
  dm_target : KeyTable;
}.

Record DataPacket := {
  dp_sender_pk : PubKey;
  dp_receiver_pk : PubKey;
  dp_src_ip : OverlayIP;
  dp_dst_ip : OverlayIP;
  dp_payload : nat;
  dp_mode : TransitMode;
}.

Record NodeState := {
  nd_id : NodeId;
  nd_pubkey : PubKey;
  nd_local_table : option KeyTable;
  nd_max_epoch : nat;
  nd_rev_set : RevocationGSet;
  nd_delivered : list DataPacket;
}.

Record SysState := {
  sys_time : nat;
  server : ServerState;
  nodes : NodeId -> option NodeState;
  net_ctrl : list ControlMsg;
  net_deltas : list DeltaMsg;
  net_data : list DataPacket;
  net_relay : list DataPacket;
}.

(** ** Helper Operations on Node Map and Key Tables *)

Definition empty_key_table : KeyTable := {|
  kt_epoch := 0;
  kt_issued_at := 0;
  kt_expires_at := 0;
  kt_entries := [];
|}.

Definition init_server : ServerState := {|
  srv_epoch := 0;
  srv_table := empty_key_table;
  srv_revoked := [];
  srv_ever_keys := [];
  srv_history := [empty_key_table];
|}.

Definition init_state : SysState := {|
  sys_time := 0;
  server := init_server;
  nodes := fun _ => None;
  net_ctrl := [];
  net_deltas := [];
  net_data := [];
  net_relay := [];
|}.

Definition update_node
    (m : NodeId -> option NodeState) (nid : NodeId) (ns : NodeState)
    : NodeId -> option NodeState :=
  fun x => if Nat.eqb x nid then Some ns else m x.

Lemma update_node_eq :
  forall m nid ns, update_node m nid ns nid = Some ns.
Proof.
  intros m nid ns. unfold update_node. rewrite nat_eqb_refl. reflexivity.
Qed.

Lemma update_node_neq :
  forall m nid ns x, x <> nid -> update_node m nid ns x = m x.
Proof.
  intros m nid ns x Hneq. unfold update_node.
  rewrite (proj2 (nat_eqb_neq x nid) Hneq). reflexivity.
Qed.

Definition ip_unused (kt : KeyTable) (ip : OverlayIP) : Prop :=
  forall r, In r kt.(kt_entries) -> ~ peer_owns_ip r ip.

Definition update_peer_in_list
    (nid : NodeId) (f : PeerRecord -> PeerRecord) (entries : list PeerRecord)
    : list PeerRecord :=
  map (fun r => if Nat.eqb r.(pr_node) nid then f r else r) entries.

Definition remove_peer_from_list
    (nid : NodeId) (entries : list PeerRecord) : list PeerRecord :=
  filter (fun r => negb (Nat.eqb r.(pr_node) nid)) entries.

Definition remove_ip_from_list
    (ip : OverlayIP) (ips : list OverlayIP) : list OverlayIP :=
  filter (fun x => negb (Nat.eqb x ip)) ips.

Definition add_client_ip_rec (ip : OverlayIP) (r : PeerRecord) : PeerRecord := {|
  pr_node := r.(pr_node);
  pr_pubkey := r.(pr_pubkey);
  pr_mgmt_ip := r.(pr_mgmt_ip);
  pr_client_ips := ip :: r.(pr_client_ips);
  pr_underlay := r.(pr_underlay);
  pr_mlkem_commit := r.(pr_mlkem_commit);
  pr_mlkem_key := r.(pr_mlkem_key);
|}.

Definition remove_client_ip_rec (ip : OverlayIP) (r : PeerRecord) : PeerRecord := {|
  pr_node := r.(pr_node);
  pr_pubkey := r.(pr_pubkey);
  pr_mgmt_ip := r.(pr_mgmt_ip);
  pr_client_ips := remove_ip_from_list ip r.(pr_client_ips);
  pr_underlay := r.(pr_underlay);
  pr_mlkem_commit := r.(pr_mlkem_commit);
  pr_mlkem_key := r.(pr_mlkem_key);
|}.

Definition set_underlay_rec (u : UnderlayAddr) (r : PeerRecord) : PeerRecord := {|
  pr_node := r.(pr_node);
  pr_pubkey := r.(pr_pubkey);
  pr_mgmt_ip := r.(pr_mgmt_ip);
  pr_client_ips := r.(pr_client_ips);
  pr_underlay := u;
  pr_mlkem_commit := r.(pr_mlkem_commit);
  pr_mlkem_key := r.(pr_mlkem_key);
|}.

Definition rotate_key_rec (new_pk : PubKey) (r : PeerRecord) : PeerRecord := {|
  pr_node := r.(pr_node);
  pr_pubkey := new_pk;
  pr_mgmt_ip := r.(pr_mgmt_ip);
  pr_client_ips := r.(pr_client_ips);
  pr_underlay := r.(pr_underlay);
  pr_mlkem_commit := r.(pr_mlkem_commit);
  pr_mlkem_key := r.(pr_mlkem_key);
|}.

(** Updating an already-registered peer's ML-KEM commitment clears
    [pr_mlkem_key] to [None] whenever the new commitment differs from the
    prior commitment (matching [SetMLKEMCommitment] in [coord/store/store.go]). *)
Definition set_mlkem_commit_rec (h : MLKEMCommit) (r : PeerRecord) : PeerRecord := {|
  pr_node := r.(pr_node);
  pr_pubkey := r.(pr_pubkey);
  pr_mgmt_ip := r.(pr_mgmt_ip);
  pr_client_ips := r.(pr_client_ips);
  pr_underlay := r.(pr_underlay);
  pr_mlkem_commit := Some h;
  pr_mlkem_key :=
    match r.(pr_mlkem_commit) with
    | Some h_old => if Nat.eqb h_old h then r.(pr_mlkem_key) else None
    | None => None
    end;
|}.

Definition register_mlkem_key_rec (mk : MLKEMPubKey) (r : PeerRecord) : PeerRecord := {|
  pr_node := r.(pr_node);
  pr_pubkey := r.(pr_pubkey);
  pr_mgmt_ip := r.(pr_mgmt_ip);
  pr_client_ips := r.(pr_client_ips);
  pr_underlay := r.(pr_underlay);
  pr_mlkem_commit := r.(pr_mlkem_commit);
  pr_mlkem_key := Some mk;
|}.

(** ** Small-Step Asynchronous Distributed Semantics *)

Inductive Step (commit_fn : MLKEMPubKey -> MLKEMCommit) : SysState -> SysState -> Prop :=

| Step_EnrollNode :
    forall st nid pk mgmt_ip underlay commit_opt,
      st.(nodes) nid = None ->
      lookup_by_node st.(server).(srv_table) nid = None ->
      ~ In pk st.(server).(srv_ever_keys) ->
      is_mgmt_ip mgmt_ip ->
      ip_unused st.(server).(srv_table) mgmt_ip ->
      (forall h, commit_opt = Some h ->
         forall r, In r st.(server).(srv_table).(kt_entries) ->
                   r.(pr_mlkem_commit) <> Some h) ->
      let new_epoch := S st.(server).(srv_epoch) in
      let new_rec := {|
        pr_node := nid;
        pr_pubkey := pk;
        pr_mgmt_ip := mgmt_ip;
        pr_client_ips := [];
        pr_underlay := underlay;
        pr_mlkem_commit := commit_opt;
        pr_mlkem_key := None;
      |} in
      let new_table := {|
        kt_epoch := new_epoch;
        kt_issued_at := st.(sys_time);
        kt_expires_at := st.(sys_time) + LEASE_TTL;
        kt_entries := upsert_peer new_rec st.(server).(srv_table).(kt_entries);
      |} in
      let new_srv := {|
        srv_epoch := new_epoch;
        srv_table := new_table;
        srv_revoked := st.(server).(srv_revoked);
        srv_ever_keys := pk :: st.(server).(srv_ever_keys);
        srv_history := new_table :: st.(server).(srv_history);
      |} in
      let new_nd := {|
        nd_id := nid;
        nd_pubkey := pk;
        nd_local_table := None;
        nd_max_epoch := 0;
        nd_rev_set := [];
        nd_delivered := [];
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := new_srv;
        nodes := update_node st.(nodes) nid new_nd;
        net_ctrl := {| cm_signed := true; cm_table := new_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_AllocateClientIP :
    forall st nid r client_ip,
      lookup_by_node st.(server).(srv_table) nid = Some r ->
      is_client_ip client_ip ->
      ip_unused st.(server).(srv_table) client_ip ->
      let new_epoch := S st.(server).(srv_epoch) in
      let new_table := {|
        kt_epoch := new_epoch;
        kt_issued_at := st.(sys_time);
        kt_expires_at := st.(sys_time) + LEASE_TTL;
        kt_entries :=
          update_peer_in_list nid (add_client_ip_rec client_ip)
            st.(server).(srv_table).(kt_entries);
      |} in
      let new_srv := {|
        srv_epoch := new_epoch;
        srv_table := new_table;
        srv_revoked := st.(server).(srv_revoked);
        srv_ever_keys := st.(server).(srv_ever_keys);
        srv_history := new_table :: st.(server).(srv_history);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := new_srv;
        nodes := st.(nodes);
        net_ctrl := {| cm_signed := true; cm_table := new_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_ReleaseClientIP :
    forall st nid r client_ip,
      lookup_by_node st.(server).(srv_table) nid = Some r ->
      In client_ip r.(pr_client_ips) ->
      let new_epoch := S st.(server).(srv_epoch) in
      let new_table := {|
        kt_epoch := new_epoch;
        kt_issued_at := st.(sys_time);
        kt_expires_at := st.(sys_time) + LEASE_TTL;
        kt_entries :=
          update_peer_in_list nid (remove_client_ip_rec client_ip)
            st.(server).(srv_table).(kt_entries);
      |} in
      let new_srv := {|
        srv_epoch := new_epoch;
        srv_table := new_table;
        srv_revoked := st.(server).(srv_revoked);
        srv_ever_keys := st.(server).(srv_ever_keys);
        srv_history := new_table :: st.(server).(srv_history);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := new_srv;
        nodes := st.(nodes);
        net_ctrl := {| cm_signed := true; cm_table := new_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_UpdateUnderlay :
    forall st nid r new_underlay,
      lookup_by_node st.(server).(srv_table) nid = Some r ->
      let new_epoch := S st.(server).(srv_epoch) in
      let new_table := {|
        kt_epoch := new_epoch;
        kt_issued_at := st.(sys_time);
        kt_expires_at := st.(sys_time) + LEASE_TTL;
        kt_entries :=
          update_peer_in_list nid (set_underlay_rec new_underlay)
            st.(server).(srv_table).(kt_entries);
      |} in
      let new_srv := {|
        srv_epoch := new_epoch;
        srv_table := new_table;
        srv_revoked := st.(server).(srv_revoked);
        srv_ever_keys := st.(server).(srv_ever_keys);
        srv_history := new_table :: st.(server).(srv_history);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := new_srv;
        nodes := st.(nodes);
        net_ctrl := {| cm_signed := true; cm_table := new_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_RevokeNode :
    forall st nid r,
      lookup_by_node st.(server).(srv_table) nid = Some r ->
      let new_epoch := S st.(server).(srv_epoch) in
      let new_table := {|
        kt_epoch := new_epoch;
        kt_issued_at := st.(sys_time);
        kt_expires_at := st.(sys_time) + LEASE_TTL;
        kt_entries :=
          remove_peer_from_list nid st.(server).(srv_table).(kt_entries);
      |} in
      let new_srv := {|
        srv_epoch := new_epoch;
        srv_table := new_table;
        srv_revoked := (r.(pr_pubkey), new_epoch, st.(sys_time)) :: st.(server).(srv_revoked);
        srv_ever_keys := st.(server).(srv_ever_keys);
        srv_history := new_table :: st.(server).(srv_history);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := new_srv;
        nodes := st.(nodes);
        net_ctrl := {| cm_signed := true; cm_table := new_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_KeyRotate :
    forall st nid r nd new_pk,
      lookup_by_node st.(server).(srv_table) nid = Some r ->
      st.(nodes) nid = Some nd ->
      ~ In new_pk st.(server).(srv_ever_keys) ->
      let new_epoch := S st.(server).(srv_epoch) in
      let new_table := {|
        kt_epoch := new_epoch;
        kt_issued_at := st.(sys_time);
        kt_expires_at := st.(sys_time) + LEASE_TTL;
        kt_entries :=
          update_peer_in_list nid (rotate_key_rec new_pk)
            st.(server).(srv_table).(kt_entries);
      |} in
      let new_srv := {|
        srv_epoch := new_epoch;
        srv_table := new_table;
        srv_revoked := (r.(pr_pubkey), new_epoch, st.(sys_time)) :: st.(server).(srv_revoked);
        srv_ever_keys := new_pk :: st.(server).(srv_ever_keys);
        srv_history := new_table :: st.(server).(srv_history);
      |} in
      let new_nd := {|
        nd_id := nd.(nd_id);
        nd_pubkey := new_pk;
        nd_local_table := nd.(nd_local_table);
        nd_max_epoch := nd.(nd_max_epoch);
        nd_rev_set := nd.(nd_rev_set);
        nd_delivered := nd.(nd_delivered);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := new_srv;
        nodes := update_node st.(nodes) nid new_nd;
        net_ctrl := {| cm_signed := true; cm_table := new_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_SetMLKEMCommitment :
    forall st nid r h,
      lookup_by_node st.(server).(srv_table) nid = Some r ->
      (forall r', In r' st.(server).(srv_table).(kt_entries) ->
                  r'.(pr_node) <> nid ->
                  r'.(pr_mlkem_commit) <> Some h) ->
      let new_epoch := S st.(server).(srv_epoch) in
      let new_table := {|
        kt_epoch := new_epoch;
        kt_issued_at := st.(sys_time);
        kt_expires_at := st.(sys_time) + LEASE_TTL;
        kt_entries :=
          update_peer_in_list nid (set_mlkem_commit_rec h)
            st.(server).(srv_table).(kt_entries);
      |} in
      let new_srv := {|
        srv_epoch := new_epoch;
        srv_table := new_table;
        srv_revoked := st.(server).(srv_revoked);
        srv_ever_keys := st.(server).(srv_ever_keys);
        srv_history := new_table :: st.(server).(srv_history);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := new_srv;
        nodes := st.(nodes);
        net_ctrl := {| cm_signed := true; cm_table := new_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_RegisterMLKEMKey :
    forall st nid r h mk,
      lookup_by_node st.(server).(srv_table) nid = Some r ->
      r.(pr_mlkem_commit) = Some h ->
      commit_fn mk = h ->
      (forall r', In r' st.(server).(srv_table).(kt_entries) ->
                  r'.(pr_node) <> nid ->
                  r'.(pr_mlkem_key) <> Some mk) ->
      let new_epoch := S st.(server).(srv_epoch) in
      let new_table := {|
        kt_epoch := new_epoch;
        kt_issued_at := st.(sys_time);
        kt_expires_at := st.(sys_time) + LEASE_TTL;
        kt_entries :=
          update_peer_in_list nid (register_mlkem_key_rec mk)
            st.(server).(srv_table).(kt_entries);
      |} in
      let new_srv := {|
        srv_epoch := new_epoch;
        srv_table := new_table;
        srv_revoked := st.(server).(srv_revoked);
        srv_ever_keys := st.(server).(srv_ever_keys);
        srv_history := new_table :: st.(server).(srv_history);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := new_srv;
        nodes := st.(nodes);
        net_ctrl := {| cm_signed := true; cm_table := new_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_RefreshLease :
    forall st,
      let new_epoch := S st.(server).(srv_epoch) in
      let new_table := {|
        kt_epoch := new_epoch;
        kt_issued_at := st.(sys_time);
        kt_expires_at := st.(sys_time) + LEASE_TTL;
        kt_entries := st.(server).(srv_table).(kt_entries);
      |} in
      let new_srv := {|
        srv_epoch := new_epoch;
        srv_table := new_table;
        srv_revoked := st.(server).(srv_revoked);
        srv_ever_keys := st.(server).(srv_ever_keys);
        srv_history := new_table :: st.(server).(srv_history);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := new_srv;
        nodes := st.(nodes);
        net_ctrl := {| cm_signed := true; cm_table := new_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_PublishDelta :
    forall st base next d,
      In base st.(server).(srv_history) ->
      In next st.(server).(srv_history) ->
      DeltaValidFor commit_fn base next d ->
      let dm := {|
        dm_signed := true;
        dm_delta := d;
        dm_target := next;
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := dm :: st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_Tick :
    forall st,
      Step commit_fn st {|
        sys_time := S st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_NodeSync :
    forall st nid nd cm,
      st.(nodes) nid = Some nd ->
      In cm st.(net_ctrl) ->
      cm.(cm_signed) = true ->
      (nd.(nd_max_epoch) < cm.(cm_table).(kt_epoch) \/
       (nd.(nd_local_table) = None /\ nd.(nd_max_epoch) = cm.(cm_table).(kt_epoch))) ->
      lease_valid st.(sys_time) cm.(cm_table) ->
      let new_nd := {|
        nd_id := nd.(nd_id);
        nd_pubkey := nd.(nd_pubkey);
        nd_local_table := Some cm.(cm_table);
        nd_max_epoch := cm.(cm_table).(kt_epoch);
        nd_rev_set := nd.(nd_rev_set);
        nd_delivered := nd.(nd_delivered);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := update_node st.(nodes) nid new_nd;
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_NodeSyncDelta :
    forall st nid nd local_kt dm,
      st.(nodes) nid = Some nd ->
      nd.(nd_local_table) = Some local_kt ->
      In dm st.(net_deltas) ->
      dm.(dm_signed) = true ->
      dm.(dm_delta).(kd_base_epoch) = nd.(nd_max_epoch) ->
      nd.(nd_max_epoch) < dm.(dm_delta).(kd_new_epoch) ->
      dm.(dm_delta).(kd_issued_at) < dm.(dm_delta).(kd_expires_at) ->
      st.(sys_time) <= dm.(dm_delta).(kd_expires_at) ->
      apply_delta local_kt dm.(dm_delta) = dm.(dm_target) ->
      let next_table := apply_delta local_kt dm.(dm_delta) in
      let new_nd := {|
        nd_id := nd.(nd_id);
        nd_pubkey := nd.(nd_pubkey);
        nd_local_table := Some next_table;
        nd_max_epoch := dm.(dm_delta).(kd_new_epoch);
        nd_rev_set := nd.(nd_rev_set);
        nd_delivered := nd.(nd_delivered);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := update_node st.(nodes) nid new_nd;
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_NodeReboot :
    forall st nid nd,
      st.(nodes) nid = Some nd ->
      let new_nd := {|
        nd_id := nd.(nd_id);
        nd_pubkey := nd.(nd_pubkey);
        nd_local_table := None;
        nd_max_epoch := nd.(nd_max_epoch);
        nd_rev_set := nd.(nd_rev_set);
        nd_delivered := [];
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := update_node st.(nodes) nid new_nd;
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_MergeRevocation :
    forall st nid nd gossip,
      st.(nodes) nid = Some nd ->
      (forall pk e t,
         In (mkRevCert pk e t true) gossip ->
         In (pk, e, t) st.(server).(srv_revoked)) ->
      let new_nd := {|
        nd_id := nd.(nd_id);
        nd_pubkey := nd.(nd_pubkey);
        nd_local_table := nd.(nd_local_table);
        nd_max_epoch := nd.(nd_max_epoch);
        nd_rev_set := gset_merge nd.(nd_rev_set) gossip;
        nd_delivered := nd.(nd_delivered);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := update_node st.(nodes) nid new_nd;
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_SendDirect :
    forall st nid nd local_kt self_rec peer_rec src_ip dst_ip payload,
      st.(nodes) nid = Some nd ->
      nd.(nd_local_table) = Some local_kt ->
      lease_valid st.(sys_time) local_kt ->
      lookup_by_key local_kt nd.(nd_pubkey) = Some self_rec ->
      peer_owns_ip self_rec src_ip ->
      lookup_by_ip local_kt dst_ip = Some peer_rec ->
      ~ gset_revoked nd.(nd_rev_set) peer_rec.(pr_pubkey) ->
      ~ gset_revoked nd.(nd_rev_set) nd.(nd_pubkey) ->
      let pkt := {|
        dp_sender_pk := nd.(nd_pubkey);
        dp_receiver_pk := peer_rec.(pr_pubkey);
        dp_src_ip := src_ip;
        dp_dst_ip := dst_ip;
        dp_payload := payload;
        dp_mode := DirectP2P;
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := pkt :: st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_SendViaBlindRelay :
    forall st nid nd local_kt self_rec peer_rec src_ip dst_ip payload,
      st.(nodes) nid = Some nd ->
      nd.(nd_local_table) = Some local_kt ->
      lease_valid st.(sys_time) local_kt ->
      lookup_by_key local_kt nd.(nd_pubkey) = Some self_rec ->
      peer_owns_ip self_rec src_ip ->
      lookup_by_ip local_kt dst_ip = Some peer_rec ->
      ~ gset_revoked nd.(nd_rev_set) peer_rec.(pr_pubkey) ->
      ~ gset_revoked nd.(nd_rev_set) nd.(nd_pubkey) ->
      let pkt := {|
        dp_sender_pk := nd.(nd_pubkey);
        dp_receiver_pk := peer_rec.(pr_pubkey);
        dp_src_ip := src_ip;
        dp_dst_ip := dst_ip;
        dp_payload := payload;
        dp_mode := BlindRelay;
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := pkt :: st.(net_relay);
      |}

| Step_BlindRelayForward :
    forall st pkt,
      In pkt st.(net_relay) ->
      pkt.(dp_mode) = BlindRelay ->
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := pkt :: st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_ReceiveDirect :
    forall st nid nd local_kt pkt sender_rec self_rec,
      st.(nodes) nid = Some nd ->
      nd.(nd_local_table) = Some local_kt ->
      In pkt st.(net_data) ->
      lease_valid st.(sys_time) local_kt ->
      ~ gset_revoked nd.(nd_rev_set) pkt.(dp_sender_pk) ->
      pkt.(dp_receiver_pk) = nd.(nd_pubkey) ->
      lookup_by_key local_kt pkt.(dp_sender_pk) = Some sender_rec ->
      peer_owns_ip sender_rec pkt.(dp_src_ip) ->
      lookup_by_key local_kt nd.(nd_pubkey) = Some self_rec ->
      peer_owns_ip self_rec pkt.(dp_dst_ip) ->
      ~ gset_revoked nd.(nd_rev_set) nd.(nd_pubkey) ->
      let new_nd := {|
        nd_id := nd.(nd_id);
        nd_pubkey := nd.(nd_pubkey);
        nd_local_table := nd.(nd_local_table);
        nd_max_epoch := nd.(nd_max_epoch);
        nd_rev_set := nd.(nd_rev_set);
        nd_delivered := pkt :: nd.(nd_delivered);
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := update_node st.(nodes) nid new_nd;
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_CompromisedActiveSpoof :
    forall st nid nd r recv_pk spoofed_src_ip dst_ip payload mode,
      st.(nodes) nid = Some nd ->
      In r st.(server).(srv_table).(kt_entries) ->
      r.(pr_node) = nid ->
      nd.(nd_pubkey) = r.(pr_pubkey) ->
      mode <> CentralCoord ->
      let pkt := {|
        dp_sender_pk := nd.(nd_pubkey);
        dp_receiver_pk := recv_pk;
        dp_src_ip := spoofed_src_ip;
        dp_dst_ip := dst_ip;
        dp_payload := payload;
        dp_mode := mode;
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := pkt :: st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_RevokedOrCompromisedSend :
    forall st pk e_rev t_rev recv_pk src_ip dst_ip payload mode,
      In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
      mode <> CentralCoord ->
      let pkt := {|
        dp_sender_pk := pk;
        dp_receiver_pk := recv_pk;
        dp_src_ip := src_ip;
        dp_dst_ip := dst_ip;
        dp_payload := payload;
        dp_mode := mode;
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := pkt :: st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_RevokedOrCompromisedSendRelay :
    forall st pk e_rev t_rev recv_pk src_ip dst_ip payload,
      In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
      let pkt := {|
        dp_sender_pk := pk;
        dp_receiver_pk := recv_pk;
        dp_src_ip := src_ip;
        dp_dst_ip := dst_ip;
        dp_payload := payload;
        dp_mode := BlindRelay;
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := pkt :: st.(net_relay);
      |}

| Step_AdversaryForgeControl :
    forall st forged_table,
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := {| cm_signed := false; cm_table := forged_table |} :: st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_AdversaryForgeDelta :
    forall st forged_delta forged_target,
      Step commit_fn st {|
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
      |}

| Step_AdversarySpoofData :
    forall st adv_pk recv_pk src_ip dst_ip payload mode,
      ~ In adv_pk st.(server).(srv_ever_keys) ->
      mode <> CentralCoord ->
      let pkt := {|
        dp_sender_pk := adv_pk;
        dp_receiver_pk := recv_pk;
        dp_src_ip := src_ip;
        dp_dst_ip := dst_ip;
        dp_payload := payload;
        dp_mode := mode;
      |} in
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := pkt :: st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_NetworkDropCtrl :
    forall st l1 cm l2,
      st.(net_ctrl) = l1 ++ cm :: l2 ->
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := l1 ++ l2;
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_NetworkDropDelta :
    forall st l1 dm l2,
      st.(net_deltas) = l1 ++ dm :: l2 ->
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := l1 ++ l2;
        net_data := st.(net_data);
        net_relay := st.(net_relay);
      |}

| Step_NetworkDropData :
    forall st l1 pkt l2,
      st.(net_data) = l1 ++ pkt :: l2 ->
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := l1 ++ l2;
        net_relay := st.(net_relay);
      |}

| Step_NetworkDropRelay :
    forall st l1 pkt l2,
      st.(net_relay) = l1 ++ pkt :: l2 ->
      Step commit_fn st {|
        sys_time := st.(sys_time);
        server := st.(server);
        nodes := st.(nodes);
        net_ctrl := st.(net_ctrl);
        net_deltas := st.(net_deltas);
        net_data := st.(net_data);
        net_relay := l1 ++ l2;
      |}.

(** ** Multi-Step Execution and Reachability *)

Inductive Steps (commit_fn : MLKEMPubKey -> MLKEMCommit) : SysState -> SysState -> Prop :=
| Steps_Refl : forall st, Steps commit_fn st st
| Steps_Snoc : forall st1 st2 st3,
    Steps commit_fn st1 st2 -> Step commit_fn st2 st3 -> Steps commit_fn st1 st3.

Lemma Steps_one :
  forall commit_fn st1 st2, Step commit_fn st1 st2 -> Steps commit_fn st1 st2.
Proof.
  intros commit_fn st1 st2 H. eapply Steps_Snoc; [apply Steps_Refl | exact H].
Qed.

Lemma Steps_trans :
  forall commit_fn st1 st2 st3,
    Steps commit_fn st1 st2 -> Steps commit_fn st2 st3 -> Steps commit_fn st1 st3.
Proof.
  intros commit_fn st1 st2 st3 H12 H23.
  induction H23.
  - exact H12.
  - eapply Steps_Snoc; [apply IHSteps; exact H12 | exact H].
Qed.

Definition Reachable (commit_fn : MLKEMPubKey -> MLKEMCommit) (st : SysState) : Prop :=
  Steps commit_fn init_state st.

From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * WireGuard-Style Key Table and Cryptokey Routing *)

Record PeerRecord := {
  pr_node : NodeId;
  pr_pubkey : PubKey;
  pr_mgmt_ip : OverlayIP;
  pr_client_ips : list OverlayIP;
  pr_underlay : UnderlayAddr;
  pr_mlkem_commit : option MLKEMCommit;
  pr_mlkem_key : option MLKEMPubKey;
}.

Definition peer_allowed_ips (r : PeerRecord) : list OverlayIP :=
  r.(pr_mgmt_ip) :: r.(pr_client_ips).

Definition peer_owns_ip (r : PeerRecord) (ip : OverlayIP) : Prop :=
  In ip (peer_allowed_ips r).

Definition peer_owns_ipb (r : PeerRecord) (ip : OverlayIP) : bool :=
  existsb (Nat.eqb ip) (peer_allowed_ips r).

Lemma peer_owns_ipb_iff :
  forall r ip, peer_owns_ipb r ip = true <-> peer_owns_ip r ip.
Proof.
  intros r ip.
  unfold peer_owns_ipb, peer_owns_ip.
  split; intro H.
  - apply existsb_exists in H.
    destruct H as [x [Hin Heq]].
    apply nat_eqb_eq in Heq. subst. exact Hin.
  - apply existsb_exists.
    exists ip. split; [exact H | apply nat_eqb_refl].
Qed.

Lemma peer_owns_ipb_false_iff :
  forall r ip, peer_owns_ipb r ip = false <-> ~ peer_owns_ip r ip.
Proof.
  intros r ip. split; intro H.
  - intro Hown. apply peer_owns_ipb_iff in Hown. rewrite H in Hown. discriminate.
  - destruct (peer_owns_ipb r ip) eqn:E.
    + exfalso. apply H. apply peer_owns_ipb_iff. exact E.
    + reflexivity.
Qed.

(** Fixed positive lease duration (e.g., 24 discrete hours) for server-signed
    key tables. Every server-published table issued at time [t] expires at
    [t + LEASE_TTL] and fails closed once [sys_time > kt_expires_at]. *)
Definition LEASE_TTL : nat := 24.

Lemma LEASE_TTL_pos : 0 < LEASE_TTL.
Proof.
  unfold LEASE_TTL. apply nat_leb_le. reflexivity.
Qed.

Record KeyTable := {
  kt_epoch : nat;
  kt_issued_at : nat;
  kt_expires_at : nat;
  kt_entries : list PeerRecord;
}.

Definition WF_PeerRecord (commit_fn : MLKEMPubKey -> MLKEMCommit) (r : PeerRecord) : Prop :=
  is_mgmt_ip r.(pr_mgmt_ip) /\
  Forall is_client_ip r.(pr_client_ips) /\
  NoDup r.(pr_client_ips) /\
  match r.(pr_mlkem_key), r.(pr_mlkem_commit) with
  | Some mk, Some h => commit_fn mk = h
  | Some _, None => False
  | None, _ => True
  end.

Lemma WF_PeerRecord_allowed_NoDup :
  forall commit_fn r, WF_PeerRecord commit_fn r -> NoDup (peer_allowed_ips r).
Proof.
  intros commit_fn r [Hmgmt [Hcli [Hnd _]]].
  unfold peer_allowed_ips.
  constructor; [| exact Hnd].
  intro Hin.
  pose proof (proj1 (Forall_forall _ _) Hcli) as Hcli'.
  specialize (Hcli' _ Hin).
  exact (mgmt_client_disjoint _ Hmgmt Hcli').
Qed.

Lemma WF_PeerRecord_mgmt_ip_only :
  forall commit_fn r ip,
    WF_PeerRecord commit_fn r ->
    peer_owns_ip r ip ->
    is_mgmt_ip ip ->
    ip = r.(pr_mgmt_ip).
Proof.
  intros commit_fn r ip [Hmgmt [Hcli _]] Hown Hip.
  unfold peer_owns_ip, peer_allowed_ips in Hown.
  destruct Hown as [Heq | Hin].
  - symmetry; exact Heq.
  - exfalso.
    pose proof (proj1 (Forall_forall _ _) Hcli) as Hcli'.
    exact (mgmt_client_disjoint ip Hip (Hcli' ip Hin)).
Qed.

Lemma WF_PeerRecord_mlkem_commit :
  forall commit_fn r mk,
    WF_PeerRecord commit_fn r ->
    r.(pr_mlkem_key) = Some mk ->
    r.(pr_mlkem_commit) = Some (commit_fn mk).
Proof.
  intros commit_fn r mk [_ [_ [_ Hbind]]] Hmk.
  rewrite Hmk in Hbind.
  destruct r.(pr_mlkem_commit) as [h |].
  - f_equal. symmetry; exact Hbind.
  - contradiction.
Qed.

Definition WF_KeyTable (commit_fn : MLKEMPubKey -> MLKEMCommit) (kt : KeyTable) : Prop :=
  Forall (WF_PeerRecord commit_fn) kt.(kt_entries) /\
  NoDup (map pr_node kt.(kt_entries)) /\
  NoDup (map pr_pubkey kt.(kt_entries)) /\
  (forall r1 r2 ip,
     In r1 kt.(kt_entries) ->
     In r2 kt.(kt_entries) ->
     peer_owns_ip r1 ip ->
     peer_owns_ip r2 ip ->
     r1 = r2) /\
  (forall r1 r2 mk,
     In r1 kt.(kt_entries) ->
     In r2 kt.(kt_entries) ->
     r1.(pr_mlkem_key) = Some mk ->
     r2.(pr_mlkem_key) = Some mk ->
     r1 = r2).

(** ** Lookup Operations *)

Definition lookup_by_node (kt : KeyTable) (nid : NodeId) : option PeerRecord :=
  find (fun r => Nat.eqb r.(pr_node) nid) kt.(kt_entries).

Definition lookup_by_key (kt : KeyTable) (pk : PubKey) : option PeerRecord :=
  find (fun r => Nat.eqb r.(pr_pubkey) pk) kt.(kt_entries).

Definition lookup_by_ip (kt : KeyTable) (ip : OverlayIP) : option PeerRecord :=
  find (fun r => peer_owns_ipb r ip) kt.(kt_entries).

(** ** Soundness and Absence Characterizations *)

Lemma lookup_by_node_sound :
  forall kt nid r,
    lookup_by_node kt nid = Some r ->
    In r kt.(kt_entries) /\ r.(pr_node) = nid.
Proof.
  intros kt nid r H.
  unfold lookup_by_node in H.
  apply find_some in H.
  destruct H as [Hin Heq].
  apply nat_eqb_eq in Heq.
  split; assumption.
Qed.

Lemma lookup_by_key_sound :
  forall kt pk r,
    lookup_by_key kt pk = Some r ->
    In r kt.(kt_entries) /\ r.(pr_pubkey) = pk.
Proof.
  intros kt pk r H.
  unfold lookup_by_key in H.
  apply find_some in H.
  destruct H as [Hin Heq].
  apply nat_eqb_eq in Heq.
  split; assumption.
Qed.

Lemma lookup_by_ip_sound :
  forall kt ip r,
    lookup_by_ip kt ip = Some r ->
    In r kt.(kt_entries) /\ peer_owns_ip r ip.
Proof.
  intros kt ip r H.
  unfold lookup_by_ip in H.
  apply find_some in H.
  destruct H as [Hin Hown].
  apply peer_owns_ipb_iff in Hown.
  split; assumption.
Qed.

Lemma lookup_by_node_none_iff :
  forall kt nid,
    lookup_by_node kt nid = None <->
    forall r, In r kt.(kt_entries) -> r.(pr_node) <> nid.
Proof.
  intros kt nid.
  unfold lookup_by_node.
  split; intros H.
  - intros r Hin. apply nat_eqb_neq. exact (find_none _ _ H r Hin).
  - apply find_none_iff. intros r Hin. apply nat_eqb_neq. exact (H r Hin).
Qed.

Lemma lookup_by_key_none_iff :
  forall kt pk,
    lookup_by_key kt pk = None <->
    forall r, In r kt.(kt_entries) -> r.(pr_pubkey) <> pk.
Proof.
  intros kt pk.
  unfold lookup_by_key.
  split; intros H.
  - intros r Hin. apply nat_eqb_neq. exact (find_none _ _ H r Hin).
  - apply find_none_iff. intros r Hin. apply nat_eqb_neq. exact (H r Hin).
Qed.

Lemma lookup_by_ip_none_iff :
  forall kt ip,
    lookup_by_ip kt ip = None <->
    forall r, In r kt.(kt_entries) -> ~ peer_owns_ip r ip.
Proof.
  intros kt ip.
  unfold lookup_by_ip.
  split; intros H.
  - intros r Hin. apply peer_owns_ipb_false_iff. exact (find_none _ _ H r Hin).
  - apply find_none_iff. intros r Hin. apply peer_owns_ipb_false_iff. exact (H r Hin).
Qed.

(** ** Completeness and Uniqueness Theorems *)

Theorem lookup_by_node_complete :
  forall commit_fn kt r,
    WF_KeyTable commit_fn kt ->
    In r kt.(kt_entries) ->
    lookup_by_node kt r.(pr_node) = Some r.
Proof.
  intros commit_fn kt r [_ [Hnd_node _]] Hin.
  destruct (lookup_by_node kt r.(pr_node)) as [r' |] eqn:E.
  - apply lookup_by_node_sound in E.
    destruct E as [Hin' Hnid'].
    f_equal.
    exact (NoDup_map_unique pr_node _ r' r Hnd_node Hin' Hin Hnid').
  - exfalso.
    exact (proj1 (lookup_by_node_none_iff _ _) E r Hin eq_refl).
Qed.

Theorem lookup_by_key_complete :
  forall commit_fn kt r,
    WF_KeyTable commit_fn kt ->
    In r kt.(kt_entries) ->
    lookup_by_key kt r.(pr_pubkey) = Some r.
Proof.
  intros commit_fn kt r [_ [_ [Hnd_pk _]]] Hin.
  destruct (lookup_by_key kt r.(pr_pubkey)) as [r' |] eqn:E.
  - apply lookup_by_key_sound in E.
    destruct E as [Hin' Hpk'].
    f_equal.
    exact (NoDup_map_unique pr_pubkey _ r' r Hnd_pk Hin' Hin Hpk').
  - exfalso.
    exact (proj1 (lookup_by_key_none_iff _ _) E r Hin eq_refl).
Qed.

Theorem lookup_by_ip_complete :
  forall commit_fn kt r ip,
    WF_KeyTable commit_fn kt ->
    In r kt.(kt_entries) ->
    peer_owns_ip r ip ->
    lookup_by_ip kt ip = Some r.
Proof.
  intros commit_fn kt r ip [_ [_ [_ [Hip_uniq _]]]] Hin Hown.
  destruct (lookup_by_ip kt ip) as [r' |] eqn:E.
  - apply lookup_by_ip_sound in E.
    destruct E as [Hin' Hown'].
    f_equal.
    exact (Hip_uniq r' r ip Hin' Hin Hown' Hown).
  - exfalso.
    exact (proj1 (lookup_by_ip_none_iff _ _) E r Hin Hown).
Qed.

Theorem cryptokey_routing_unique_owner :
  forall commit_fn kt r1 r2 ip,
    WF_KeyTable commit_fn kt ->
    In r1 kt.(kt_entries) ->
    In r2 kt.(kt_entries) ->
    peer_owns_ip r1 ip ->
    peer_owns_ip r2 ip ->
    r1 = r2 /\ lookup_by_ip kt ip = Some r1.
Proof.
  intros commit_fn kt r1 r2 ip Hwf Hin1 Hin2 Hown1 Hown2.
  destruct Hwf as [Hpr [Hnd_node [Hnd_pk [Hip_uniq Hmlkem_uniq]]]].
  split.
  - exact (Hip_uniq r1 r2 ip Hin1 Hin2 Hown1 Hown2).
  - apply (lookup_by_ip_complete commit_fn); try assumption.
    repeat split; assumption.
Qed.

Theorem mgmt_ip_authenticates_node :
  forall commit_fn kt ip r1 r2,
    WF_KeyTable commit_fn kt ->
    is_mgmt_ip ip ->
    In r1 kt.(kt_entries) ->
    In r2 kt.(kt_entries) ->
    peer_owns_ip r1 ip ->
    peer_owns_ip r2 ip ->
    r1 = r2 /\
    ip = r1.(pr_mgmt_ip) /\
    lookup_by_ip kt ip = Some r1 /\
    lookup_by_node kt r1.(pr_node) = Some r1 /\
    lookup_by_key kt r1.(pr_pubkey) = Some r1.
Proof.
  intros commit_fn kt ip r1 r2 Hwf Hmgmt Hin1 Hin2 Hown1 Hown2.
  destruct (cryptokey_routing_unique_owner commit_fn kt r1 r2 ip Hwf Hin1 Hin2 Hown1 Hown2)
    as [Heq Hlu_ip].
  assert (Hpr : Forall (WF_PeerRecord commit_fn) kt.(kt_entries)) by (destruct Hwf; assumption).
  pose proof (proj1 (Forall_forall _ _) Hpr) as Hpr'.
  pose proof (WF_PeerRecord_mgmt_ip_only commit_fn r1 ip (Hpr' r1 Hin1) Hown1 Hmgmt) as Hip_eq.
  repeat split.
  - exact Heq.
  - exact Hip_eq.
  - exact Hlu_ip.
  - exact (lookup_by_node_complete commit_fn kt r1 Hwf Hin1).
  - exact (lookup_by_key_complete commit_fn kt r1 Hwf Hin1).
Qed.

(** ** Incremental Signed Key Table Deltas *)

Record KeyTableDelta := {
  kd_base_epoch : nat;
  kd_new_epoch : nat;
  kd_issued_at : nat;
  kd_expires_at : nat;
  kd_upserts : list PeerRecord;
  kd_removals : list NodeId;
}.

Definition remove_nodes_from_list
    (removals : list NodeId) (entries : list PeerRecord) : list PeerRecord :=
  filter (fun r => negb (existsb (Nat.eqb r.(pr_node)) removals)) entries.

Fixpoint upsert_peer (u : PeerRecord) (entries : list PeerRecord) : list PeerRecord :=
  match entries with
  | nil => [u]
  | r :: rest =>
      if Nat.eqb r.(pr_node) u.(pr_node)
      then u :: rest
      else r :: upsert_peer u rest
  end.

Fixpoint upsert_peers (upserts entries : list PeerRecord) : list PeerRecord :=
  match upserts with
  | nil => entries
  | u :: rest => upsert_peers rest (upsert_peer u entries)
  end.

Definition apply_delta (base : KeyTable) (d : KeyTableDelta) : KeyTable := {|
  kt_epoch := d.(kd_new_epoch);
  kt_issued_at := d.(kd_issued_at);
  kt_expires_at := d.(kd_expires_at);
  kt_entries :=
    upsert_peers d.(kd_upserts)
      (remove_nodes_from_list d.(kd_removals) base.(kt_entries));
|}.

Definition DeltaValidFor
    (commit_fn : MLKEMPubKey -> MLKEMCommit)
    (base next : KeyTable) (d : KeyTableDelta) : Prop :=
  d.(kd_base_epoch) = base.(kt_epoch) /\
  base.(kt_epoch) < d.(kd_new_epoch) /\
  apply_delta base d = next /\
  WF_KeyTable commit_fn next.

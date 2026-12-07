From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * WireGuard-Style Key Table, Canonical Delta Ordering, and Cryptokey Routing *)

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
    [t + LEASE_TTL] (strictly satisfying [kt_issued_at < kt_expires_at]) and
    fails closed once [sys_time > kt_expires_at]. *)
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

(** Lease validity enforces both a strictly positive lease window
    ([kt_issued_at < kt_expires_at], matching [ExpiresAtUnix > IssuedAtUnix]
    in [pkg/keytable/validate.go]) and unexpired wall time
    ([now <= kt_expires_at]). *)
Definition lease_valid (now : nat) (kt : KeyTable) : Prop :=
  kt.(kt_issued_at) < kt.(kt_expires_at) /\
  now <= kt.(kt_expires_at).

Lemma lease_valid_fresh_window :
  forall t, t < t + LEASE_TTL /\ t <= t + LEASE_TTL.
Proof.
  intro t.
  split.
  - apply nat_le_lt_trans with (m := t + 0).
    + rewrite nat_add_0_r. apply nat_le_refl.
    + apply nat_add_lt_mono_l. exact LEASE_TTL_pos.
  - apply nat_le_add_r.
Qed.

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

(** ** Canonical Strictly-Ascending [pr_node] Ordering

    Matches canonical peer sorting in [pkg/keytable/delta.go] so that
    [apply_delta] and server mutations produce identical canonical [kt_entries]
    lists. *)

Inductive SortedByNodeId : list PeerRecord -> Prop :=
| Sorted_nil : SortedByNodeId nil
| Sorted_cons : forall r rest,
    Forall (fun r' => r.(pr_node) < r'.(pr_node)) rest ->
    SortedByNodeId rest ->
    SortedByNodeId (r :: rest).

Lemma SortedByNodeId_NoDup_node :
  forall entries, SortedByNodeId entries -> NoDup (map pr_node entries).
Proof.
  intros entries Hs.
  induction Hs as [| r rest Hlt Hs IH]; simpl.
  - constructor.
  - constructor; [| exact IH].
    intro Hin.
    apply in_map_iff in Hin.
    destruct Hin as [r' [Heq Hr']].
    pose proof (proj1 (Forall_forall _ _) Hlt r' Hr') as Hrl.
    simpl in Hrl.
    rewrite Heq in Hrl.
    exact (nat_lt_irrefl _ Hrl).
Qed.

Lemma SortedByNodeId_filter :
  forall f entries, SortedByNodeId entries -> SortedByNodeId (filter f entries).
Proof.
  intros f entries Hs.
  induction Hs as [| r rest Hlt Hs IH]; simpl.
  - constructor.
  - destruct (f r).
    + constructor; [| exact IH].
      apply Forall_forall. intros r' Hr'.
      apply filter_In in Hr'. destruct Hr' as [Hr' _].
      exact (proj1 (Forall_forall _ _) Hlt r' Hr').
    + exact IH.
Qed.

Lemma SortedByNodeId_map_same_node :
  forall f entries,
    (forall r, (f r).(pr_node) = r.(pr_node)) ->
    SortedByNodeId entries ->
    SortedByNodeId (map f entries).
Proof.
  intros f entries Hsame Hs.
  induction Hs as [| r rest Hlt Hs IH]; simpl.
  - constructor.
  - constructor; [| exact IH].
    apply Forall_forall. intros r' Hr'.
    apply in_map_iff in Hr'. destruct Hr' as [r0 [<- Hr0]].
    rewrite !Hsame.
    exact (proj1 (Forall_forall _ _) Hlt r0 Hr0).
Qed.

Definition WF_KeyTable (commit_fn : MLKEMPubKey -> MLKEMCommit) (kt : KeyTable) : Prop :=
  Forall (WF_PeerRecord commit_fn) kt.(kt_entries) /\
  SortedByNodeId kt.(kt_entries) /\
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
     r1 = r2) /\
  (forall r1 r2 h,
     In r1 kt.(kt_entries) ->
     In r2 kt.(kt_entries) ->
     r1.(pr_mlkem_commit) = Some h ->
     r2.(pr_mlkem_commit) = Some h ->
     r1 = r2) /\
  (0 < kt.(kt_epoch) -> kt.(kt_issued_at) < kt.(kt_expires_at)).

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
  intros commit_fn kt r [_ [_ [Hnd_node _]]] Hin.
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
  intros commit_fn kt r [_ [_ [_ [Hnd_pk _]]]] Hin.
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
  intros commit_fn kt r ip [_ [_ [_ [_ [Hip_uniq _]]]]] Hin Hown.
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
  destruct Hwf as [Hpr [Hsort [Hnd_node [Hnd_pk [Hip_uniq [Hmlkem_uniq [Hcomm_uniq Hlease]]]]]]].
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

(** ** Incremental Signed Key Table Deltas in Canonical Ascending Order *)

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

Lemma remove_nodes_nil :
  forall entries, remove_nodes_from_list nil entries = entries.
Proof.
  unfold remove_nodes_from_list.
  induction entries as [| r rest IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma remove_nodes_preserves_sorted :
  forall removals entries,
    SortedByNodeId entries ->
    SortedByNodeId (remove_nodes_from_list removals entries).
Proof.
  intros removals entries Hs.
  unfold remove_nodes_from_list.
  apply SortedByNodeId_filter. exact Hs.
Qed.

(** Canonical ascending insertion/replacement by [pr_node]. *)
Fixpoint upsert_peer (u : PeerRecord) (entries : list PeerRecord) : list PeerRecord :=
  match entries with
  | nil => [u]
  | r :: rest =>
      match Nat.compare u.(pr_node) r.(pr_node) with
      | Lt => u :: r :: rest
      | Eq => u :: rest
      | Gt => r :: upsert_peer u rest
      end
  end.

Fixpoint upsert_peers (upserts entries : list PeerRecord) : list PeerRecord :=
  match upserts with
  | nil => entries
  | u :: rest => upsert_peers rest (upsert_peer u entries)
  end.

Lemma upsert_peer_in_head :
  forall u entries, In u (upsert_peer u entries).
Proof.
  intros u entries.
  induction entries as [| r rest IH]; simpl.
  - left; reflexivity.
  - destruct (Nat.compare u.(pr_node) r.(pr_node)).
    + left; reflexivity.
    + left; reflexivity.
    + right; exact IH.
Qed.

Lemma upsert_peer_in_other :
  forall u entries x,
    In x entries ->
    x.(pr_node) <> u.(pr_node) ->
    In x (upsert_peer u entries).
Proof.
  intros u entries x Hin Hneq.
  induction entries as [| r rest IH]; simpl in *.
  - contradiction.
  - destruct (Nat.compare u.(pr_node) r.(pr_node)) eqn:Ec.
    + apply nat_compare_eq in Ec.
      destruct Hin as [-> | Hin].
      * exfalso. apply Hneq. symmetry. exact Ec.
      * right; exact Hin.
    + right; exact Hin.
    + destruct Hin as [-> | Hin].
      * left; reflexivity.
      * right. exact (IH Hin).
Qed.

Lemma upsert_peer_in_inv :
  forall u entries x,
    SortedByNodeId entries ->
    In x (upsert_peer u entries) ->
    x = u \/ (In x entries /\ x.(pr_node) <> u.(pr_node)).
Proof.
  intros u entries x Hs.
  induction Hs as [| r rest Hlt Hs IH]; simpl; intro Hin.
  - destruct Hin as [-> | Hfalse]; [left; reflexivity | contradiction].
  - destruct (Nat.compare u.(pr_node) r.(pr_node)) eqn:Ec.
    + apply nat_compare_eq in Ec.
      destruct Hin as [-> | Hin].
      * left; reflexivity.
      * right. split; [right; exact Hin |].
        pose proof (proj1 (Forall_forall _ _) Hlt x Hin) as Hrx.
        rewrite <- Ec in Hrx.
        intro Heq. rewrite Heq in Hrx. exact (nat_lt_irrefl _ Hrx).
    + apply nat_compare_lt_iff in Ec.
      destruct Hin as [-> | [-> | Hin]].
      * left; reflexivity.
      * right. split; [left; reflexivity |].
        intro Heq. rewrite Heq in Ec. exact (nat_lt_irrefl _ Ec).
      * right. split; [right; exact Hin |].
        pose proof (proj1 (Forall_forall _ _) Hlt x Hin) as Hrx.
        pose proof (nat_lt_trans _ _ _ Ec Hrx) as Hux.
        intro Heq. rewrite Heq in Hux. exact (nat_lt_irrefl _ Hux).
    + apply nat_compare_gt_iff in Ec.
      destruct Hin as [-> | Hin].
      * right. split; [left; reflexivity |].
        intro Heq. rewrite Heq in Ec. exact (nat_lt_irrefl _ Ec).
      * destruct (IH Hin) as [-> | [Hx Hneq]].
        -- left; reflexivity.
        -- right. split; [right; exact Hx | exact Hneq].
Qed.

Lemma upsert_peer_preserves_sorted :
  forall u entries,
    SortedByNodeId entries ->
    SortedByNodeId (upsert_peer u entries).
Proof.
  intros u entries Hs.
  induction Hs as [| r rest Hlt Hs IH]; simpl.
  - constructor; [constructor | constructor].
  - destruct (Nat.compare u.(pr_node) r.(pr_node)) eqn:Ec.
    + apply nat_compare_eq in Ec.
      constructor; [| exact Hs].
      apply Forall_forall. intros x Hx.
      rewrite Ec. exact (proj1 (Forall_forall _ _) Hlt x Hx).
    + apply nat_compare_lt_iff in Ec.
      constructor; [| constructor; assumption].
      constructor; [exact Ec |].
      apply Forall_forall. intros x Hx.
      exact (nat_lt_trans _ _ _ Ec (proj1 (Forall_forall _ _) Hlt x Hx)).
    + apply nat_compare_gt_iff in Ec.
      constructor; [| exact IH].
      apply Forall_forall. intros x Hx.
      destruct (upsert_peer_in_inv u rest x Hs Hx) as [-> | [Hx_in _]].
      * exact Ec.
      * exact (proj1 (Forall_forall _ _) Hlt x Hx_in).
Qed.

Lemma upsert_peers_preserves_sorted :
  forall upserts entries,
    SortedByNodeId entries ->
    SortedByNodeId (upsert_peers upserts entries).
Proof.
  induction upserts as [| u rest IH]; intros entries Hs; simpl.
  - exact Hs.
  - apply IH. apply upsert_peer_preserves_sorted. exact Hs.
Qed.

Definition apply_delta (base : KeyTable) (d : KeyTableDelta) : KeyTable := {|
  kt_epoch := d.(kd_new_epoch);
  kt_issued_at := d.(kd_issued_at);
  kt_expires_at := d.(kd_expires_at);
  kt_entries :=
    upsert_peers d.(kd_upserts)
      (remove_nodes_from_list d.(kd_removals) base.(kt_entries));
|}.

Lemma apply_delta_preserves_sorted :
  forall base d,
    SortedByNodeId base.(kt_entries) ->
    SortedByNodeId (apply_delta base d).(kt_entries).
Proof.
  intros base d Hs.
  unfold apply_delta; simpl.
  apply upsert_peers_preserves_sorted.
  apply remove_nodes_preserves_sorted.
  exact Hs.
Qed.

Definition DeltaValidFor
    (commit_fn : MLKEMPubKey -> MLKEMCommit)
    (base next : KeyTable) (d : KeyTableDelta) : Prop :=
  d.(kd_base_epoch) = base.(kt_epoch) /\
  base.(kt_epoch) < d.(kd_new_epoch) /\
  d.(kd_issued_at) < d.(kd_expires_at) /\
  apply_delta base d = next /\
  WF_KeyTable commit_fn next.

(** Helper: inserting/replacing a well-formed record [u] in canonical order
    preserves [NoDup (map pr_pubkey _)] when [u.(pr_pubkey)] does not collide
    with any retained record whose [pr_node <> u.(pr_node)]. *)
Lemma upsert_peer_NoDup_pubkey :
  forall u entries,
    SortedByNodeId entries ->
    NoDup (map pr_pubkey entries) ->
    (forall r, In r entries -> r.(pr_node) <> u.(pr_node) -> r.(pr_pubkey) <> u.(pr_pubkey)) ->
    NoDup (map pr_pubkey (upsert_peer u entries)).
Proof.
  intros u entries Hs.
  induction Hs as [| r rest Hlt Hs IH]; intros Hnd Hno_pk; simpl in *.
  - constructor; [intro H; contradiction | constructor].
  - inversion Hnd as [| ? ? Hnin_k Hnd']; subst.
    destruct (Nat.compare u.(pr_node) r.(pr_node)) eqn:Ec; simpl.
    + apply nat_compare_eq in Ec.
      constructor; [| exact Hnd'].
      intro Hin. apply in_map_iff in Hin.
      destruct Hin as [r' [Hpk Hr']].
      pose proof (proj1 (Forall_forall _ _) Hlt r' Hr') as Hrx.
      rewrite <- Ec in Hrx.
      apply (Hno_pk r' (or_intror Hr')).
      * intro Heq. rewrite Heq in Hrx. exact (nat_lt_irrefl _ Hrx).
      * exact Hpk.
    + apply nat_compare_lt_iff in Ec.
      constructor; [| constructor; [exact Hnin_k | exact Hnd']].
      intro Hin. destruct Hin as [Hpk | Hin].
      * apply (Hno_pk r (or_introl eq_refl)).
        -- intro Heq. rewrite Heq in Ec. exact (nat_lt_irrefl _ Ec).
        -- exact Hpk.
      * apply in_map_iff in Hin.
        destruct Hin as [r' [Hpk Hr']].
        pose proof (nat_lt_trans _ _ _ Ec (proj1 (Forall_forall _ _) Hlt r' Hr')) as Hux.
        apply (Hno_pk r' (or_intror Hr')).
        -- intro Heq. rewrite Heq in Hux. exact (nat_lt_irrefl _ Hux).
        -- exact Hpk.
    + apply nat_compare_gt_iff in Ec.
      constructor.
      * intro Hin. apply in_map_iff in Hin.
        destruct Hin as [r' [Hpk Hr']].
        destruct (upsert_peer_in_inv u rest r' Hs Hr') as [-> | [Hr'_in _]].
        -- apply (Hno_pk r (or_introl eq_refl)).
           ++ intro Heq. rewrite Heq in Ec. exact (nat_lt_irrefl _ Ec).
           ++ symmetry; exact Hpk.
        -- apply Hnin_k. rewrite <- Hpk. apply in_map. exact Hr'_in.
      * apply IH; [exact Hnd' |].
        intros r' Hr' Hneq. apply Hno_pk; [right; exact Hr' | exact Hneq].
Qed.

(** Single-record canonical upsert preserves [WF_KeyTable] whenever [u] is
    well-formed and does not collide on pubkey, overlay IP, ML-KEM key, or
    ML-KEM commitment with any retained peer ([r.(pr_node) <> u.(pr_node)]). *)
Lemma upsert_peer_preserves_wf :
  forall commit_fn entries u new_epoch issued_at expires_at,
    Forall (WF_PeerRecord commit_fn) entries ->
    SortedByNodeId entries ->
    NoDup (map pr_pubkey entries) ->
    (forall r1 r2 ip, In r1 entries -> In r2 entries -> peer_owns_ip r1 ip -> peer_owns_ip r2 ip -> r1 = r2) ->
    (forall r1 r2 mk, In r1 entries -> In r2 entries -> r1.(pr_mlkem_key) = Some mk -> r2.(pr_mlkem_key) = Some mk -> r1 = r2) ->
    (forall r1 r2 h, In r1 entries -> In r2 entries -> r1.(pr_mlkem_commit) = Some h -> r2.(pr_mlkem_commit) = Some h -> r1 = r2) ->
    WF_PeerRecord commit_fn u ->
    (forall r, In r entries -> r.(pr_node) <> u.(pr_node) -> r.(pr_pubkey) <> u.(pr_pubkey)) ->
    (forall r ip, In r entries -> r.(pr_node) <> u.(pr_node) -> peer_owns_ip u ip -> ~ peer_owns_ip r ip) ->
    (forall r mk, In r entries -> r.(pr_node) <> u.(pr_node) -> u.(pr_mlkem_key) = Some mk -> r.(pr_mlkem_key) <> Some mk) ->
    (forall r h, In r entries -> r.(pr_node) <> u.(pr_node) -> u.(pr_mlkem_commit) = Some h -> r.(pr_mlkem_commit) <> Some h) ->
    (0 < new_epoch -> issued_at < expires_at) ->
    WF_KeyTable commit_fn {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := upsert_peer u entries;
    |}.
Proof.
  intros commit_fn entries u new_epoch issued_at expires_at
    Hpr Hs Hnd_k Hip_u Hmk_u Hcm_u Hu_wf Hno_pk Hno_ip Hno_mk Hno_cm Hlease.
  assert (Hs' : SortedByNodeId (upsert_peer u entries))
    by exact (upsert_peer_preserves_sorted u entries Hs).
  unfold WF_KeyTable; simpl.
  repeat split.
  - apply Forall_forall. intros x Hx.
    destruct (upsert_peer_in_inv u entries x Hs Hx) as [-> | [Hx_in _]].
    + exact Hu_wf.
    + exact (proj1 (Forall_forall _ _) Hpr x Hx_in).
  - exact Hs'.
  - exact (SortedByNodeId_NoDup_node _ Hs').
  - exact (upsert_peer_NoDup_pubkey u entries Hs Hnd_k Hno_pk).
  - intros r1 r2 ip H1 H2 Hown1 Hown2.
    destruct (upsert_peer_in_inv u entries r1 Hs H1) as [-> | [Hr1 Hn1]];
    destruct (upsert_peer_in_inv u entries r2 Hs H2) as [-> | [Hr2 Hn2]].
    + reflexivity.
    + exfalso. exact (Hno_ip r2 ip Hr2 Hn2 Hown1 Hown2).
    + exfalso. exact (Hno_ip r1 ip Hr1 Hn1 Hown2 Hown1).
    + exact (Hip_u r1 r2 ip Hr1 Hr2 Hown1 Hown2).
  - intros r1 r2 mk H1 H2 Hmk1 Hmk2.
    destruct (upsert_peer_in_inv u entries r1 Hs H1) as [-> | [Hr1 Hn1]];
    destruct (upsert_peer_in_inv u entries r2 Hs H2) as [-> | [Hr2 Hn2]].
    + reflexivity.
    + exfalso. exact (Hno_mk r2 mk Hr2 Hn2 Hmk1 Hmk2).
    + exfalso. exact (Hno_mk r1 mk Hr1 Hn1 Hmk2 Hmk1).
    + exact (Hmk_u r1 r2 mk Hr1 Hr2 Hmk1 Hmk2).
  - intros r1 r2 h H1 H2 Hcm1 Hcm2.
    destruct (upsert_peer_in_inv u entries r1 Hs H1) as [-> | [Hr1 Hn1]];
    destruct (upsert_peer_in_inv u entries r2 Hs H2) as [-> | [Hr2 Hn2]].
    + reflexivity.
    + exfalso. exact (Hno_cm r2 h Hr2 Hn2 Hcm1 Hcm2).
    + exfalso. exact (Hno_cm r1 h Hr1 Hn1 Hcm2 Hcm1).
    + exact (Hcm_u r1 r2 h Hr1 Hr2 Hcm1 Hcm2).
  - exact Hlease.
Qed.

(** Helper: [upsert_peers] preserves [WF_KeyTable] over any list of well-formed,
    pairwise-disjoint upserts that do not collide with the base entries. *)
Lemma upsert_peers_in_inv :
  forall upserts entries x,
    SortedByNodeId entries ->
    In x (upsert_peers upserts entries) ->
    In x upserts \/
    (In x entries /\ forall u, In u upserts -> x.(pr_node) <> u.(pr_node)).
Proof.
  induction upserts as [| u rest IH]; intros entries x Hs Hx; simpl in *.
  - right. split; [exact Hx | intros u Hu; contradiction].
  - assert (Hs1 : SortedByNodeId (upsert_peer u entries))
      by exact (upsert_peer_preserves_sorted u entries Hs).
    destruct (IH (upsert_peer u entries) x Hs1 Hx) as [Hrest | [Hin1 Hne_rest]].
    + left; right; exact Hrest.
    + destruct (upsert_peer_in_inv u entries x Hs Hin1) as [-> | [Hx_in Hne_u]].
      * left; left; reflexivity.
      * right. split; [exact Hx_in |].
        intros u' [<- | Hu']; [exact Hne_u | exact (Hne_rest u' Hu')].
Qed.

Lemma NoDup_map_filter_kt :
  forall {A B : Type} (g : A -> B) (p : A -> bool) (l : list A),
    NoDup (map g l) -> NoDup (map g (filter p l)).
Proof.
  intros A B g p l. induction l as [| a l IH]; simpl; intro Hnd.
  - constructor.
  - inversion Hnd; subst.
    destruct (p a); simpl.
    + constructor; [| exact (IH H2)].
      intro Hin.
      apply in_map_iff in Hin.
      destruct Hin as [x [Hgx Hinx]].
      apply filter_In in Hinx. destruct Hinx as [Hinx _].
      apply H1. rewrite <- Hgx. apply in_map. exact Hinx.
    + exact (IH H2).
Qed.

(** Real [apply_delta] preservation of [WF_KeyTable] and [SortedByNodeId]:
    unfolds [apply_delta] (filter removals + fold canonical [upsert_peer])
    and proves that if [base] is well-formed and the delta's upserts are
    well-formed and non-colliding with each other and with retained base
    entries, then [apply_delta base d] is canonically sorted and satisfies
    [WF_KeyTable commit_fn]. *)
Theorem apply_delta_preserves_wf :
  forall commit_fn base d,
    WF_KeyTable commit_fn base ->
    d.(kd_issued_at) < d.(kd_expires_at) ->
    let retained := remove_nodes_from_list d.(kd_removals) base.(kt_entries) in
    Forall (WF_PeerRecord commit_fn) d.(kd_upserts) ->
    NoDup (map pr_node d.(kd_upserts)) ->
    NoDup (map pr_pubkey d.(kd_upserts)) ->
    (forall u1 u2 ip, In u1 d.(kd_upserts) -> In u2 d.(kd_upserts) ->
       peer_owns_ip u1 ip -> peer_owns_ip u2 ip -> u1 = u2) ->
    (forall u1 u2 mk, In u1 d.(kd_upserts) -> In u2 d.(kd_upserts) ->
       u1.(pr_mlkem_key) = Some mk -> u2.(pr_mlkem_key) = Some mk -> u1 = u2) ->
    (forall u1 u2 h, In u1 d.(kd_upserts) -> In u2 d.(kd_upserts) ->
       u1.(pr_mlkem_commit) = Some h -> u2.(pr_mlkem_commit) = Some h -> u1 = u2) ->
    (forall u r, In u d.(kd_upserts) -> In r retained ->
       r.(pr_node) <> u.(pr_node) -> r.(pr_pubkey) <> u.(pr_pubkey)) ->
    (forall u r ip, In u d.(kd_upserts) -> In r retained ->
       r.(pr_node) <> u.(pr_node) -> peer_owns_ip u ip -> ~ peer_owns_ip r ip) ->
    (forall u r mk, In u d.(kd_upserts) -> In r retained ->
       r.(pr_node) <> u.(pr_node) -> u.(pr_mlkem_key) = Some mk -> r.(pr_mlkem_key) <> Some mk) ->
    (forall u r h, In u d.(kd_upserts) -> In r retained ->
       r.(pr_node) <> u.(pr_node) -> u.(pr_mlkem_commit) = Some h -> r.(pr_mlkem_commit) <> Some h) ->
    SortedByNodeId (apply_delta base d).(kt_entries) /\
    WF_KeyTable commit_fn (apply_delta base d).
Proof.
  intros commit_fn base d
    [Hpr [Hs [Hnd_n [Hnd_k [Hip_u [Hmk_u [Hcm_u _]]]]]]]
    Hlease retained Hup_wf Hup_nd_n Hup_nd_k Hup_ip Hup_mk Hup_cm
    Hcross_pk Hcross_ip Hcross_mk Hcross_cm.
  assert (Hret_wf : Forall (WF_PeerRecord commit_fn) retained).
  {
    apply Forall_forall. intros r Hr.
    unfold retained, remove_nodes_from_list in Hr.
    apply filter_In in Hr. destruct Hr as [Hr _].
    exact (proj1 (Forall_forall _ _) Hpr r Hr).
  }
  assert (Hret_s : SortedByNodeId retained)
    by exact (remove_nodes_preserves_sorted d.(kd_removals) base.(kt_entries) Hs).
  assert (Hret_k : NoDup (map pr_pubkey retained))
    by exact (NoDup_map_filter_kt pr_pubkey _ _ Hnd_k).
  assert (Hret_ip : forall r1 r2 ip, In r1 retained -> In r2 retained ->
            peer_owns_ip r1 ip -> peer_owns_ip r2 ip -> r1 = r2).
  {
    intros r1 r2 ip H1 H2.
    unfold retained, remove_nodes_from_list in H1, H2.
    apply filter_In in H1; apply filter_In in H2.
    exact (Hip_u r1 r2 ip (proj1 H1) (proj1 H2)).
  }
  assert (Hret_mk : forall r1 r2 mk, In r1 retained -> In r2 retained ->
            r1.(pr_mlkem_key) = Some mk -> r2.(pr_mlkem_key) = Some mk -> r1 = r2).
  {
    intros r1 r2 mk H1 H2.
    unfold retained, remove_nodes_from_list in H1, H2.
    apply filter_In in H1; apply filter_In in H2.
    exact (Hmk_u r1 r2 mk (proj1 H1) (proj1 H2)).
  }
  assert (Hret_cm : forall r1 r2 h, In r1 retained -> In r2 retained ->
            r1.(pr_mlkem_commit) = Some h -> r2.(pr_mlkem_commit) = Some h -> r1 = r2).
  {
    intros r1 r2 h H1 H2.
    unfold retained, remove_nodes_from_list in H1, H2.
    apply filter_In in H1; apply filter_In in H2.
    exact (Hcm_u r1 r2 h (proj1 H1) (proj1 H2)).
  }
  assert (Hgen :
    forall ups acc,
      Forall (WF_PeerRecord commit_fn) acc ->
      SortedByNodeId acc ->
      NoDup (map pr_pubkey acc) ->
      (forall r1 r2 ip, In r1 acc -> In r2 acc -> peer_owns_ip r1 ip -> peer_owns_ip r2 ip -> r1 = r2) ->
      (forall r1 r2 mk, In r1 acc -> In r2 acc -> r1.(pr_mlkem_key) = Some mk -> r2.(pr_mlkem_key) = Some mk -> r1 = r2) ->
      (forall r1 r2 h, In r1 acc -> In r2 acc -> r1.(pr_mlkem_commit) = Some h -> r2.(pr_mlkem_commit) = Some h -> r1 = r2) ->
      Forall (WF_PeerRecord commit_fn) ups ->
      NoDup (map pr_node ups) ->
      NoDup (map pr_pubkey ups) ->
      (forall u1 u2 ip, In u1 ups -> In u2 ups -> peer_owns_ip u1 ip -> peer_owns_ip u2 ip -> u1 = u2) ->
      (forall u1 u2 mk, In u1 ups -> In u2 ups -> u1.(pr_mlkem_key) = Some mk -> u2.(pr_mlkem_key) = Some mk -> u1 = u2) ->
      (forall u1 u2 h, In u1 ups -> In u2 ups -> u1.(pr_mlkem_commit) = Some h -> u2.(pr_mlkem_commit) = Some h -> u1 = u2) ->
      (forall u r, In u ups -> In r acc -> r.(pr_node) <> u.(pr_node) -> r.(pr_pubkey) <> u.(pr_pubkey)) ->
      (forall u r ip, In u ups -> In r acc -> r.(pr_node) <> u.(pr_node) -> peer_owns_ip u ip -> ~ peer_owns_ip r ip) ->
      (forall u r mk, In u ups -> In r acc -> r.(pr_node) <> u.(pr_node) -> u.(pr_mlkem_key) = Some mk -> r.(pr_mlkem_key) <> Some mk) ->
      (forall u r h, In u ups -> In r acc -> r.(pr_node) <> u.(pr_node) -> u.(pr_mlkem_commit) = Some h -> r.(pr_mlkem_commit) <> Some h) ->
      WF_KeyTable commit_fn {|
        kt_epoch := d.(kd_new_epoch);
        kt_issued_at := d.(kd_issued_at);
        kt_expires_at := d.(kd_expires_at);
        kt_entries := upsert_peers ups acc;
      |}).
  {
    induction ups as [| u rest IH]; intros acc
      Ha_wf Ha_s Ha_k Ha_ip Ha_mk Ha_cm
      Hu_wf Hu_nd_n Hu_nd_k Hu_ip Hu_mk Hu_cm
      Hc_pk Hc_ip Hc_mk Hc_cm; simpl.
    - unfold WF_KeyTable; simpl.
      repeat split; try assumption.
      + exact (SortedByNodeId_NoDup_node _ Ha_s).
      + intros _. exact Hlease.
    - inversion Hu_wf as [| ? ? Hu0 Hrest_wf]; subst.
      inversion Hu_nd_n as [| ? ? Hu_nin_n Hrest_nd_n]; subst.
      inversion Hu_nd_k as [| ? ? Hu_nin_k Hrest_nd_k]; subst.
      assert (Hstep_wf :
        WF_KeyTable commit_fn {|
          kt_epoch := d.(kd_new_epoch);
          kt_issued_at := d.(kd_issued_at);
          kt_expires_at := d.(kd_expires_at);
          kt_entries := upsert_peer u acc;
        |}).
      {
        eapply upsert_peer_preserves_wf; try assumption.
        - intros r Hr Hne. exact (Hc_pk u r (or_introl eq_refl) Hr Hne).
        - intros r ip Hr Hne. exact (Hc_ip u r ip (or_introl eq_refl) Hr Hne).
        - intros r mk Hr Hne. exact (Hc_mk u r mk (or_introl eq_refl) Hr Hne).
        - intros r h Hr Hne. exact (Hc_cm u r h (or_introl eq_refl) Hr Hne).
        - intros _. exact Hlease.
      }
      destruct Hstep_wf as [H1_wf [H1_s [_ [H1_k [H1_ip [H1_mk [H1_cm _]]]]]]].
      simpl in H1_wf, H1_s, H1_k, H1_ip, H1_mk, H1_cm.
      apply (IH (upsert_peer u acc)); try assumption.
      + intros u1 u2 ip H1 H2. apply Hu_ip; right; assumption.
      + intros u1 u2 mk H1 H2. apply Hu_mk; right; assumption.
      + intros u1 u2 h H1 H2. apply Hu_cm; right; assumption.
      + intros u' r Hu' Hr Hne.
        destruct (upsert_peer_in_inv u acc r Ha_s Hr) as [-> | [Hr_in _]].
        * intro Heq. apply Hu_nin_k. rewrite Heq. apply in_map. exact Hu'.
        * exact (Hc_pk u' r (or_intror Hu') Hr_in Hne).
      + intros u' r ip Hu' Hr Hne Hown_u' Hown_r.
        destruct (upsert_peer_in_inv u acc r Ha_s Hr) as [-> | [Hr_in _]].
        * pose proof (Hu_ip u' u ip (or_intror Hu') (or_introl eq_refl) Hown_u' Hown_r) as Heq.
          subst u'. apply Hne. reflexivity.
        * exact (Hc_ip u' r ip (or_intror Hu') Hr_in Hne Hown_u' Hown_r).
      + intros u' r mk Hu' Hr Hne Hmk_u' Hmk_r.
        destruct (upsert_peer_in_inv u acc r Ha_s Hr) as [-> | [Hr_in _]].
        * pose proof (Hu_mk u' u mk (or_intror Hu') (or_introl eq_refl) Hmk_u' Hmk_r) as Heq.
          subst u'. apply Hne. reflexivity.
        * exact (Hc_mk u' r mk (or_intror Hu') Hr_in Hne Hmk_u' Hmk_r).
      + intros u' r h Hu' Hr Hne Hcm_u' Hcm_r.
        destruct (upsert_peer_in_inv u acc r Ha_s Hr) as [-> | [Hr_in _]].
        * pose proof (Hu_cm u' u h (or_intror Hu') (or_introl eq_refl) Hcm_u' Hcm_r) as Heq.
          subst u'. apply Hne. reflexivity.
        * exact (Hc_cm u' r h (or_intror Hu') Hr_in Hne Hcm_u' Hcm_r).
  }
  pose proof (Hgen d.(kd_upserts) retained
                Hret_wf Hret_s Hret_k Hret_ip Hret_mk Hret_cm
                Hup_wf Hup_nd_n Hup_nd_k Hup_ip Hup_mk Hup_cm
                Hcross_pk Hcross_ip Hcross_mk Hcross_cm) as Hwf_res.
  split.
  - exact (apply_delta_preserves_sorted base d Hs).
  - exact Hwf_res.
Qed.

(** Single-enrollment delta soundness: on ANY well-formed (including non-empty)
    base table [base], the single-enroll delta [{| kd_upserts := [new_rec];
    kd_removals := [] |}] computes the EXACT same canonical [KeyTable] as
    [Step_EnrollNode] (using [upsert_peer]), preserves [SortedByNodeId] and
    [WF_KeyTable], and satisfies [DeltaValidFor]. *)
Theorem apply_delta_single_enroll_sound :
  forall commit_fn base new_epoch issued_at expires_at nid pk mgmt_ip underlay commit_opt,
    WF_KeyTable commit_fn base ->
    base.(kt_epoch) < new_epoch ->
    issued_at < expires_at ->
    lookup_by_node base nid = None ->
    (forall r, In r base.(kt_entries) -> r.(pr_pubkey) <> pk) ->
    is_mgmt_ip mgmt_ip ->
    (forall r, In r base.(kt_entries) -> ~ peer_owns_ip r mgmt_ip) ->
    (forall h, commit_opt = Some h ->
       forall r, In r base.(kt_entries) -> r.(pr_mlkem_commit) <> Some h) ->
    let new_rec := {|
      pr_node := nid;
      pr_pubkey := pk;
      pr_mgmt_ip := mgmt_ip;
      pr_client_ips := [];
      pr_underlay := underlay;
      pr_mlkem_commit := commit_opt;
      pr_mlkem_key := None;
    |} in
    let expected_next := {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := upsert_peer new_rec base.(kt_entries);
    |} in
    let d := {|
      kd_base_epoch := base.(kt_epoch);
      kd_new_epoch := new_epoch;
      kd_issued_at := issued_at;
      kd_expires_at := expires_at;
      kd_upserts := [new_rec];
      kd_removals := [];
    |} in
    apply_delta base d = expected_next /\
    SortedByNodeId expected_next.(kt_entries) /\
    WF_KeyTable commit_fn expected_next /\
    DeltaValidFor commit_fn base expected_next d.
Proof.
  intros commit_fn base new_epoch issued_at expires_at nid pk mgmt_ip underlay commit_opt
    Hwf Hlt_ep Hlease Hno_node Hno_pk Hmgmt Hno_ip Hno_cm new_rec expected_next d.
  assert (Heq : apply_delta base d = expected_next).
  {
    unfold apply_delta, d, expected_next. simpl.
    rewrite remove_nodes_nil. reflexivity.
  }
  assert (Hres : SortedByNodeId (apply_delta base d).(kt_entries) /\
                 WF_KeyTable commit_fn (apply_delta base d)).
  {
    apply apply_delta_preserves_wf; try assumption; unfold d; simpl.
    - constructor; [| constructor].
      unfold WF_PeerRecord, new_rec; simpl.
      split; [exact Hmgmt | split; [constructor | split; [constructor | exact I]]].
    - constructor; [intro H; contradiction | constructor].
    - constructor; [intro H; contradiction | constructor].
    - intros u1 u2 ip [<- | H1] [<- | H2]; try contradiction; intros _ _; reflexivity.
    - intros u1 u2 mk [<- | H1] [<- | H2]; try contradiction; intros _ _; reflexivity.
    - intros u1 u2 h [<- | H1] [<- | H2]; try contradiction; intros _ _; reflexivity.
    - intros u r [<- | Hu] Hr _; [| contradiction].
      rewrite remove_nodes_nil in Hr.
      exact (Hno_pk r Hr).
    - intros u r ip [<- | Hu] Hr _ Hown_u; [| contradiction].
      rewrite remove_nodes_nil in Hr.
      unfold peer_owns_ip, peer_allowed_ips, new_rec in Hown_u; simpl in Hown_u.
      destruct Hown_u as [<- | Hfalse]; [exact (Hno_ip r Hr) | contradiction].
    - intros u r mk [<- | Hu] _ _ Hmk; [| contradiction].
      simpl in Hmk; discriminate.
    - intros u r h [<- | Hu] Hr _ Hcm; [| contradiction].
      rewrite remove_nodes_nil in Hr.
      exact (Hno_cm h Hcm r Hr).
  }
  rewrite Heq in Hres.
  destruct Hres as [Hs' Hwf'].
  split; [exact Heq |].
  split; [exact Hs' |].
  split; [exact Hwf' |].
  unfold DeltaValidFor.
  split; [reflexivity |].
  split; [exact Hlt_ep |].
  split; [exact Hlease |].
  split; [exact Heq | exact Hwf'].
Qed.

(** ** Signed Revocation Certificates & [RevocationGSet] CRDT Definitions

    Defined here so that both [DistributedNetwork.v] (wiring [nd_rev_set]
    directly into [NodeState] and [Step_ReceiveDirect]) and [CRDT.v] (proving
    join-semilattice algebraic laws) share identical types without circular
    dependencies. *)

Record RevCert := mkRevCert {
  rc_pubkey : PubKey;
  rc_epoch : nat;
  rc_time : nat;
  rc_signed : bool;
}.

Definition RevocationGSet := list RevCert.
Definition GSet := RevocationGSet.

Definition gset_in (c : RevCert) (s : RevocationGSet) : Prop :=
  In c s.

Definition gset_eq (s1 s2 : RevocationGSet) : Prop :=
  forall c, gset_in c s1 <-> gset_in c s2.

Definition gset_merge (s1 s2 : RevocationGSet) : RevocationGSet :=
  s1 ++ s2.

Definition gset_revoked (s : RevocationGSet) (pk : PubKey) : Prop :=
  exists e t, In (mkRevCert pk e t true) s.

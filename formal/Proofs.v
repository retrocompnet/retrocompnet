From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Export Types KeyTable DistributedNetwork.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Safety, Authenticity, Lease-Bounded Revocation, and Connectivity Proofs for RCN *)

(** ** Structural Helpers for Key Table Transformations *)

Lemma Forall_weaken :
  forall {A : Type} (P Q : A -> Prop) l,
    (forall x, P x -> Q x) -> Forall P l -> Forall Q l.
Proof.
  intros A P Q l HPQ H.
  induction H; constructor; [apply HPQ; assumption | exact IHForall].
Qed.

Lemma NoDup_map_filter :
  forall {A B : Type} (g : A -> B) (p : A -> bool) (l : list A),
    NoDup (map g l) -> NoDup (map g (filter p l)).
Proof.
  intros A B g p l. exact (NoDup_map_filter_kt g p l).
Qed.

Lemma update_peer_in_list_In :
  forall nid f entries r',
    In r' (update_peer_in_list nid f entries) ->
    exists r,
      In r entries /\
      r' = (if Nat.eqb r.(pr_node) nid then f r else r).
Proof.
  intros nid f entries r' Hin.
  unfold update_peer_in_list in Hin.
  apply in_map_iff in Hin.
  destruct Hin as [r [Heq Hr]].
  exists r. split; [exact Hr | symmetry; exact Heq].
Qed.

Lemma update_peer_map_preserves :
  forall {B : Type} (g : PeerRecord -> B) nid f entries,
    (forall r, g (f r) = g r) ->
    map g (update_peer_in_list nid f entries) = map g entries.
Proof.
  intros B g nid f entries Hfg.
  unfold update_peer_in_list.
  rewrite map_map.
  apply map_ext_in.
  intros r _.
  destruct (Nat.eqb r.(pr_node) nid); [apply Hfg | reflexivity].
Qed.

Lemma update_peer_preserves_sorted :
  forall nid f entries,
    (forall r, (f r).(pr_node) = r.(pr_node)) ->
    SortedByNodeId entries ->
    SortedByNodeId (update_peer_in_list nid f entries).
Proof.
  intros nid f entries Hsame Hs.
  unfold update_peer_in_list.
  apply SortedByNodeId_map_same_node; [| exact Hs].
  intro r. destruct (Nat.eqb r.(pr_node) nid); [apply Hsame | reflexivity].
Qed.

Lemma update_peer_in_list_noop :
  forall nid f entries,
    (forall r, In r entries -> r.(pr_node) <> nid) ->
    update_peer_in_list nid f entries = entries.
Proof.
  intros nid f entries. induction entries as [| a l IH]; simpl; intro H.
  - reflexivity.
  - assert (Hneq : a.(pr_node) <> nid) by (apply H; left; reflexivity).
    rewrite (proj2 (nat_eqb_neq _ _) Hneq).
    f_equal. apply IH. intros r Hr. apply H. right; exact Hr.
Qed.

Lemma update_peer_rotate_NoDup_pubkey :
  forall nid new_pk entries,
    NoDup (map pr_node entries) ->
    NoDup (map pr_pubkey entries) ->
    ~ In new_pk (map pr_pubkey entries) ->
    NoDup (map pr_pubkey (update_peer_in_list nid (rotate_key_rec new_pk) entries)).
Proof.
  intros nid new_pk entries. induction entries as [| a l IH]; simpl; intros Hnd_n Hnd_k Hfresh.
  - constructor.
  - inversion Hnd_n as [| ? ? Hnin_n Hnd_n']; subst.
    inversion Hnd_k as [| ? ? Hnin_k Hnd_k']; subst.
    destruct (Nat.eqb a.(pr_node) nid) eqn:En.
    + apply nat_eqb_eq in En.
      simpl.
      assert (Hnoop : update_peer_in_list nid (rotate_key_rec new_pk) l = l).
      {
        apply update_peer_in_list_noop.
        intros r Hr Heq.
        apply Hnin_n. rewrite En, <- Heq. apply in_map. exact Hr.
      }
      rewrite Hnoop.
      constructor; [| exact Hnd_k'].
      intro Hin. apply Hfresh. right; exact Hin.
    + simpl.
      constructor.
      * intro Hin.
        apply in_map_iff in Hin.
        destruct Hin as [r' [Hpk Hin']].
        apply update_peer_in_list_In in Hin'.
        destruct Hin' as [r [Hr ->]].
        destruct (Nat.eqb r.(pr_node) nid).
        -- simpl in Hpk. apply Hfresh. left; symmetry; exact Hpk.
        -- apply Hnin_k. rewrite <- Hpk. apply in_map. exact Hr.
      * apply IH; [exact Hnd_n' | exact Hnd_k' |].
        intro Hin. apply Hfresh. right; exact Hin.
Qed.

(** ** Well-Formedness Preservation for Every Server Table Mutation *)

Lemma WF_KeyTable_empty :
  forall commit_fn, WF_KeyTable commit_fn empty_key_table.
Proof.
  intro commit_fn.
  unfold WF_KeyTable, empty_key_table. simpl.
  repeat split; try constructor.
  - intros r1 r2 ip H1. contradiction.
  - intros r1 r2 mk H1. contradiction.
  - intros r1 r2 h H1. contradiction.
  - intro H0. inversion H0.
Qed.

Lemma WF_KeyTable_enroll :
  forall commit_fn kt new_epoch issued_at expires_at nid pk mgmt_ip underlay commit_opt,
    WF_KeyTable commit_fn kt ->
    issued_at < expires_at ->
    lookup_by_node kt nid = None ->
    (forall r, In r kt.(kt_entries) -> r.(pr_pubkey) <> pk) ->
    is_mgmt_ip mgmt_ip ->
    ip_unused kt mgmt_ip ->
    (forall h, commit_opt = Some h ->
       forall r, In r kt.(kt_entries) -> r.(pr_mlkem_commit) <> Some h) ->
    let new_rec := {|
      pr_node := nid;
      pr_pubkey := pk;
      pr_mgmt_ip := mgmt_ip;
      pr_client_ips := [];
      pr_underlay := underlay;
      pr_mlkem_commit := commit_opt;
      pr_mlkem_key := None;
    |} in
    WF_KeyTable commit_fn {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := upsert_peer new_rec kt.(kt_entries);
    |}.
Proof.
  intros commit_fn kt new_epoch issued_at expires_at nid pk mgmt_ip underlay commit_opt
    [Hpr [Hs [Hnd_n [Hnd_k [Hip_u [Hmk_u [Hcm_u _]]]]]]]
    Hlease Hno_node Hno_pk Hmgmt Hunused Hno_cm new_rec.
  eapply upsert_peer_preserves_wf; try assumption.
  - unfold WF_PeerRecord, new_rec; simpl.
    split; [exact Hmgmt | split; [constructor | split; [constructor | exact I]]].
  - intros r Hr _. exact (Hno_pk r Hr).
  - intros r ip Hr _ Hown.
    unfold peer_owns_ip, peer_allowed_ips, new_rec in Hown; simpl in Hown.
    destruct Hown as [<- | Hfalse]; [exact (Hunused r Hr) | contradiction].
  - intros r mk _ _ Hmk. simpl in Hmk; discriminate.
  - intros r h Hr _ Hcm. exact (Hno_cm h Hcm r Hr).
  - intros _. exact Hlease.
Qed.

Lemma WF_KeyTable_allocate :
  forall commit_fn kt new_epoch issued_at expires_at nid client_ip,
    WF_KeyTable commit_fn kt ->
    issued_at < expires_at ->
    is_client_ip client_ip ->
    ip_unused kt client_ip ->
    WF_KeyTable commit_fn {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := update_peer_in_list nid (add_client_ip_rec client_ip) kt.(kt_entries);
    |}.
Proof.
  intros commit_fn kt new_epoch issued_at expires_at nid client_ip
    [Hpr [Hs [Hnd_n [Hnd_k [Hip_u [Hmlkem_u [Hcomm_u _]]]]]]] Hlease Hcli Hunused.
  unfold WF_KeyTable. simpl.
  repeat split.
  - apply Forall_forall. intros r' Hin'.
    apply update_peer_in_list_In in Hin'.
    destruct Hin' as [r [Hr ->]].
    pose proof (proj1 (Forall_forall _ _) Hpr r Hr) as Hr_wf.
    destruct (Nat.eqb r.(pr_node) nid); [| exact Hr_wf].
    destruct Hr_wf as [Hrm [Hrc [Hndc Hmlkem]]].
    unfold WF_PeerRecord, add_client_ip_rec. simpl.
    split; [exact Hrm | split; [constructor; assumption | split; [| exact Hmlkem]]].
    constructor; [| exact Hndc].
    intro Hin_c.
    apply (Hunused r Hr).
    unfold peer_owns_ip, peer_allowed_ips. right; exact Hin_c.
  - apply update_peer_preserves_sorted; [intro r; reflexivity | exact Hs].
  - rewrite update_peer_map_preserves; [exact Hnd_n | intro r; reflexivity].
  - rewrite update_peer_map_preserves; [exact Hnd_k | intro r; reflexivity].
  - intros r1' r2' ip H1' H2' Hown1' Hown2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    destruct (nat_eq_dec ip client_ip) as [-> | Hneq_ip].
    + destruct (Nat.eqb r1.(pr_node) nid) eqn:E1.
      * destruct (Nat.eqb r2.(pr_node) nid) eqn:E2.
        -- apply nat_eqb_eq in E1. apply nat_eqb_eq in E2.
           assert (Heq : r1 = r2).
           { eapply NoDup_map_unique; [exact Hnd_n | exact Hr1 | exact Hr2 | congruence]. }
           subst. reflexivity.
        -- exfalso. exact (Hunused r2 Hr2 Hown2').
      * exfalso. exact (Hunused r1 Hr1 Hown1').
    + assert (Hown1 : peer_owns_ip r1 ip).
      {
        destruct (Nat.eqb r1.(pr_node) nid); [| exact Hown1'].
        unfold peer_owns_ip, peer_allowed_ips, add_client_ip_rec in Hown1'. simpl in Hown1'.
        destruct Hown1' as [Hm | [Hc | Ht]].
        - left; exact Hm.
        - exfalso; apply Hneq_ip; symmetry; exact Hc.
        - right; exact Ht.
      }
      assert (Hown2 : peer_owns_ip r2 ip).
      {
        destruct (Nat.eqb r2.(pr_node) nid); [| exact Hown2'].
        unfold peer_owns_ip, peer_allowed_ips, add_client_ip_rec in Hown2'. simpl in Hown2'.
        destruct Hown2' as [Hm | [Hc | Ht]].
        - left; exact Hm.
        - exfalso; apply Hneq_ip; symmetry; exact Hc.
        - right; exact Ht.
      }
      pose proof (Hip_u r1 r2 ip Hr1 Hr2 Hown1 Hown2) as ->.
      reflexivity.
  - intros r1' r2' mk H1' H2' Hmk1' Hmk2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hmk1 : r1.(pr_mlkem_key) = Some mk)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hmk1').
    assert (Hmk2 : r2.(pr_mlkem_key) = Some mk)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hmk2').
    pose proof (Hmlkem_u r1 r2 mk Hr1 Hr2 Hmk1 Hmk2) as ->.
    reflexivity.
  - intros r1' r2' h H1' H2' Hcm1' Hcm2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hcm1 : r1.(pr_mlkem_commit) = Some h)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hcm1').
    assert (Hcm2 : r2.(pr_mlkem_commit) = Some h)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hcm2').
    pose proof (Hcomm_u r1 r2 h Hr1 Hr2 Hcm1 Hcm2) as ->.
    reflexivity.
  - intros _. exact Hlease.
Qed.

Lemma WF_KeyTable_release :
  forall commit_fn kt new_epoch issued_at expires_at nid client_ip,
    WF_KeyTable commit_fn kt ->
    issued_at < expires_at ->
    WF_KeyTable commit_fn {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := update_peer_in_list nid (remove_client_ip_rec client_ip) kt.(kt_entries);
    |}.
Proof.
  intros commit_fn kt new_epoch issued_at expires_at nid client_ip
    [Hpr [Hs [Hnd_n [Hnd_k [Hip_u [Hmlkem_u [Hcomm_u _]]]]]]] Hlease.
  unfold WF_KeyTable. simpl.
  repeat split.
  - apply Forall_forall. intros r' Hin'.
    apply update_peer_in_list_In in Hin'.
    destruct Hin' as [r [Hr ->]].
    pose proof (proj1 (Forall_forall _ _) Hpr r Hr) as Hr_wf.
    destruct (Nat.eqb r.(pr_node) nid); [| exact Hr_wf].
    destruct Hr_wf as [Hrm [Hrc [Hndc Hmlkem]]].
    unfold WF_PeerRecord, remove_client_ip_rec, remove_ip_from_list. simpl.
    split; [exact Hrm | split; [| split; [apply NoDup_filter; exact Hndc | exact Hmlkem]]].
    apply Forall_forall. intros ip Hip.
    apply filter_In in Hip. destruct Hip as [Hip _].
    exact (proj1 (Forall_forall _ _) Hrc ip Hip).
  - apply update_peer_preserves_sorted; [intro r; reflexivity | exact Hs].
  - rewrite update_peer_map_preserves; [exact Hnd_n | intro r; reflexivity].
  - rewrite update_peer_map_preserves; [exact Hnd_k | intro r; reflexivity].
  - intros r1' r2' ip H1' H2' Hown1' Hown2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hsub : forall r, peer_owns_ip (remove_client_ip_rec client_ip r) ip -> peer_owns_ip r ip).
    {
      intros r Hown.
      unfold peer_owns_ip, peer_allowed_ips, remove_client_ip_rec, remove_ip_from_list in *.
      simpl in Hown.
      destruct Hown as [Hm | Hc].
      - left; exact Hm.
      - right. apply filter_In in Hc. exact (proj1 Hc).
    }
    assert (Hown1 : peer_owns_ip r1 ip)
      by (destruct (Nat.eqb r1.(pr_node) nid); [apply Hsub; exact Hown1' | exact Hown1']).
    assert (Hown2 : peer_owns_ip r2 ip)
      by (destruct (Nat.eqb r2.(pr_node) nid); [apply Hsub; exact Hown2' | exact Hown2']).
    pose proof (Hip_u r1 r2 ip Hr1 Hr2 Hown1 Hown2) as ->.
    reflexivity.
  - intros r1' r2' mk H1' H2' Hmk1' Hmk2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hmk1 : r1.(pr_mlkem_key) = Some mk)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hmk1').
    assert (Hmk2 : r2.(pr_mlkem_key) = Some mk)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hmk2').
    pose proof (Hmlkem_u r1 r2 mk Hr1 Hr2 Hmk1 Hmk2) as ->.
    reflexivity.
  - intros r1' r2' h H1' H2' Hcm1' Hcm2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hcm1 : r1.(pr_mlkem_commit) = Some h)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hcm1').
    assert (Hcm2 : r2.(pr_mlkem_commit) = Some h)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hcm2').
    pose proof (Hcomm_u r1 r2 h Hr1 Hr2 Hcm1 Hcm2) as ->.
    reflexivity.
  - intros _. exact Hlease.
Qed.

Lemma WF_KeyTable_underlay :
  forall commit_fn kt new_epoch issued_at expires_at nid new_underlay,
    WF_KeyTable commit_fn kt ->
    issued_at < expires_at ->
    WF_KeyTable commit_fn {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := update_peer_in_list nid (set_underlay_rec new_underlay) kt.(kt_entries);
    |}.
Proof.
  intros commit_fn kt new_epoch issued_at expires_at nid new_underlay
    [Hpr [Hs [Hnd_n [Hnd_k [Hip_u [Hmlkem_u [Hcomm_u _]]]]]]] Hlease.
  unfold WF_KeyTable. simpl.
  repeat split.
  - apply Forall_forall. intros r' Hin'.
    apply update_peer_in_list_In in Hin'.
    destruct Hin' as [r [Hr ->]].
    pose proof (proj1 (Forall_forall _ _) Hpr r Hr) as Hr_wf.
    destruct (Nat.eqb r.(pr_node) nid); [exact Hr_wf | exact Hr_wf].
  - apply update_peer_preserves_sorted; [intro r; reflexivity | exact Hs].
  - rewrite update_peer_map_preserves; [exact Hnd_n | intro r; reflexivity].
  - rewrite update_peer_map_preserves; [exact Hnd_k | intro r; reflexivity].
  - intros r1' r2' ip H1' H2' Hown1' Hown2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hown1 : peer_owns_ip r1 ip)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hown1').
    assert (Hown2 : peer_owns_ip r2 ip)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hown2').
    pose proof (Hip_u r1 r2 ip Hr1 Hr2 Hown1 Hown2) as ->.
    reflexivity.
  - intros r1' r2' mk H1' H2' Hmk1' Hmk2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hmk1 : r1.(pr_mlkem_key) = Some mk)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hmk1').
    assert (Hmk2 : r2.(pr_mlkem_key) = Some mk)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hmk2').
    pose proof (Hmlkem_u r1 r2 mk Hr1 Hr2 Hmk1 Hmk2) as ->.
    reflexivity.
  - intros r1' r2' h H1' H2' Hcm1' Hcm2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hcm1 : r1.(pr_mlkem_commit) = Some h)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hcm1').
    assert (Hcm2 : r2.(pr_mlkem_commit) = Some h)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hcm2').
    pose proof (Hcomm_u r1 r2 h Hr1 Hr2 Hcm1 Hcm2) as ->.
    reflexivity.
  - intros _. exact Hlease.
Qed.

Lemma WF_KeyTable_revoke :
  forall commit_fn kt new_epoch issued_at expires_at nid,
    WF_KeyTable commit_fn kt ->
    issued_at < expires_at ->
    WF_KeyTable commit_fn {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := remove_peer_from_list nid kt.(kt_entries);
    |}.
Proof.
  intros commit_fn kt new_epoch issued_at expires_at nid
    [Hpr [Hs [Hnd_n [Hnd_k [Hip_u [Hmlkem_u [Hcomm_u _]]]]]]] Hlease.
  unfold WF_KeyTable, remove_peer_from_list. simpl.
  repeat split.
  - apply Forall_forall. intros r Hr.
    apply filter_In in Hr. destruct Hr as [Hr _].
    exact (proj1 (Forall_forall _ _) Hpr r Hr).
  - apply SortedByNodeId_filter. exact Hs.
  - apply NoDup_map_filter. exact Hnd_n.
  - apply NoDup_map_filter. exact Hnd_k.
  - intros r1 r2 ip H1 H2 Hown1 Hown2.
    apply filter_In in H1. destruct H1 as [H1 _].
    apply filter_In in H2. destruct H2 as [H2 _].
    exact (Hip_u r1 r2 ip H1 H2 Hown1 Hown2).
  - intros r1 r2 mk H1 H2 Hmk1 Hmk2.
    apply filter_In in H1. destruct H1 as [H1 _].
    apply filter_In in H2. destruct H2 as [H2 _].
    exact (Hmlkem_u r1 r2 mk H1 H2 Hmk1 Hmk2).
  - intros r1 r2 h H1 H2 Hcm1 Hcm2.
    apply filter_In in H1. destruct H1 as [H1 _].
    apply filter_In in H2. destruct H2 as [H2 _].
    exact (Hcomm_u r1 r2 h H1 H2 Hcm1 Hcm2).
  - intros _. exact Hlease.
Qed.

Lemma WF_KeyTable_rotate :
  forall commit_fn kt new_epoch issued_at expires_at nid new_pk,
    WF_KeyTable commit_fn kt ->
    issued_at < expires_at ->
    (forall r, In r kt.(kt_entries) -> r.(pr_pubkey) <> new_pk) ->
    WF_KeyTable commit_fn {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := update_peer_in_list nid (rotate_key_rec new_pk) kt.(kt_entries);
    |}.
Proof.
  intros commit_fn kt new_epoch issued_at expires_at nid new_pk
    [Hpr [Hs [Hnd_n [Hnd_k [Hip_u [Hmlkem_u [Hcomm_u _]]]]]]] Hlease Hfresh.
  unfold WF_KeyTable. simpl.
  repeat split.
  - apply Forall_forall. intros r' Hin'.
    apply update_peer_in_list_In in Hin'.
    destruct Hin' as [r [Hr ->]].
    pose proof (proj1 (Forall_forall _ _) Hpr r Hr) as Hr_wf.
    destruct (Nat.eqb r.(pr_node) nid); [exact Hr_wf | exact Hr_wf].
  - apply update_peer_preserves_sorted; [intro r; reflexivity | exact Hs].
  - rewrite update_peer_map_preserves; [exact Hnd_n | intro r; reflexivity].
  - apply update_peer_rotate_NoDup_pubkey; try assumption.
    intro Hin. apply in_map_iff in Hin.
    destruct Hin as [r [Hpk Hr]].
    exact (Hfresh r Hr Hpk).
  - intros r1' r2' ip H1' H2' Hown1' Hown2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hown1 : peer_owns_ip r1 ip)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hown1').
    assert (Hown2 : peer_owns_ip r2 ip)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hown2').
    pose proof (Hip_u r1 r2 ip Hr1 Hr2 Hown1 Hown2) as ->.
    reflexivity.
  - intros r1' r2' mk H1' H2' Hmk1' Hmk2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hmk1 : r1.(pr_mlkem_key) = Some mk)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hmk1').
    assert (Hmk2 : r2.(pr_mlkem_key) = Some mk)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hmk2').
    pose proof (Hmlkem_u r1 r2 mk Hr1 Hr2 Hmk1 Hmk2) as ->.
    reflexivity.
  - intros r1' r2' h H1' H2' Hcm1' Hcm2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hcm1 : r1.(pr_mlkem_commit) = Some h)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hcm1').
    assert (Hcm2 : r2.(pr_mlkem_commit) = Some h)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hcm2').
    pose proof (Hcomm_u r1 r2 h Hr1 Hr2 Hcm1 Hcm2) as ->.
    reflexivity.
  - intros _. exact Hlease.
Qed.

Lemma WF_KeyTable_set_mlkem_commit :
  forall commit_fn kt new_epoch issued_at expires_at nid r h,
    WF_KeyTable commit_fn kt ->
    issued_at < expires_at ->
    lookup_by_node kt nid = Some r ->
    (forall r', In r' kt.(kt_entries) -> r'.(pr_node) <> nid -> r'.(pr_mlkem_commit) <> Some h) ->
    WF_KeyTable commit_fn {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := update_peer_in_list nid (set_mlkem_commit_rec h) kt.(kt_entries);
    |}.
Proof.
  intros commit_fn kt new_epoch issued_at expires_at nid r h
    [Hpr [Hs [Hnd_n [Hnd_k [Hip_u [Hmlkem_u [Hcomm_u _]]]]]]] Hlease Hlu Hfresh_cm.
  destruct (lookup_by_node_sound _ _ _ Hlu) as [Hr_in Hr_nid].
  unfold WF_KeyTable. simpl.
  repeat split.
  - apply Forall_forall. intros r' Hin'.
    apply update_peer_in_list_In in Hin'.
    destruct Hin' as [r0 [Hr0 ->]].
    pose proof (proj1 (Forall_forall _ _) Hpr r0 Hr0) as Hr0_wf.
    destruct (Nat.eqb r0.(pr_node) nid) eqn:En; [| exact Hr0_wf].
    destruct Hr0_wf as [Hrm [Hrc [Hndc Hbind]]].
    unfold WF_PeerRecord, set_mlkem_commit_rec. simpl.
    split; [exact Hrm | split; [exact Hrc | split; [exact Hndc |]]].
    destruct (r0.(pr_mlkem_commit)) as [h_old |] eqn:Eold.
    + destruct (Nat.eqb h_old h) eqn:Eh.
      * apply nat_eqb_eq in Eh. subst h_old.
        destruct (r0.(pr_mlkem_key)) as [mk |]; [exact Hbind | exact I].
      * exact I.
    + exact I.
  - apply update_peer_preserves_sorted; [intro r0; reflexivity | exact Hs].
  - rewrite update_peer_map_preserves; [exact Hnd_n | intro r0; reflexivity].
  - rewrite update_peer_map_preserves; [exact Hnd_k | intro r0; reflexivity].
  - intros r1' r2' ip H1' H2' Hown1' Hown2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hown1 : peer_owns_ip r1 ip)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hown1').
    assert (Hown2 : peer_owns_ip r2 ip)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hown2').
    pose proof (Hip_u r1 r2 ip Hr1 Hr2 Hown1 Hown2) as ->.
    reflexivity.
  - intros r1' r2' mk H1' H2' Hmk1' Hmk2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hsub_mk : forall r0, (set_mlkem_commit_rec h r0).(pr_mlkem_key) = Some mk ->
                                  r0.(pr_mlkem_key) = Some mk).
    {
      intros r0 Hmk0. unfold set_mlkem_commit_rec in Hmk0; simpl in Hmk0.
      destruct (r0.(pr_mlkem_commit)) as [h_old |]; [| discriminate].
      destruct (Nat.eqb h_old h); [exact Hmk0 | discriminate].
    }
    assert (Hmk1 : r1.(pr_mlkem_key) = Some mk)
      by (destruct (Nat.eqb r1.(pr_node) nid); [apply Hsub_mk; exact Hmk1' | exact Hmk1']).
    assert (Hmk2 : r2.(pr_mlkem_key) = Some mk)
      by (destruct (Nat.eqb r2.(pr_node) nid); [apply Hsub_mk; exact Hmk2' | exact Hmk2']).
    pose proof (Hmlkem_u r1 r2 mk Hr1 Hr2 Hmk1 Hmk2) as ->.
    reflexivity.
  - intros r1' r2' h0 H1' H2' Hcm1' Hcm2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    destruct (Nat.eqb r1.(pr_node) nid) eqn:E1;
    destruct (Nat.eqb r2.(pr_node) nid) eqn:E2.
    + apply nat_eqb_eq in E1. apply nat_eqb_eq in E2.
      assert (Heq : r1 = r2).
      { eapply NoDup_map_unique; [exact Hnd_n | exact Hr1 | exact Hr2 | congruence]. }
      subst. reflexivity.
    + simpl in Hcm1'. inversion Hcm1'; subst h0.
      apply nat_eqb_neq in E2.
      exfalso. exact (Hfresh_cm r2 Hr2 E2 Hcm2').
    + simpl in Hcm2'. inversion Hcm2'; subst h0.
      apply nat_eqb_neq in E1.
      exfalso. exact (Hfresh_cm r1 Hr1 E1 Hcm1').
    + pose proof (Hcomm_u r1 r2 h0 Hr1 Hr2 Hcm1' Hcm2') as ->.
      reflexivity.
  - intros _. exact Hlease.
Qed.

Lemma WF_KeyTable_register_mlkem_key :
  forall commit_fn kt new_epoch issued_at expires_at nid r h mk,
    WF_KeyTable commit_fn kt ->
    issued_at < expires_at ->
    lookup_by_node kt nid = Some r ->
    r.(pr_mlkem_commit) = Some h ->
    commit_fn mk = h ->
    (forall r', In r' kt.(kt_entries) -> r'.(pr_node) <> nid -> r'.(pr_mlkem_key) <> Some mk) ->
    WF_KeyTable commit_fn {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := update_peer_in_list nid (register_mlkem_key_rec mk) kt.(kt_entries);
    |}.
Proof.
  intros commit_fn kt new_epoch issued_at expires_at nid r h mk
    [Hpr [Hs [Hnd_n [Hnd_k [Hip_u [Hmlkem_u [Hcomm_u _]]]]]]] Hlease Hlu Hcommit Hmatch Hfresh.
  destruct (lookup_by_node_sound _ _ _ Hlu) as [Hr_in Hr_nid].
  unfold WF_KeyTable. simpl.
  repeat split.
  - apply Forall_forall. intros r' Hin'.
    apply update_peer_in_list_In in Hin'.
    destruct Hin' as [r0 [Hr0 ->]].
    pose proof (proj1 (Forall_forall _ _) Hpr r0 Hr0) as Hr0_wf.
    destruct (Nat.eqb r0.(pr_node) nid) eqn:En; [| exact Hr0_wf].
    apply nat_eqb_eq in En.
    assert (Heq : r0 = r).
    { eapply NoDup_map_unique; [exact Hnd_n | exact Hr0 | exact Hr_in | congruence]. }
    subst r0.
    destruct Hr0_wf as [Hrm [Hrc [Hndc _]]].
    unfold WF_PeerRecord, register_mlkem_key_rec. simpl.
    rewrite Hcommit.
    split; [exact Hrm | split; [exact Hrc | split; [exact Hndc | exact Hmatch]]].
  - apply update_peer_preserves_sorted; [intro r0; reflexivity | exact Hs].
  - rewrite update_peer_map_preserves; [exact Hnd_n | intro r0; reflexivity].
  - rewrite update_peer_map_preserves; [exact Hnd_k | intro r0; reflexivity].
  - intros r1' r2' ip H1' H2' Hown1' Hown2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hown1 : peer_owns_ip r1 ip)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hown1').
    assert (Hown2 : peer_owns_ip r2 ip)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hown2').
    pose proof (Hip_u r1 r2 ip Hr1 Hr2 Hown1 Hown2) as ->.
    reflexivity.
  - intros r1' r2' mk0 H1' H2' Hmk1' Hmk2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    destruct (Nat.eqb r1.(pr_node) nid) eqn:E1;
    destruct (Nat.eqb r2.(pr_node) nid) eqn:E2.
    + apply nat_eqb_eq in E1. apply nat_eqb_eq in E2.
      assert (Heq : r1 = r2).
      { eapply NoDup_map_unique; [exact Hnd_n | exact Hr1 | exact Hr2 | congruence]. }
      subst. reflexivity.
    + simpl in Hmk1'. inversion Hmk1'; subst mk0.
      apply nat_eqb_neq in E2.
      exfalso. exact (Hfresh r2 Hr2 E2 Hmk2').
    + simpl in Hmk2'. inversion Hmk2'; subst mk0.
      apply nat_eqb_neq in E1.
      exfalso. exact (Hfresh r1 Hr1 E1 Hmk1').
    + pose proof (Hmlkem_u r1 r2 mk0 Hr1 Hr2 Hmk1' Hmk2') as ->.
      reflexivity.
  - intros r1' r2' h0 H1' H2' Hcm1' Hcm2'.
    apply update_peer_in_list_In in H1'.
    apply update_peer_in_list_In in H2'.
    destruct H1' as [r1 [Hr1 ->]].
    destruct H2' as [r2 [Hr2 ->]].
    assert (Hcm1 : r1.(pr_mlkem_commit) = Some h0)
      by (destruct (Nat.eqb r1.(pr_node) nid); exact Hcm1').
    assert (Hcm2 : r2.(pr_mlkem_commit) = Some h0)
      by (destruct (Nat.eqb r2.(pr_node) nid); exact Hcm2').
    pose proof (Hcomm_u r1 r2 h0 Hr1 Hr2 Hcm1 Hcm2) as ->.
    reflexivity.
  - intros _. exact Hlease.
Qed.

Lemma WF_KeyTable_refresh :
  forall commit_fn kt new_epoch issued_at expires_at,
    WF_KeyTable commit_fn kt ->
    issued_at < expires_at ->
    WF_KeyTable commit_fn {|
      kt_epoch := new_epoch;
      kt_issued_at := issued_at;
      kt_expires_at := expires_at;
      kt_entries := kt.(kt_entries);
    |}.
Proof.
  intros commit_fn kt new_epoch issued_at expires_at
    [Hpr [Hs [Hnd_n [Hnd_k [Hip_u [Hmk_u [Hcm_u _]]]]]]] Hlease.
  unfold WF_KeyTable; simpl.
  repeat split; try assumption.
  intros _. exact Hlease.
Qed.

(** ** Global Inductive System Invariant *)

Record SysInv (commit_fn : MLKEMPubKey -> MLKEMCommit) (st : SysState) : Prop := {
  inv_empty_in_history :
    In empty_key_table st.(server).(srv_history);
  inv_srv_table_in_history :
    In st.(server).(srv_table) st.(server).(srv_history);
  inv_srv_epoch :
    st.(server).(srv_table).(kt_epoch) = st.(server).(srv_epoch);
  inv_history_wf :
    Forall (WF_KeyTable commit_fn) st.(server).(srv_history);
  inv_history_epochs :
    Forall (fun kt => kt.(kt_epoch) <= st.(server).(srv_epoch))
      st.(server).(srv_history);
  inv_history_times :
    Forall (fun kt =>
      kt.(kt_issued_at) <= st.(sys_time) /\
      kt.(kt_expires_at) <= kt.(kt_issued_at) + LEASE_TTL)
      st.(server).(srv_history);
  inv_history_keys_ever :
    Forall
      (fun kt => Forall (fun r => In r.(pr_pubkey) st.(server).(srv_ever_keys))
                        kt.(kt_entries))
      st.(server).(srv_history);
  inv_revoked_meta :
    forall pk e_rev t_rev,
      In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
      In pk st.(server).(srv_ever_keys) /\
      e_rev <= st.(server).(srv_epoch) /\
      t_rev <= st.(sys_time);
  inv_revoked_enforced :
    forall pk e_rev t_rev kt,
      In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
      In kt st.(server).(srv_history) ->
      e_rev <= kt.(kt_epoch) ->
      lookup_by_key kt pk = None;
  inv_revoked_pre_expiry :
    forall pk e_rev t_rev kt,
      In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
      In kt st.(server).(srv_history) ->
      kt.(kt_epoch) < e_rev ->
      kt.(kt_expires_at) <= t_rev + LEASE_TTL;
  inv_signed_ctrl_in_history :
    forall cm,
      In cm st.(net_ctrl) ->
      cm.(cm_signed) = true ->
      In cm.(cm_table) st.(server).(srv_history);
  inv_signed_delta_in_history :
    forall dm,
      In dm st.(net_deltas) ->
      dm.(dm_signed) = true ->
      exists base,
        In base st.(server).(srv_history) /\
        In dm.(dm_target) st.(server).(srv_history) /\
        DeltaValidFor commit_fn base dm.(dm_target) dm.(dm_delta);
  inv_net_relay_mode :
    Forall (fun pkt => pkt.(dp_mode) = BlindRelay) st.(net_relay);
  inv_net_data_no_central :
    Forall (fun pkt => pkt.(dp_mode) = DirectP2P \/ pkt.(dp_mode) = BlindRelay)
      st.(net_data);
  inv_nodes :
    forall nid nd,
      st.(nodes) nid = Some nd ->
      nd.(nd_max_epoch) <= st.(server).(srv_epoch) /\
      (forall kt,
         nd.(nd_local_table) = Some kt ->
         In kt st.(server).(srv_history) /\
         kt.(kt_epoch) = nd.(nd_max_epoch)) /\
      (forall pk e t,
         In (mkRevCert pk e t true) nd.(nd_rev_set) ->
         In (pk, e, t) st.(server).(srv_revoked)) /\
      (forall pkt,
         In pkt nd.(nd_delivered) ->
         (pkt.(dp_mode) = DirectP2P \/ pkt.(dp_mode) = BlindRelay) /\
         exists kt sender_rec,
           In kt st.(server).(srv_history) /\
           lookup_by_key kt pkt.(dp_sender_pk) = Some sender_rec /\
           peer_owns_ip sender_rec pkt.(dp_src_ip));
}.

Lemma mode_neq_central_disj :
  forall m, m <> CentralCoord -> m = DirectP2P \/ m = BlindRelay.
Proof.
  intros [] H; [left; reflexivity | right; reflexivity | exfalso; exact (H eq_refl)].
Qed.

Lemma mode_disj_neq_central :
  forall m, (m = DirectP2P \/ m = BlindRelay) -> m <> CentralCoord.
Proof.
  intros m [-> | ->]; discriminate.
Qed.

Lemma SysInv_init : forall commit_fn, SysInv commit_fn init_state.
Proof.
  intro commit_fn.
  constructor; simpl.
  - left; reflexivity.
  - left; reflexivity.
  - reflexivity.
  - constructor; [exact (WF_KeyTable_empty commit_fn) | constructor].
  - constructor; [apply nat_le_refl | constructor].
  - constructor; [split; [apply nat_le_refl | apply nat_le_0_l] | constructor].
  - constructor; [constructor | constructor].
  - intros pk e_rev t_rev Hrev. contradiction.
  - intros pk e_rev t_rev kt Hrev. contradiction.
  - intros pk e_rev t_rev kt Hrev. contradiction.
  - intros cm Hcm. contradiction.
  - intros dm Hdm. contradiction.
  - constructor.
  - constructor.
  - intros nid nd Hnd. discriminate.
Qed.

(** Shared helper for the six key-preserving server updates
    ([Step_AllocateClientIP], [Step_ReleaseClientIP], [Step_UpdateUnderlay],
     [Step_SetMLKEMCommitment], [Step_RegisterMLKEMKey], and
     [Step_RefreshLease]). *)
Lemma SysInv_key_preserving_update :
  forall commit_fn st new_table,
    SysInv commit_fn st ->
    new_table.(kt_epoch) = S st.(server).(srv_epoch) ->
    new_table.(kt_issued_at) = st.(sys_time) ->
    new_table.(kt_expires_at) = st.(sys_time) + LEASE_TTL ->
    WF_KeyTable commit_fn new_table ->
    (forall r', In r' new_table.(kt_entries) ->
       exists r, In r st.(server).(srv_table).(kt_entries) /\
                 r'.(pr_pubkey) = r.(pr_pubkey)) ->
    SysInv commit_fn {|
      sys_time := st.(sys_time);
      server := {|
        srv_epoch := S st.(server).(srv_epoch);
        srv_table := new_table;
        srv_revoked := st.(server).(srv_revoked);
        srv_ever_keys := st.(server).(srv_ever_keys);
        srv_history := new_table :: st.(server).(srv_history);
      |};
      nodes := st.(nodes);
      net_ctrl := {| cm_signed := true; cm_table := new_table |} :: st.(net_ctrl);
      net_deltas := st.(net_deltas);
      net_data := st.(net_data);
      net_relay := st.(net_relay);
    |}.
Proof.
  intros commit_fn st new_table Hinv Hep Hiss Hexp Hwf Hkeys_sub.
  assert (Hsrv_keys : Forall (fun r => In r.(pr_pubkey) st.(server).(srv_ever_keys))
                             st.(server).(srv_table).(kt_entries))
    by exact (proj1 (Forall_forall _ _) (inv_history_keys_ever _ _ Hinv) _
                    (inv_srv_table_in_history _ _ Hinv)).
  constructor; simpl.
  - right. exact (inv_empty_in_history _ _ Hinv).
  - left; reflexivity.
  - exact Hep.
  - constructor; [exact Hwf | exact (inv_history_wf _ _ Hinv)].
  - constructor; [rewrite Hep; apply nat_le_refl |].
    eapply Forall_weaken; [| exact (inv_history_epochs _ _ Hinv)].
    intros kt Hle. apply le_S. exact Hle.
  - constructor.
    + rewrite Hiss, Hexp. split; apply nat_le_refl.
    + exact (inv_history_times _ _ Hinv).
  - constructor.
    + apply Forall_forall. intros r' Hr'.
      destruct (Hkeys_sub r' Hr') as [r [Hr Hpk]].
      rewrite Hpk.
      exact (proj1 (Forall_forall _ _) Hsrv_keys r Hr).
    + exact (inv_history_keys_ever _ _ Hinv).
  - intros pk' e_rev t_rev Hrev.
    destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [Hev [Hlep Hlt]].
    split; [exact Hev | split; [apply le_S; exact Hlep | exact Hlt]].
  - intros pk' e_rev t_rev kt Hrev [<- | Hhist] Hle.
    + apply lookup_by_key_none_iff. intros r' Hr'.
      destruct (Hkeys_sub r' Hr') as [r [Hr Hpk]].
      rewrite Hpk.
      destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [_ [Hrev_le _]].
      rewrite <- (inv_srv_epoch _ _ Hinv) in Hrev_le.
      pose proof (inv_revoked_enforced _ _ Hinv pk' e_rev t_rev st.(server).(srv_table)
                    Hrev (inv_srv_table_in_history _ _ Hinv) Hrev_le) as Hnone.
      exact (proj1 (lookup_by_key_none_iff _ _) Hnone r Hr).
    + exact (inv_revoked_enforced _ _ Hinv pk' e_rev t_rev kt Hrev Hhist Hle).
  - intros pk' e_rev t_rev kt Hrev [<- | Hhist] Hlt.
    + exfalso.
      destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [_ [Hrev_le _]].
      rewrite Hep in Hlt.
      exact (nat_le_not_lt _ _ Hrev_le (nat_lt_trans _ _ _ (le_n (S st.(server).(srv_epoch))) Hlt)).
    + exact (inv_revoked_pre_expiry _ _ Hinv pk' e_rev t_rev kt Hrev Hhist Hlt).
  - intros cm [<- | Hcm] Hsig.
    + left; reflexivity.
    + right. exact (inv_signed_ctrl_in_history _ _ Hinv cm Hcm Hsig).
  - intros dm Hdm Hsig.
    destruct (inv_signed_delta_in_history _ _ Hinv dm Hdm Hsig) as [base [Hb [Ht Hv]]].
    exists base. split; [right; exact Hb | split; [right; exact Ht | exact Hv]].
  - exact (inv_net_relay_mode _ _ Hinv).
  - exact (inv_net_data_no_central _ _ Hinv).
  - intros nid' nd' Hnd'.
    destruct (inv_nodes _ _ Hinv nid' nd' Hnd') as [Hme_le [Htab [Hrev_nd Hdel]]].
    split; [apply le_S; exact Hme_le |].
    split.
    + intros kt Hkt. destruct (Htab kt Hkt) as [Hhin Hepk].
      split; [right; exact Hhin | exact Hepk].
    + split; [exact Hrev_nd |].
      intros pkt Hpkt.
      destruct (Hdel pkt Hpkt) as [Hmode [kt [srec [Hkt [Hlu Hown]]]]].
      split; [exact Hmode |].
      exists kt, srec. repeat split; [right; exact Hkt | exact Hlu | exact Hown].
Qed.

Lemma SysInv_step :
  forall commit_fn st st',
    SysInv commit_fn st -> Step commit_fn st st' -> SysInv commit_fn st'.
Proof.
  intros commit_fn st st' Hinv Hstep.
  destruct Hstep.

  (* 1. Step_EnrollNode *)
  - assert (Hsrv_wf : WF_KeyTable commit_fn st.(server).(srv_table))
      by exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    assert (Hsrv_s : SortedByNodeId st.(server).(srv_table).(kt_entries))
      by (destruct Hsrv_wf as [_ [Hs _]]; exact Hs).
    assert (Hsrv_keys : Forall (fun r => In r.(pr_pubkey) st.(server).(srv_ever_keys))
                               st.(server).(srv_table).(kt_entries))
      by exact (proj1 (Forall_forall _ _) (inv_history_keys_ever _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    assert (Hno_pk : forall r, In r st.(server).(srv_table).(kt_entries) -> r.(pr_pubkey) <> pk).
    {
      intros r Hr Heq.
      apply H1. rewrite <- Heq.
      exact (proj1 (Forall_forall _ _) Hsrv_keys r Hr).
    }
    assert (Hfresh_win : st.(sys_time) < st.(sys_time) + LEASE_TTL)
      by exact (proj1 (lease_valid_fresh_window st.(sys_time))).
    constructor; simpl.
    + right. exact (inv_empty_in_history _ _ Hinv).
    + left; reflexivity.
    + reflexivity.
    + constructor.
      * apply WF_KeyTable_enroll; assumption.
      * exact (inv_history_wf _ _ Hinv).
    + constructor; [apply nat_le_refl |].
      eapply Forall_weaken; [| exact (inv_history_epochs _ _ Hinv)].
      intros kt Hle. apply le_S. exact Hle.
    + constructor; [split; apply nat_le_refl | exact (inv_history_times _ _ Hinv)].
    + constructor.
      * apply Forall_forall. intros r Hr.
        destruct (upsert_peer_in_inv new_rec _ r Hsrv_s Hr) as [-> | [Hr_in _]].
        -- simpl. left; reflexivity.
        -- right. exact (proj1 (Forall_forall _ _) Hsrv_keys r Hr_in).
      * eapply Forall_weaken; [| exact (inv_history_keys_ever _ _ Hinv)].
        intros kt Hkt. eapply Forall_weaken; [| exact Hkt].
        intros r Hr. right; exact Hr.
    + intros pk' e_rev t_rev Hrev.
      destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [Hev [Hlep Hlt]].
      split; [right; exact Hev | split; [apply le_S; exact Hlep | exact Hlt]].
    + intros pk' e_rev t_rev kt Hrev [<- | Hhist] Hep.
      * apply lookup_by_key_none_iff. intros r Hr. simpl in Hr.
        destruct (upsert_peer_in_inv new_rec _ r Hsrv_s Hr) as [-> | [Hr_in _]].
        -- simpl. intro Heq. subst.
           destruct (inv_revoked_meta _ _ Hinv _ _ _ Hrev) as [Hin_ev _].
           exact (H1 Hin_ev).
        -- destruct (inv_revoked_meta _ _ Hinv _ _ _ Hrev) as [_ [Hrev_le _]].
           rewrite <- (inv_srv_epoch _ _ Hinv) in Hrev_le.
           pose proof (inv_revoked_enforced _ _ Hinv pk' e_rev t_rev st.(server).(srv_table)
                         Hrev (inv_srv_table_in_history _ _ Hinv) Hrev_le) as Hnone.
           exact (proj1 (lookup_by_key_none_iff _ _) Hnone r Hr_in).
      * exact (inv_revoked_enforced _ _ Hinv pk' e_rev t_rev kt Hrev Hhist Hep).
    + intros pk' e_rev t_rev kt Hrev [<- | Hhist] Hlt.
      * exfalso. simpl in Hlt.
        destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [_ [Hrev_le _]].
        exact (nat_le_not_lt _ _ Hrev_le (nat_lt_trans _ _ _ (le_n (S st.(server).(srv_epoch))) Hlt)).
      * exact (inv_revoked_pre_expiry _ _ Hinv pk' e_rev t_rev kt Hrev Hhist Hlt).
    + intros cm [<- | Hcm] Hsig.
      * left; reflexivity.
      * right. exact (inv_signed_ctrl_in_history _ _ Hinv cm Hcm Hsig).
    + intros dm Hdm Hsig.
      destruct (inv_signed_delta_in_history _ _ Hinv dm Hdm Hsig) as [base [Hb [Ht Hv]]].
      exists base. split; [right; exact Hb | split; [right; exact Ht | exact Hv]].
    + exact (inv_net_relay_mode _ _ Hinv).
    + exact (inv_net_data_no_central _ _ Hinv).
    + intros nid' nd' Hnd'.
      destruct (nat_eq_dec nid' nid) as [-> | Hneq].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst; simpl.
        split; [apply nat_le_0_l |].
        split; [intros kt Hkt; discriminate |].
        split; [intros pk' e' t' Hin; contradiction |].
        intros pkt Hpkt; contradiction.
      * rewrite update_node_neq in Hnd' by exact Hneq.
        destruct (inv_nodes _ _ Hinv nid' nd' Hnd') as [Hme_le [Htab [Hrev_nd Hdel]]].
        split; [apply le_S; exact Hme_le |].
        split.
        -- intros kt Hkt. destruct (Htab kt Hkt) as [Hhin Hepk].
           split; [right; exact Hhin | exact Hepk].
        -- split; [exact Hrev_nd |].
           intros pkt Hpkt.
           destruct (Hdel pkt Hpkt) as [Hmode [kt [srec [Hkt [Hlu Hown]]]]].
           split; [exact Hmode |].
           exists kt, srec. repeat split; [right; exact Hkt | exact Hlu | exact Hown].

  (* 2. Step_AllocateClientIP *)
  - assert (Hsrv_wf : WF_KeyTable commit_fn st.(server).(srv_table))
      by exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    apply SysInv_key_preserving_update; [exact Hinv | reflexivity | reflexivity | reflexivity | |].
    + apply WF_KeyTable_allocate;
        [exact Hsrv_wf | exact (proj1 (lease_valid_fresh_window st.(sys_time))) | exact H0 | exact H1].
    + intros r' Hr'. simpl in Hr'.
      apply update_peer_in_list_In in Hr'.
      destruct Hr' as [r0 [Hr0 ->]].
      exists r0. split; [exact Hr0 |].
      destruct (Nat.eqb r0.(pr_node) nid); reflexivity.

  (* 3. Step_ReleaseClientIP *)
  - assert (Hsrv_wf : WF_KeyTable commit_fn st.(server).(srv_table))
      by exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    apply SysInv_key_preserving_update; [exact Hinv | reflexivity | reflexivity | reflexivity | |].
    + apply WF_KeyTable_release;
        [exact Hsrv_wf | exact (proj1 (lease_valid_fresh_window st.(sys_time)))].
    + intros r' Hr'. simpl in Hr'.
      apply update_peer_in_list_In in Hr'.
      destruct Hr' as [r0 [Hr0 ->]].
      exists r0. split; [exact Hr0 |].
      destruct (Nat.eqb r0.(pr_node) nid); reflexivity.

  (* 4. Step_UpdateUnderlay *)
  - assert (Hsrv_wf : WF_KeyTable commit_fn st.(server).(srv_table))
      by exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    apply SysInv_key_preserving_update; [exact Hinv | reflexivity | reflexivity | reflexivity | |].
    + apply WF_KeyTable_underlay;
        [exact Hsrv_wf | exact (proj1 (lease_valid_fresh_window st.(sys_time)))].
    + intros r' Hr'. simpl in Hr'.
      apply update_peer_in_list_In in Hr'.
      destruct Hr' as [r0 [Hr0 ->]].
      exists r0. split; [exact Hr0 |].
      destruct (Nat.eqb r0.(pr_node) nid); reflexivity.

  (* 5. Step_RevokeNode *)
  - assert (Hsrv_wf : WF_KeyTable commit_fn st.(server).(srv_table))
      by exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    assert (Hsrv_keys : Forall (fun r => In r.(pr_pubkey) st.(server).(srv_ever_keys))
                               st.(server).(srv_table).(kt_entries))
      by exact (proj1 (Forall_forall _ _) (inv_history_keys_ever _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    destruct (lookup_by_node_sound _ _ _ H) as [Hr_in Hr_nid].
    constructor; simpl.
    + right. exact (inv_empty_in_history _ _ Hinv).
    + left; reflexivity.
    + reflexivity.
    + constructor;
        [apply WF_KeyTable_revoke; [exact Hsrv_wf | exact (proj1 (lease_valid_fresh_window st.(sys_time)))]
        | exact (inv_history_wf _ _ Hinv)].
    + constructor; [apply nat_le_refl |].
      eapply Forall_weaken; [| exact (inv_history_epochs _ _ Hinv)].
      intros kt Hle. apply le_S. exact Hle.
    + constructor; [split; apply nat_le_refl | exact (inv_history_times _ _ Hinv)].
    + constructor.
      * apply Forall_forall. intros r' Hr'.
        unfold remove_peer_from_list in Hr'.
        apply filter_In in Hr'. destruct Hr' as [Hr' _].
        exact (proj1 (Forall_forall _ _) Hsrv_keys r' Hr').
      * exact (inv_history_keys_ever _ _ Hinv).
    + intros pk' e_rev t_rev [Htrip | Hrev].
      * inversion Htrip; subst.
        split; [exact (proj1 (Forall_forall _ _) Hsrv_keys r Hr_in) | split; apply nat_le_refl].
      * destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [Hev [Hlep Hlt]].
        split; [exact Hev | split; [apply le_S; exact Hlep | exact Hlt]].
    + intros pk' e_rev t_rev kt [Htrip | Hrev] [<- | Hhist] Hle.
      * inversion Htrip; subst.
        apply lookup_by_key_none_iff. intros r' Hr'. simpl in Hr'.
        unfold remove_peer_from_list in Hr'.
        apply filter_In in Hr'. destruct Hr' as [Hr' Hfilt].
        intro Hpk_eq.
        destruct Hsrv_wf as [_ [_ [_ [Hnd_k _]]]].
        pose proof (NoDup_map_unique pr_pubkey _ r' r Hnd_k Hr' Hr_in Hpk_eq) as ->.
        rewrite nat_eqb_refl in Hfilt. simpl in Hfilt. discriminate.
      * inversion Htrip; subst.
        exfalso.
        pose proof (proj1 (Forall_forall _ _) (inv_history_epochs _ _ Hinv) kt Hhist) as Hkt_le.
        exact (nat_le_not_lt _ _ Hkt_le Hle).
      * apply lookup_by_key_none_iff. intros r' Hr'. simpl in Hr'.
        unfold remove_peer_from_list in Hr'.
        apply filter_In in Hr'. destruct Hr' as [Hr' _].
        destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [_ [Hrev_le _]].
        rewrite <- (inv_srv_epoch _ _ Hinv) in Hrev_le.
        pose proof (inv_revoked_enforced _ _ Hinv pk' e_rev t_rev st.(server).(srv_table)
                      Hrev (inv_srv_table_in_history _ _ Hinv) Hrev_le) as Hnone.
        exact (proj1 (lookup_by_key_none_iff _ _) Hnone r' Hr').
      * exact (inv_revoked_enforced _ _ Hinv pk' e_rev t_rev kt Hrev Hhist Hle).
    + intros pk' e_rev t_rev kt [Htrip | Hrev] [<- | Hhist] Hlt.
      * inversion Htrip; subst. simpl in Hlt.
        exfalso. exact (nat_lt_irrefl _ Hlt).
      * inversion Htrip; subst.
        destruct (proj1 (Forall_forall _ _) (inv_history_times _ _ Hinv) kt Hhist) as [Hiss Hexp].
        exact (nat_le_trans _ _ _ Hexp (nat_add_le_mono_r LEASE_TTL _ _ Hiss)).
      * exfalso. simpl in Hlt.
        destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [_ [Hrev_le _]].
        exact (nat_le_not_lt _ _ Hrev_le (nat_lt_trans _ _ _ (le_n (S st.(server).(srv_epoch))) Hlt)).
      * exact (inv_revoked_pre_expiry _ _ Hinv pk' e_rev t_rev kt Hrev Hhist Hlt).
    + intros cm [<- | Hcm] Hsig.
      * left; reflexivity.
      * right. exact (inv_signed_ctrl_in_history _ _ Hinv cm Hcm Hsig).
    + intros dm Hdm Hsig.
      destruct (inv_signed_delta_in_history _ _ Hinv dm Hdm Hsig) as [base [Hb [Ht Hv]]].
      exists base. split; [right; exact Hb | split; [right; exact Ht | exact Hv]].
    + exact (inv_net_relay_mode _ _ Hinv).
    + exact (inv_net_data_no_central _ _ Hinv).
    + intros nid' nd' Hnd'.
      destruct (inv_nodes _ _ Hinv nid' nd' Hnd') as [Hme_le [Htab [Hrev_nd Hdel]]].
      split; [apply le_S; exact Hme_le |].
      split.
      * intros kt Hkt. destruct (Htab kt Hkt) as [Hhin Hepk].
        split; [right; exact Hhin | exact Hepk].
      * split; [intros pk' e' t' Hin; right; exact (Hrev_nd pk' e' t' Hin) |].
        intros pkt Hpkt.
        destruct (Hdel pkt Hpkt) as [Hmode [kt [srec [Hkt [Hlu Hown]]]]].
        split; [exact Hmode |].
        exists kt, srec. repeat split; [right; exact Hkt | exact Hlu | exact Hown].

  (* 6. Step_KeyRotate *)
  - assert (Hsrv_wf : WF_KeyTable commit_fn st.(server).(srv_table))
      by exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    assert (Hsrv_keys : Forall (fun r => In r.(pr_pubkey) st.(server).(srv_ever_keys))
                               st.(server).(srv_table).(kt_entries))
      by exact (proj1 (Forall_forall _ _) (inv_history_keys_ever _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    destruct (lookup_by_node_sound _ _ _ H) as [Hr_in Hr_nid].
    assert (Hno_new_pk : forall r0, In r0 st.(server).(srv_table).(kt_entries) -> r0.(pr_pubkey) <> new_pk).
    {
      intros r0 Hr0 Heq.
      apply H1. rewrite <- Heq.
      exact (proj1 (Forall_forall _ _) Hsrv_keys r0 Hr0).
    }
    constructor; simpl.
    + right. exact (inv_empty_in_history _ _ Hinv).
    + left; reflexivity.
    + reflexivity.
    + constructor;
        [apply WF_KeyTable_rotate;
         [exact Hsrv_wf | exact (proj1 (lease_valid_fresh_window st.(sys_time))) | exact Hno_new_pk]
        | exact (inv_history_wf _ _ Hinv)].
    + constructor; [apply nat_le_refl |].
      eapply Forall_weaken; [| exact (inv_history_epochs _ _ Hinv)].
      intros kt Hle. apply le_S. exact Hle.
    + constructor; [split; apply nat_le_refl | exact (inv_history_times _ _ Hinv)].
    + constructor.
      * apply Forall_forall. intros r' Hr'.
        apply update_peer_in_list_In in Hr'.
        destruct Hr' as [r0 [Hr0 ->]].
        destruct (Nat.eqb r0.(pr_node) nid).
        -- simpl. left; reflexivity.
        -- right. exact (proj1 (Forall_forall _ _) Hsrv_keys r0 Hr0).
      * eapply Forall_weaken; [| exact (inv_history_keys_ever _ _ Hinv)].
        intros kt Hkt. eapply Forall_weaken; [| exact Hkt].
        intros r0 Hr0. right; exact Hr0.
    + intros pk' e_rev t_rev [Htrip | Hrev].
      * inversion Htrip; subst.
        split; [right; exact (proj1 (Forall_forall _ _) Hsrv_keys r Hr_in) | split; apply nat_le_refl].
      * destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [Hev [Hlep Hlt]].
        split; [right; exact Hev | split; [apply le_S; exact Hlep | exact Hlt]].
    + intros pk' e_rev t_rev kt [Htrip | Hrev] [<- | Hhist] Hle.
      * inversion Htrip; subst.
        apply lookup_by_key_none_iff. intros r' Hr'. simpl in Hr'.
        apply update_peer_in_list_In in Hr'.
        destruct Hr' as [r0 [Hr0 ->]].
        destruct (Nat.eqb r0.(pr_node) r.(pr_node)) eqn:En.
        -- simpl. intro Heq.
           apply H1. rewrite Heq.
           exact (proj1 (Forall_forall _ _) Hsrv_keys r Hr_in).
        -- intro Hpk_eq.
           destruct Hsrv_wf as [_ [_ [_ [Hnd_k _]]]].
           pose proof (NoDup_map_unique pr_pubkey _ r0 r Hnd_k Hr0 Hr_in Hpk_eq) as ->.
           rewrite nat_eqb_refl in En. discriminate.
      * inversion Htrip; subst.
        exfalso.
        pose proof (proj1 (Forall_forall _ _) (inv_history_epochs _ _ Hinv) kt Hhist) as Hkt_le.
        exact (nat_le_not_lt _ _ Hkt_le Hle).
      * apply lookup_by_key_none_iff. intros r' Hr'. simpl in Hr'.
        apply update_peer_in_list_In in Hr'.
        destruct Hr' as [r0 [Hr0 ->]].
        destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [Hin_ev [Hrev_le _]].
        destruct (Nat.eqb r0.(pr_node) nid).
        -- simpl. intro Heq. apply H1. rewrite Heq. exact Hin_ev.
        -- rewrite <- (inv_srv_epoch _ _ Hinv) in Hrev_le.
           pose proof (inv_revoked_enforced _ _ Hinv pk' e_rev t_rev st.(server).(srv_table)
                         Hrev (inv_srv_table_in_history _ _ Hinv) Hrev_le) as Hnone.
           exact (proj1 (lookup_by_key_none_iff _ _) Hnone r0 Hr0).
      * exact (inv_revoked_enforced _ _ Hinv pk' e_rev t_rev kt Hrev Hhist Hle).
    + intros pk' e_rev t_rev kt [Htrip | Hrev] [<- | Hhist] Hlt.
      * inversion Htrip; subst. simpl in Hlt.
        exfalso. exact (nat_lt_irrefl _ Hlt).
      * inversion Htrip; subst.
        destruct (proj1 (Forall_forall _ _) (inv_history_times _ _ Hinv) kt Hhist) as [Hiss Hexp].
        exact (nat_le_trans _ _ _ Hexp (nat_add_le_mono_r LEASE_TTL _ _ Hiss)).
      * exfalso. simpl in Hlt.
        destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [_ [Hrev_le _]].
        exact (nat_le_not_lt _ _ Hrev_le (nat_lt_trans _ _ _ (le_n (S st.(server).(srv_epoch))) Hlt)).
      * exact (inv_revoked_pre_expiry _ _ Hinv pk' e_rev t_rev kt Hrev Hhist Hlt).
    + intros cm [<- | Hcm] Hsig.
      * left; reflexivity.
      * right. exact (inv_signed_ctrl_in_history _ _ Hinv cm Hcm Hsig).
    + intros dm Hdm Hsig.
      destruct (inv_signed_delta_in_history _ _ Hinv dm Hdm Hsig) as [base [Hb [Ht Hv]]].
      exists base. split; [right; exact Hb | split; [right; exact Ht | exact Hv]].
    + exact (inv_net_relay_mode _ _ Hinv).
    + exact (inv_net_data_no_central _ _ Hinv).
    + intros nid' nd' Hnd'.
      destruct (nat_eq_dec nid' nid) as [-> | Hneq].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst; simpl.
        destruct (inv_nodes _ _ Hinv _ nd H0) as [Hme_le [Htab [Hrev_nd Hdel]]].
        split; [apply le_S; exact Hme_le |].
        split.
        -- intros kt Hkt. destruct (Htab kt Hkt) as [Hhin Hepk].
           split; [right; exact Hhin | exact Hepk].
        -- split; [intros pk' e' t' Hin; right; exact (Hrev_nd pk' e' t' Hin) |].
           intros pkt Hpkt.
           destruct (Hdel pkt Hpkt) as [Hmode [kt [srec [Hkt [Hlu Hown]]]]].
           split; [exact Hmode |].
           exists kt, srec. repeat split; [right; exact Hkt | exact Hlu | exact Hown].
      * rewrite update_node_neq in Hnd' by exact Hneq.
        destruct (inv_nodes _ _ Hinv nid' nd' Hnd') as [Hme_le [Htab [Hrev_nd Hdel]]].
        split; [apply le_S; exact Hme_le |].
        split.
        -- intros kt Hkt. destruct (Htab kt Hkt) as [Hhin Hepk].
           split; [right; exact Hhin | exact Hepk].
        -- split; [intros pk' e' t' Hin; right; exact (Hrev_nd pk' e' t' Hin) |].
           intros pkt Hpkt.
           destruct (Hdel pkt Hpkt) as [Hmode [kt [srec [Hkt [Hlu Hown]]]]].
           split; [exact Hmode |].
           exists kt, srec. repeat split; [right; exact Hkt | exact Hlu | exact Hown].

  (* 7. Step_SetMLKEMCommitment *)
  - assert (Hsrv_wf : WF_KeyTable commit_fn st.(server).(srv_table))
      by exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    apply SysInv_key_preserving_update; [exact Hinv | reflexivity | reflexivity | reflexivity | |].
    + eapply WF_KeyTable_set_mlkem_commit;
        [exact Hsrv_wf | exact (proj1 (lease_valid_fresh_window st.(sys_time))) | exact H | exact H0].
    + intros r' Hr'. simpl in Hr'.
      apply update_peer_in_list_In in Hr'.
      destruct Hr' as [r0 [Hr0 ->]].
      exists r0. split; [exact Hr0 |].
      destruct (Nat.eqb r0.(pr_node) nid); reflexivity.

  (* 8. Step_RegisterMLKEMKey *)
  - assert (Hsrv_wf : WF_KeyTable commit_fn st.(server).(srv_table))
      by exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    apply SysInv_key_preserving_update; [exact Hinv | reflexivity | reflexivity | reflexivity | |].
    + eapply WF_KeyTable_register_mlkem_key;
        [exact Hsrv_wf | exact (proj1 (lease_valid_fresh_window st.(sys_time)))
        | exact H | exact H0 | exact H1 | exact H2].
    + intros r' Hr'. simpl in Hr'.
      apply update_peer_in_list_In in Hr'.
      destruct Hr' as [r0 [Hr0 ->]].
      exists r0. split; [exact Hr0 |].
      destruct (Nat.eqb r0.(pr_node) nid); reflexivity.

  (* 9. Step_RefreshLease *)
  - assert (Hsrv_wf : WF_KeyTable commit_fn st.(server).(srv_table))
      by exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ (inv_srv_table_in_history _ _ Hinv)).
    apply SysInv_key_preserving_update; [exact Hinv | reflexivity | reflexivity | reflexivity | |].
    + apply WF_KeyTable_refresh; [exact Hsrv_wf | exact (proj1 (lease_valid_fresh_window st.(sys_time)))].
    + intros r' Hr'. exists r'. split; [exact Hr' | reflexivity].

  (* 10. Step_PublishDelta *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    intros dm' [<- | Hdm'] Hsig.
    + exists base. split; [exact H | split; [exact H0 | exact H1]].
    + exact (inv_signed_delta_in_history _ _ Hinv dm' Hdm' Hsig).

  (* 11. Step_Tick *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    + eapply Forall_weaken; [| exact (inv_history_times _ _ Hinv)].
      intros kt [Hiss Hexp]. split; [apply le_S; exact Hiss | exact Hexp].
    + intros pk' e_rev t_rev Hrev.
      destruct (inv_revoked_meta _ _ Hinv pk' e_rev t_rev Hrev) as [Hev [Hlep Hlt]].
      split; [exact Hev | split; [exact Hlep | apply le_S; exact Hlt]].

  (* 12. Step_NodeSync *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv).
    intros nid' nd' Hnd'.
    destruct (nat_eq_dec nid' nid) as [-> | Hneq].
    + rewrite update_node_eq in Hnd'. inversion Hnd'; subst; simpl.
      destruct (inv_nodes _ _ Hinv nid nd H) as [_ [_ [Hrev_nd Hdel]]].
      pose proof (inv_signed_ctrl_in_history _ _ Hinv cm H0 H1) as Hhist.
      pose proof (proj1 (Forall_forall _ _) (inv_history_epochs _ _ Hinv) _ Hhist) as Hep_le.
      split; [exact Hep_le |].
      split; [intros kt Hkt; inversion Hkt; subst; split; [exact Hhist | reflexivity] |].
      split; [exact Hrev_nd | exact Hdel].
    + rewrite update_node_neq in Hnd' by exact Hneq.
      exact (inv_nodes _ _ Hinv nid' nd' Hnd').

  (* 13. Step_NodeSyncDelta *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv).
    intros nid' nd' Hnd'.
    destruct (nat_eq_dec nid' nid) as [-> | Hneq].
    + rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
      destruct (inv_nodes _ _ Hinv nid nd H) as [_ [_ [Hrev_nd Hdel]]].
      destruct (inv_signed_delta_in_history _ _ Hinv dm H1 H2) as [_ [_ [Htarget _]]].
      pose proof (proj1 (Forall_forall _ _) (inv_history_epochs _ _ Hinv) _ Htarget) as Hep_le.
      simpl in Hep_le.
      assert (Htarget_ep : dm.(dm_target).(kt_epoch) = dm.(dm_delta).(kd_new_epoch)).
      { rewrite <- H7. reflexivity. }
      rewrite Htarget_ep in Hep_le.
      split; [exact Hep_le |].
      split.
      * intros kt Hkt. unfold new_nd, next_table in Hkt. cbn [nd_local_table] in Hkt.
        inversion Hkt; subst kt.
        split; [rewrite H7; exact Htarget | reflexivity].
      * split; [exact Hrev_nd | exact Hdel].
    + rewrite update_node_neq in Hnd' by exact Hneq.
      exact (inv_nodes _ _ Hinv nid' nd' Hnd').

  (* 14. Step_NodeReboot *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv).
    intros nid' nd' Hnd'.
    destruct (nat_eq_dec nid' nid) as [-> | Hneq].
    + rewrite update_node_eq in Hnd'. inversion Hnd'; subst; simpl.
      destruct (inv_nodes _ _ Hinv nid nd H) as [Hme_le [_ [Hrev_nd _]]].
      split; [exact Hme_le |].
      split; [intros kt Hkt; discriminate |].
      split; [exact Hrev_nd |].
      intros pkt Hpkt; contradiction.
    + rewrite update_node_neq in Hnd' by exact Hneq.
      exact (inv_nodes _ _ Hinv nid' nd' Hnd').

  (* 15. Step_MergeRevocation *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv).
    intros nid' nd' Hnd'.
    destruct (nat_eq_dec nid' nid) as [-> | Hneq].
    + rewrite update_node_eq in Hnd'. inversion Hnd'; subst; simpl.
      destruct (inv_nodes _ _ Hinv nid nd H) as [Hme_le [Htab [Hrev_nd Hdel]]].
      split; [exact Hme_le |].
      split; [exact Htab |].
      split.
      * intros pk' e' t' Hin.
        unfold gset_merge in Hin.
        destruct (proj1 (in_app_iff _ _ _) Hin) as [H1 | H2].
        -- exact (Hrev_nd pk' e' t' H1).
        -- exact (H0 pk' e' t' H2).
      * exact Hdel.
    + rewrite update_node_neq in Hnd' by exact Hneq.
      exact (inv_nodes _ _ Hinv nid' nd' Hnd').

  (* 16. Step_SendDirect *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    constructor; [left; reflexivity | exact (inv_net_data_no_central _ _ Hinv)].

  (* 17. Step_SendViaBlindRelay *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    constructor; [reflexivity | exact (inv_net_relay_mode _ _ Hinv)].

  (* 18. Step_BlindRelayForward *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    constructor; [right; exact H0 | exact (inv_net_data_no_central _ _ Hinv)].

  (* 19. Step_ReceiveDirect *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv).
    intros nid' nd' Hnd'.
    destruct (nat_eq_dec nid' nid) as [-> | Hneq].
    + rewrite update_node_eq in Hnd'. inversion Hnd'; subst; simpl.
      destruct (inv_nodes _ _ Hinv nid nd H) as [Hme_le [Htab [Hrev_nd Hdel]]].
      destruct (Htab local_kt H0) as [Hlt_hist _].
      pose proof (proj1 (Forall_forall _ _) (inv_net_data_no_central _ _ Hinv) pkt H1) as Hmode.
      split; [exact Hme_le |].
      split; [exact Htab |].
      split; [exact Hrev_nd |].
      intros pkt' [<- | Hpkt'].
      * split; [exact Hmode |].
        exists local_kt, sender_rec.
        repeat split; assumption.
      * exact (Hdel pkt' Hpkt').
    + rewrite update_node_neq in Hnd' by exact Hneq.
      exact (inv_nodes _ _ Hinv nid' nd' Hnd').

  (* 20. Step_CompromisedActiveSpoof *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    constructor; [exact (mode_neq_central_disj mode H3) | exact (inv_net_data_no_central _ _ Hinv)].

  (* 21. Step_RevokedOrCompromisedSend *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    constructor; [exact (mode_neq_central_disj mode H0) | exact (inv_net_data_no_central _ _ Hinv)].

  (* 22. Step_RevokedOrCompromisedSendRelay *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    constructor; [reflexivity | exact (inv_net_relay_mode _ _ Hinv)].

  (* 23. Step_AdversaryForgeControl *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    intros cm [<- | Hcm] Hsig.
    + simpl in Hsig. discriminate.
    + exact (inv_signed_ctrl_in_history _ _ Hinv cm Hcm Hsig).

  (* 24. Step_AdversaryForgeDelta *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    intros dm [<- | Hdm] Hsig.
    + simpl in Hsig. discriminate.
    + exact (inv_signed_delta_in_history _ _ Hinv dm Hdm Hsig).

  (* 25. Step_AdversarySpoofData *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    constructor; [exact (mode_neq_central_disj mode H0) | exact (inv_net_data_no_central _ _ Hinv)].

  (* 26. Step_NetworkDropCtrl *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    intros cm' Hcm' Hsig.
    apply (inv_signed_ctrl_in_history _ _ Hinv cm'); [| exact Hsig].
    rewrite H.
    apply in_app_iff in Hcm'. apply in_app_iff.
    destruct Hcm' as [H1 | H2]; [left; exact H1 | right; right; exact H2].

  (* 27. Step_NetworkDropDelta *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    intros dm' Hdm' Hsig.
    apply (inv_signed_delta_in_history _ _ Hinv dm'); [| exact Hsig].
    rewrite H.
    apply in_app_iff in Hdm'. apply in_app_iff.
    destruct Hdm' as [H1 | H2]; [left; exact H1 | right; right; exact H2].

  (* 28. Step_NetworkDropData *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_relay_mode _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    apply Forall_forall. intros pkt' Hpkt'.
    apply (proj1 (Forall_forall _ _) (inv_net_data_no_central _ _ Hinv)).
    rewrite H.
    apply in_app_iff in Hpkt'. apply in_app_iff.
    destruct Hpkt' as [H1 | H2]; [left; exact H1 | right; right; exact H2].

  (* 29. Step_NetworkDropRelay *)
  - constructor; simpl;
      try exact (inv_empty_in_history _ _ Hinv);
      try exact (inv_srv_table_in_history _ _ Hinv);
      try exact (inv_srv_epoch _ _ Hinv);
      try exact (inv_history_wf _ _ Hinv);
      try exact (inv_history_epochs _ _ Hinv);
      try exact (inv_history_times _ _ Hinv);
      try exact (inv_history_keys_ever _ _ Hinv);
      try exact (inv_revoked_meta _ _ Hinv);
      try exact (inv_revoked_enforced _ _ Hinv);
      try exact (inv_revoked_pre_expiry _ _ Hinv);
      try exact (inv_signed_ctrl_in_history _ _ Hinv);
      try exact (inv_signed_delta_in_history _ _ Hinv);
      try exact (inv_net_data_no_central _ _ Hinv);
      try exact (inv_nodes _ _ Hinv).
    apply Forall_forall. intros pkt' Hpkt'.
    apply (proj1 (Forall_forall _ _) (inv_net_relay_mode _ _ Hinv)).
    rewrite H.
    apply in_app_iff in Hpkt'. apply in_app_iff.
    destruct Hpkt' as [H1 | H2]; [left; exact H1 | right; right; exact H2].
Qed.

Lemma SysInv_steps :
  forall commit_fn st1 st2,
    SysInv commit_fn st1 -> Steps commit_fn st1 st2 -> SysInv commit_fn st2.
Proof.
  intros commit_fn st1 st2 Hinv Hsteps.
  induction Hsteps.
  - exact Hinv.
  - exact (SysInv_step commit_fn st2 st3 (IHHsteps Hinv) H).
Qed.

Theorem SysInv_reachable :
  forall commit_fn st, Reachable commit_fn st -> SysInv commit_fn st.
Proof.
  intros commit_fn st Hreach.
  exact (SysInv_steps commit_fn init_state st (SysInv_init commit_fn) Hreach).
Qed.

(** Helper: any active peer record currently present in [st.(server).(srv_table)]
    cannot have an authentic revocation certificate in any node's [nd_rev_set]. *)
Lemma SysInv_active_peer_not_gset_revoked :
  forall commit_fn st nid nd r,
    SysInv commit_fn st ->
    st.(nodes) nid = Some nd ->
    In r st.(server).(srv_table).(kt_entries) ->
    ~ gset_revoked nd.(nd_rev_set) r.(pr_pubkey).
Proof.
  intros commit_fn st nid nd r Hinv Hnd Hr [e [t Hin_cert]].
  destruct (inv_nodes _ _ Hinv nid nd Hnd) as [_ [_ [Hrev_nd _]]].
  pose proof (Hrev_nd r.(pr_pubkey) e t Hin_cert) as Hrev.
  destruct (inv_revoked_meta _ _ Hinv r.(pr_pubkey) e t Hrev) as [_ [He_le _]].
  rewrite <- (inv_srv_epoch _ _ Hinv) in He_le.
  pose proof (inv_revoked_enforced _ _ Hinv r.(pr_pubkey) e t st.(server).(srv_table)
                Hrev (inv_srv_table_in_history _ _ Hinv) He_le) as Hnone.
  exact (proj1 (lookup_by_key_none_iff _ _) Hnone r Hr eq_refl).
Qed.

(** * Main Distributed Protocol Theorems *)

Theorem reachable_server_wf :
  forall commit_fn st,
    Reachable commit_fn st ->
    WF_KeyTable commit_fn st.(server).(srv_table) /\
    Forall (WF_KeyTable commit_fn) st.(server).(srv_history) /\
    (forall cm,
       In cm st.(net_ctrl) ->
       cm.(cm_signed) = true ->
       In cm.(cm_table) st.(server).(srv_history)).
Proof.
  intros commit_fn st Hreach.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  split.
  - exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _
                 (inv_srv_table_in_history _ _ Hinv)).
  - split.
    + exact (inv_history_wf _ _ Hinv).
    + exact (inv_signed_ctrl_in_history _ _ Hinv).
Qed.

Theorem reachable_nodes_authentic_and_wf :
  forall commit_fn st nid nd kt,
    Reachable commit_fn st ->
    st.(nodes) nid = Some nd ->
    nd.(nd_local_table) = Some kt ->
    In kt st.(server).(srv_history) /\
    WF_KeyTable commit_fn kt.
Proof.
  intros commit_fn st nid nd kt Hreach Hnd Hkt.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (inv_nodes _ _ Hinv nid nd Hnd) as [_ [Htab _]].
  destruct (Htab kt Hkt) as [Hin _].
  split.
  - exact Hin.
  - exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ Hin).
Qed.

Theorem node_epoch_monotone_step :
  forall commit_fn st st' nid nd,
    Step commit_fn st st' ->
    st.(nodes) nid = Some nd ->
    exists nd',
      st'.(nodes) nid = Some nd' /\
      nd.(nd_max_epoch) <= nd'.(nd_max_epoch).
Proof.
  intros commit_fn st st' nid nd Hstep Hnd.
  destruct Hstep; simpl;
    try (exists nd; split; [exact Hnd | apply nat_le_refl]).
  - (* Step_EnrollNode *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite H in Hnd. discriminate.
    + rewrite update_node_neq by exact Hneq.
      exists nd. split; [exact Hnd | apply nat_le_refl].
  - (* Step_KeyRotate *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq.
      rewrite H0 in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; apply nat_le_refl].
    + rewrite update_node_neq by exact Hneq.
      exists nd. split; [exact Hnd | apply nat_le_refl].
  - (* Step_NodeSync *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq.
      rewrite H in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl].
      destruct H2 as [Hlt | [_ Heq]].
      * apply le_S_n; apply le_S; exact Hlt.
      * rewrite Heq. apply nat_le_refl.
    + rewrite update_node_neq by exact Hneq.
      exists nd. split; [exact Hnd | apply nat_le_refl].
  - (* Step_NodeSyncDelta *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq.
      rewrite H in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; apply le_S_n; apply le_S; exact H4].
    + rewrite update_node_neq by exact Hneq.
      exists nd. split; [exact Hnd | apply nat_le_refl].
  - (* Step_NodeReboot *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq.
      rewrite H in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; apply nat_le_refl].
    + rewrite update_node_neq by exact Hneq.
      exists nd. split; [exact Hnd | apply nat_le_refl].
  - (* Step_MergeRevocation *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq.
      rewrite H in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; apply nat_le_refl].
    + rewrite update_node_neq by exact Hneq.
      exists nd. split; [exact Hnd | apply nat_le_refl].
  - (* Step_ReceiveDirect *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq.
      rewrite H in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; apply nat_le_refl].
    + rewrite update_node_neq by exact Hneq.
      exists nd. split; [exact Hnd | apply nat_le_refl].
Qed.

Theorem node_epoch_monotone :
  forall commit_fn st st' nid nd,
    Steps commit_fn st st' ->
    st.(nodes) nid = Some nd ->
    exists nd',
      st'.(nodes) nid = Some nd' /\
      nd.(nd_max_epoch) <= nd'.(nd_max_epoch).
Proof.
  intros commit_fn st st' nid nd Hsteps Hnd.
  induction Hsteps.
  - exists nd. split; [exact Hnd | apply nat_le_refl].
  - destruct (IHHsteps Hnd) as [nd2 [Hnd2 Hle12]].
    destruct (node_epoch_monotone_step commit_fn st2 st3 nid nd2 H Hnd2) as [nd3 [Hnd3 Hle23]].
    exists nd3. split; [exact Hnd3 | exact (nat_le_trans _ _ _ Hle12 Hle23)].
Qed.

(** Durable [nd_rev_set] monotonicity across EVERY [Step], including
    [Step_NodeReboot] and [Step_MergeRevocation]. *)
Theorem node_rev_set_monotone_step :
  forall commit_fn st st' nid nd,
    Step commit_fn st st' ->
    st.(nodes) nid = Some nd ->
    exists nd',
      st'.(nodes) nid = Some nd' /\
      forall c, In c nd.(nd_rev_set) -> In c nd'.(nd_rev_set).
Proof.
  intros commit_fn st st' nid nd Hstep Hnd.
  destruct Hstep; simpl;
    try (exists nd; split; [exact Hnd | intros c Hc; exact Hc]).
  - (* Step_EnrollNode *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite H in Hnd. discriminate.
    + rewrite update_node_neq by exact Hneq.
      exists nd; split; [exact Hnd | intros c Hc; exact Hc].
  - (* Step_KeyRotate *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq. rewrite H0 in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; intros c Hc; exact Hc].
    + rewrite update_node_neq by exact Hneq.
      exists nd; split; [exact Hnd | intros c Hc; exact Hc].
  - (* Step_NodeSync *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq. rewrite H in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; intros c Hc; exact Hc].
    + rewrite update_node_neq by exact Hneq.
      exists nd; split; [exact Hnd | intros c Hc; exact Hc].
  - (* Step_NodeSyncDelta *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq. rewrite H in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; intros c Hc; exact Hc].
    + rewrite update_node_neq by exact Hneq.
      exists nd; split; [exact Hnd | intros c Hc; exact Hc].
  - (* Step_NodeReboot *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq. rewrite H in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; intros c Hc; exact Hc].
    + rewrite update_node_neq by exact Hneq.
      exists nd; split; [exact Hnd | intros c Hc; exact Hc].
  - (* Step_MergeRevocation *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq. rewrite H in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; intros c Hc; unfold gset_merge; apply in_app_iff; left; exact Hc].
    + rewrite update_node_neq by exact Hneq.
      exists nd; split; [exact Hnd | intros c Hc; exact Hc].
  - (* Step_ReceiveDirect *)
    destruct (nat_eq_dec nid nid0) as [-> | Hneq].
    + rewrite update_node_eq. rewrite H in Hnd. inversion Hnd; subst.
      eexists; split; [reflexivity | simpl; intros c Hc; exact Hc].
    + rewrite update_node_neq by exact Hneq.
      exists nd; split; [exact Hnd | intros c Hc; exact Hc].
Qed.

Theorem node_rev_set_monotone :
  forall commit_fn st st' nid nd,
    Steps commit_fn st st' ->
    st.(nodes) nid = Some nd ->
    exists nd',
      st'.(nodes) nid = Some nd' /\
      forall c, In c nd.(nd_rev_set) -> In c nd'.(nd_rev_set).
Proof.
  intros commit_fn st st' nid nd Hsteps Hnd.
  induction Hsteps.
  - exists nd; split; [exact Hnd | intros c Hc; exact Hc].
  - destruct (IHHsteps Hnd) as [nd2 [Hnd2 Hsub12]].
    destruct (node_rev_set_monotone_step commit_fn st2 st3 nid nd2 H Hnd2) as [nd3 [Hnd3 Hsub23]].
    exists nd3; split; [exact Hnd3 | intros c Hc; exact (Hsub23 c (Hsub12 c Hc))].
Qed.

Theorem clock_monotone_step :
  forall commit_fn st st', Step commit_fn st st' -> st.(sys_time) <= st'.(sys_time).
Proof.
  intros commit_fn st st' Hstep.
  destruct Hstep; simpl; try apply nat_le_refl.
  apply le_S. apply nat_le_refl.
Qed.

Theorem clock_monotone :
  forall commit_fn st st', Steps commit_fn st st' -> st.(sys_time) <= st'.(sys_time).
Proof.
  intros commit_fn st st' Hsteps.
  induction Hsteps.
  - apply nat_le_refl.
  - exact (nat_le_trans _ _ _ IHHsteps (clock_monotone_step commit_fn _ _ H)).
Qed.

(** Genuine reachability induction over [TransitMode] = [DirectP2P | BlindRelay | CentralCoord]:
    1. Every delivered packet on any node in any [Reachable] state has
       [dp_mode = DirectP2P \/ dp_mode = BlindRelay] (equivalently
       [dp_mode <> CentralCoord]);
    2. Every in-flight packet in [net_data] has [dp_mode <> CentralCoord];
    3. Every [Step] modifying [net_data], [net_relay], or any node's
       [nd_delivered] leaves [server] completely untouched. *)
Theorem no_central_data_transit :
  forall commit_fn,
    (forall st nid nd pkt,
       Reachable commit_fn st ->
       st.(nodes) nid = Some nd ->
       In pkt nd.(nd_delivered) ->
       (pkt.(dp_mode) = DirectP2P \/ pkt.(dp_mode) = BlindRelay) /\
       pkt.(dp_mode) <> CentralCoord) /\
    (forall st pkt,
       Reachable commit_fn st ->
       In pkt st.(net_data) ->
       (pkt.(dp_mode) = DirectP2P \/ pkt.(dp_mode) = BlindRelay) /\
       pkt.(dp_mode) <> CentralCoord) /\
    (forall st st',
       Step commit_fn st st' ->
       (st'.(net_data) <> st.(net_data) \/
        st'.(net_relay) <> st.(net_relay) \/
        exists nid nd nd',
          st.(nodes) nid = Some nd /\
          st'.(nodes) nid = Some nd' /\
          nd'.(nd_delivered) <> nd.(nd_delivered)) ->
       st'.(server) = st.(server)).
Proof.
  intro commit_fn.
  split; [| split].
  - intros st nid nd pkt Hreach Hnd Hpkt.
    pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
    destruct (inv_nodes _ _ Hinv nid nd Hnd) as [_ [_ [_ Hdel]]].
    destruct (Hdel pkt Hpkt) as [Hmode _].
    split; [exact Hmode | exact (mode_disj_neq_central _ Hmode)].
  - intros st pkt Hreach Hpkt.
    pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
    pose proof (proj1 (Forall_forall _ _) (inv_net_data_no_central _ _ Hinv) pkt Hpkt) as Hmode.
    split; [exact Hmode | exact (mode_disj_neq_central _ Hmode)].
  - intros st st' Hstep Hdata.
    destruct Hstep; simpl in *; try reflexivity;
      exfalso;
      destruct Hdata as [Hnet | [Hrel | [nid0 [nd0 [nd0' [Hnd0 [Hnd0' Hneq]]]]]]];
      try (apply Hnet; reflexivity);
      try (apply Hrel; reflexivity).
    + (* Step_EnrollNode *)
      destruct (nat_eq_dec nid0 nid) as [-> | Hne].
      * rewrite H in Hnd0. discriminate.
      * rewrite update_node_neq in Hnd0' by exact Hne.
        rewrite Hnd0 in Hnd0'. inversion Hnd0'; subst.
        exact (Hneq eq_refl).
    + (* Step_AllocateClientIP *)
      rewrite Hnd0 in Hnd0'. inversion Hnd0'; subst. exact (Hneq eq_refl).
    + (* Step_ReleaseClientIP *)
      rewrite Hnd0 in Hnd0'. inversion Hnd0'; subst. exact (Hneq eq_refl).
    + (* Step_UpdateUnderlay *)
      rewrite Hnd0 in Hnd0'. inversion Hnd0'; subst. exact (Hneq eq_refl).
    + (* Step_RevokeNode *)
      rewrite Hnd0 in Hnd0'. inversion Hnd0'; subst. exact (Hneq eq_refl).
    + (* Step_KeyRotate *)
      destruct (nat_eq_dec nid0 nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd0'. inversion Hnd0'; subst.
        rewrite H0 in Hnd0. inversion Hnd0; subst.
        exact (Hneq eq_refl).
      * rewrite update_node_neq in Hnd0' by exact Hne.
        rewrite Hnd0 in Hnd0'. inversion Hnd0'; subst.
        exact (Hneq eq_refl).
    + (* Step_SetMLKEMCommitment *)
      rewrite Hnd0 in Hnd0'. inversion Hnd0'; subst. exact (Hneq eq_refl).
    + (* Step_RegisterMLKEMKey *)
      rewrite Hnd0 in Hnd0'. inversion Hnd0'; subst. exact (Hneq eq_refl).
    + (* Step_RefreshLease *)
      rewrite Hnd0 in Hnd0'. inversion Hnd0'; subst. exact (Hneq eq_refl).
Qed.

Theorem delivered_packet_source_authenticated :
  forall commit_fn st v nd pkt,
    Reachable commit_fn st ->
    st.(nodes) v = Some nd ->
    In pkt nd.(nd_delivered) ->
    exists kt sender_rec,
      In kt st.(server).(srv_history) /\
      WF_KeyTable commit_fn kt /\
      lookup_by_key kt pkt.(dp_sender_pk) = Some sender_rec /\
      lookup_by_ip kt pkt.(dp_src_ip) = Some sender_rec /\
      (forall r',
         In r' kt.(kt_entries) ->
         peer_owns_ip r' pkt.(dp_src_ip) ->
         r' = sender_rec).
Proof.
  intros commit_fn st v nd pkt Hreach Hnd Hpkt.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (inv_nodes _ _ Hinv v nd Hnd) as [_ [_ [_ Hdel]]].
  destruct (Hdel pkt Hpkt) as [_ [kt [sender_rec [Hkt [Hlu Hown]]]]].
  pose proof (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) kt Hkt) as Hwf.
  destruct (lookup_by_key_sound _ _ _ Hlu) as [Hin_s _].
  exists kt, sender_rec.
  split; [exact Hkt |].
  split; [exact Hwf |].
  split; [exact Hlu |].
  split; [exact (lookup_by_ip_complete commit_fn kt sender_rec pkt.(dp_src_ip) Hwf Hin_s Hown) |].
  intros r' Hr' Hown'.
  exact (proj1 (cryptokey_routing_unique_owner commit_fn kt r' sender_rec pkt.(dp_src_ip)
                  Hwf Hr' Hin_s Hown' Hown)).
Qed.

Theorem outsider_cannot_deliver :
  forall commit_fn st v nd pkt,
    Reachable commit_fn st ->
    st.(nodes) v = Some nd ->
    ~ In pkt.(dp_sender_pk) st.(server).(srv_ever_keys) ->
    ~ In pkt nd.(nd_delivered).
Proof.
  intros commit_fn st v nd pkt Hreach Hnd Hout Hdel_in.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (inv_nodes _ _ Hinv v nd Hnd) as [_ [_ [_ Hdel]]].
  destruct (Hdel pkt Hdel_in) as [_ [kt [sender_rec [Hkt [Hlu _]]]]].
  destruct (lookup_by_key_sound _ _ _ Hlu) as [Hin_s Hpk_eq].
  pose proof (proj1 (Forall_forall _ _) (inv_history_keys_ever _ _ Hinv) kt Hkt) as Hkt_keys.
  pose proof (proj1 (Forall_forall _ _) Hkt_keys sender_rec Hin_s) as Hin_ev.
  simpl in Hin_ev.
  rewrite Hpk_eq in Hin_ev.
  exact (Hout Hin_ev).
Qed.

Theorem no_central_data_termination :
  forall commit_fn,
    (forall st st',
       Step commit_fn st st' ->
       (st'.(net_data) <> st.(net_data) \/
        st'.(net_relay) <> st.(net_relay) \/
        exists nid nd nd',
          st.(nodes) nid = Some nd /\
          st'.(nodes) nid = Some nd' /\
          nd'.(nd_delivered) <> nd.(nd_delivered)) ->
       st'.(server) = st.(server) /\
       st'.(server).(srv_epoch) = st.(server).(srv_epoch) /\
       st'.(server).(srv_table) = st.(server).(srv_table) /\
       st'.(server).(srv_revoked) = st.(server).(srv_revoked) /\
       st'.(server).(srv_ever_keys) = st.(server).(srv_ever_keys) /\
       st'.(server).(srv_history) = st.(server).(srv_history)) /\
    (forall st pkt,
       Reachable commit_fn st ->
       In pkt st.(net_relay) ->
       pkt.(dp_mode) = BlindRelay) /\
    (forall st v nd pkt,
       Reachable commit_fn st ->
       st.(nodes) v = Some nd ->
       ~ In pkt.(dp_sender_pk) st.(server).(srv_ever_keys) ->
       ~ In pkt nd.(nd_delivered)).
Proof.
  intro commit_fn.
  split; [| split].
  - intros st st' Hstep Hdata.
    pose proof (proj2 (proj2 (no_central_data_transit commit_fn)) st st' Hstep Hdata) as Hsrv.
    rewrite Hsrv. repeat split.
  - intros st pkt Hreach Hrel.
    pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
    exact (proj1 (Forall_forall _ _) (inv_net_relay_mode _ _ Hinv) pkt Hrel).
  - exact (outsider_cannot_deliver commit_fn).
Qed.

Theorem revocation_enforced_after_sync :
  forall commit_fn st pk e_rev t_rev,
    Reachable commit_fn st ->
    In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
    (forall kt,
       In kt st.(server).(srv_history) ->
       e_rev <= kt.(kt_epoch) ->
       lookup_by_key kt pk = None) /\
    (forall v nd,
       st.(nodes) v = Some nd ->
       e_rev <= nd.(nd_max_epoch) ->
       (forall st' nd' pkt,
          Step commit_fn st st' ->
          st'.(nodes) v = Some nd' ->
          pkt.(dp_sender_pk) = pk ->
          In pkt nd'.(nd_delivered) ->
          In pkt nd.(nd_delivered)) /\
       (forall local_kt dst_ip peer_rec,
          nd.(nd_local_table) = Some local_kt ->
          lookup_by_ip local_kt dst_ip = Some peer_rec ->
          peer_rec.(pr_pubkey) <> pk)).
Proof.
  intros commit_fn st pk e_rev t_rev Hreach Hrev.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  assert (Hpart_a :
    forall kt,
      In kt st.(server).(srv_history) ->
      e_rev <= kt.(kt_epoch) ->
      lookup_by_key kt pk = None).
  {
    intros kt Hkt Hep.
    exact (inv_revoked_enforced _ _ Hinv pk e_rev t_rev kt Hrev Hkt Hep).
  }
  split; [exact Hpart_a |].
  intros v nd Hnd Hsynced.
  destruct (inv_nodes _ _ Hinv v nd Hnd) as [_ [Htab _]].
  assert (Hnone : forall local_kt, nd.(nd_local_table) = Some local_kt -> lookup_by_key local_kt pk = None).
  {
    intros local_kt Hkt.
    destruct (Htab local_kt Hkt) as [Hlt_hist Hlt_ep].
    apply Hpart_a; [exact Hlt_hist | rewrite Hlt_ep; exact Hsynced].
  }
  split.
  - intros st' nd' pkt Hstep Hnd' Hsender Hin'.
    destruct Hstep; simpl in *;
      try (rewrite Hnd in Hnd'; inversion Hnd'; subst; exact Hin').
    + (* Step_EnrollNode *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite H in Hnd. discriminate.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_KeyRotate *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H0 in Hnd. inversion Hnd; subst. exact Hin'.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_NodeSync *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst. exact Hin'.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_NodeSyncDelta *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst. exact Hin'.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_NodeReboot *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        simpl in Hin'. contradiction.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_MergeRevocation *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst. exact Hin'.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_ReceiveDirect *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst.
        destruct Hin' as [<- | Hin_old].
        -- exfalso.
           pose proof (Hnone local_kt H0) as Hnone_k.
           rewrite Hnone_k in H5. discriminate.
        -- exact Hin_old.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
  - intros local_kt dst_ip peer_rec Hkt Hlu.
    destruct (lookup_by_ip_sound _ _ _ Hlu) as [Hpeer_in _].
    exact (proj1 (lookup_by_key_none_iff _ _) (Hnone local_kt Hkt) peer_rec Hpeer_in).
Qed.

Theorem bounded_revocation_under_partition :
  forall commit_fn st pk e_rev t_rev,
    Reachable commit_fn st ->
    In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
    t_rev + LEASE_TTL < st.(sys_time) ->
    forall v nd,
      st.(nodes) v = Some nd ->
      (forall local_kt,
         nd.(nd_local_table) = Some local_kt ->
         (e_rev <= nd.(nd_max_epoch) /\
          lookup_by_key local_kt pk = None) \/
         (nd.(nd_max_epoch) < e_rev /\
          local_kt.(kt_expires_at) <= t_rev + LEASE_TTL /\
          local_kt.(kt_expires_at) < st.(sys_time))) /\
      (forall st' nd' pkt,
         Step commit_fn st st' ->
         st'.(nodes) v = Some nd' ->
         pkt.(dp_sender_pk) = pk ->
         In pkt nd'.(nd_delivered) ->
         In pkt nd.(nd_delivered)) /\
      (forall local_kt,
         nd.(nd_local_table) = Some local_kt ->
         lease_valid st.(sys_time) local_kt ->
         lookup_by_key local_kt pk = None /\
         forall dst_ip peer_rec,
           lookup_by_ip local_kt dst_ip = Some peer_rec ->
           peer_rec.(pr_pubkey) <> pk).
Proof.
  intros commit_fn st pk e_rev t_rev Hreach Hrev Hpast v nd Hnd.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (inv_nodes _ _ Hinv v nd Hnd) as [_ [Htab _]].
  assert (Hdich :
    forall local_kt,
      nd.(nd_local_table) = Some local_kt ->
      (e_rev <= nd.(nd_max_epoch) /\
       lookup_by_key local_kt pk = None) \/
      (nd.(nd_max_epoch) < e_rev /\
       local_kt.(kt_expires_at) <= t_rev + LEASE_TTL /\
       local_kt.(kt_expires_at) < st.(sys_time))).
  {
    intros local_kt Hkt.
    destruct (Htab local_kt Hkt) as [Hlt_hist Hlt_ep].
    destruct (nat_le_lt_dec e_rev nd.(nd_max_epoch)) as [Hge | Hlt].
    - left. split; [exact Hge |].
      apply (inv_revoked_enforced _ _ Hinv pk e_rev t_rev local_kt Hrev Hlt_hist).
      rewrite Hlt_ep. exact Hge.
    - right.
      assert (Hexp_le : local_kt.(kt_expires_at) <= t_rev + LEASE_TTL).
      {
        apply (inv_revoked_pre_expiry _ _ Hinv pk e_rev t_rev local_kt Hrev Hlt_hist).
        rewrite Hlt_ep. exact Hlt.
      }
      split; [exact Hlt |].
      split; [exact Hexp_le |].
      exact (nat_le_lt_trans _ _ _ Hexp_le Hpast).
  }
  assert (Hunexp_none :
    forall local_kt,
      nd.(nd_local_table) = Some local_kt ->
      lease_valid st.(sys_time) local_kt ->
      lookup_by_key local_kt pk = None).
  {
    intros local_kt Hkt [_ Hvalid].
    destruct (Hdich local_kt Hkt) as [[_ Hnone] | [_ [_ Hexp_lt]]].
    - exact Hnone.
    - exfalso. exact (nat_lt_not_le _ _ Hexp_lt Hvalid).
  }
  split; [exact Hdich |].
  split.
  - intros st' nd' pkt Hstep Hnd' Hsender Hin'.
    destruct Hstep; simpl in *;
      try (rewrite Hnd in Hnd'; inversion Hnd'; subst; exact Hin').
    + (* Step_EnrollNode *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite H in Hnd. discriminate.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_KeyRotate *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H0 in Hnd. inversion Hnd; subst. exact Hin'.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_NodeSync *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst. exact Hin'.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_NodeSyncDelta *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst. exact Hin'.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_NodeReboot *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        simpl in Hin'. contradiction.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_MergeRevocation *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst. exact Hin'.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
    + (* Step_ReceiveDirect *)
      destruct (nat_eq_dec v nid) as [-> | Hne].
      * rewrite update_node_eq in Hnd'. inversion Hnd'; subst.
        rewrite H in Hnd. inversion Hnd; subst.
        destruct Hin' as [<- | Hin_old].
        -- exfalso.
           pose proof (Hunexp_none local_kt H0 H2) as Hnone.
           rewrite Hnone in H5. discriminate.
        -- exact Hin_old.
      * rewrite update_node_neq in Hnd' by exact Hne.
        rewrite Hnd in Hnd'. inversion Hnd'; subst. exact Hin'.
  - intros local_kt Hkt Hvalid.
    pose proof (Hunexp_none local_kt Hkt Hvalid) as Hnone.
    split; [exact Hnone |].
    intros dst_ip peer_rec Hlu.
    destruct (lookup_by_ip_sound _ _ _ Hlu) as [Hpeer_in _].
    exact (proj1 (lookup_by_key_none_iff _ _) Hnone peer_rec Hpeer_in).
Qed.

Theorem direct_p2p_connectivity :
  forall commit_fn st u v nd_u nd_v rec_u rec_v ip_u ip_v payload,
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
    lease_valid st.(sys_time) st.(server).(srv_table) ->
    peer_owns_ip rec_u ip_u ->
    peer_owns_ip rec_v ip_v ->
    exists st1 st2 pkt nd_v',
      Step commit_fn st st1 /\
      Step commit_fn st1 st2 /\
      st1.(server) = st.(server) /\
      st2.(server) = st.(server) /\
      pkt.(dp_sender_pk) = nd_u.(nd_pubkey) /\
      pkt.(dp_receiver_pk) = nd_v.(nd_pubkey) /\
      pkt.(dp_src_ip) = ip_u /\
      pkt.(dp_dst_ip) = ip_v /\
      pkt.(dp_payload) = payload /\
      pkt.(dp_mode) = DirectP2P /\
      st2.(nodes) v = Some nd_v' /\
      In pkt nd_v'.(nd_delivered).
Proof.
  intros commit_fn st u v nd_u nd_v rec_u rec_v ip_u ip_v payload
    Hreach Hnd_u Hnd_v Hru_in Hru_id Hpku Hrv_in Hrv_id Hpkv
    Htab_u Htab_v Hlease Hown_u Hown_v.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (reachable_server_wf commit_fn st Hreach) as [Hwf _].
  pose proof (lookup_by_key_complete commit_fn _ rec_u Hwf Hru_in) as Hlu_u.
  pose proof (lookup_by_key_complete commit_fn _ rec_v Hwf Hrv_in) as Hlu_v.
  pose proof (lookup_by_ip_complete commit_fn _ rec_v ip_v Hwf Hrv_in Hown_v) as Hlu_ipv.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st u nd_u rec_u Hinv Hnd_u Hru_in) as Hnrev_uu.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st u nd_u rec_v Hinv Hnd_u Hrv_in) as Hnrev_uv.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st v nd_v rec_u Hinv Hnd_v Hru_in) as Hnrev_vu.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st v nd_v rec_v Hinv Hnd_v Hrv_in) as Hnrev_vv.
  set (pkt := {|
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
    net_data := pkt :: st.(net_data);
    net_relay := st.(net_relay);
  |}).
  set (nd_v' := {|
    nd_id := nd_v.(nd_id);
    nd_pubkey := nd_v.(nd_pubkey);
    nd_local_table := nd_v.(nd_local_table);
    nd_max_epoch := nd_v.(nd_max_epoch);
    nd_rev_set := nd_v.(nd_rev_set);
    nd_delivered := pkt :: nd_v.(nd_delivered);
  |}).
  set (st2 := {|
    sys_time := st1.(sys_time);
    server := st1.(server);
    nodes := update_node st1.(nodes) v nd_v';
    net_ctrl := st1.(net_ctrl);
    net_deltas := st1.(net_deltas);
    net_data := st1.(net_data);
    net_relay := st1.(net_relay);
  |}).
  exists st1, st2, pkt, nd_v'.
  repeat split.
  - eapply Step_SendDirect
      with (nid := u) (nd := nd_u) (local_kt := st.(server).(srv_table))
           (self_rec := rec_u) (peer_rec := rec_v).
    + exact Hnd_u.
    + exact Htab_u.
    + exact Hlease.
    + rewrite Hpku. exact Hlu_u.
    + exact Hown_u.
    + exact Hlu_ipv.
    + exact Hnrev_uv.
    + rewrite Hpku. exact Hnrev_uu.
  - eapply Step_ReceiveDirect
      with (nid := v) (nd := nd_v) (local_kt := st.(server).(srv_table))
           (pkt := pkt) (sender_rec := rec_u) (self_rec := rec_v).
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
  - simpl. symmetry; exact Hpkv.
  - simpl. rewrite update_node_eq. reflexivity.
  - simpl. left; reflexivity.
Qed.

Theorem relayed_p2p_connectivity :
  forall commit_fn st u v nd_u nd_v rec_u rec_v ip_u ip_v payload,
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
    lease_valid st.(sys_time) st.(server).(srv_table) ->
    peer_owns_ip rec_u ip_u ->
    peer_owns_ip rec_v ip_v ->
    exists st1 st2 st3 pkt nd_v',
      Step commit_fn st st1 /\
      Step commit_fn st1 st2 /\
      Step commit_fn st2 st3 /\
      st1.(server) = st.(server) /\
      st2.(server) = st.(server) /\
      st3.(server) = st.(server) /\
      pkt.(dp_sender_pk) = nd_u.(nd_pubkey) /\
      pkt.(dp_receiver_pk) = nd_v.(nd_pubkey) /\
      pkt.(dp_src_ip) = ip_u /\
      pkt.(dp_dst_ip) = ip_v /\
      pkt.(dp_payload) = payload /\
      pkt.(dp_mode) = BlindRelay /\
      st3.(nodes) v = Some nd_v' /\
      In pkt nd_v'.(nd_delivered).
Proof.
  intros commit_fn st u v nd_u nd_v rec_u rec_v ip_u ip_v payload
    Hreach Hnd_u Hnd_v Hru_in Hru_id Hpku Hrv_in Hrv_id Hpkv
    Htab_u Htab_v Hlease Hown_u Hown_v.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (reachable_server_wf commit_fn st Hreach) as [Hwf _].
  pose proof (lookup_by_key_complete commit_fn _ rec_u Hwf Hru_in) as Hlu_u.
  pose proof (lookup_by_key_complete commit_fn _ rec_v Hwf Hrv_in) as Hlu_v.
  pose proof (lookup_by_ip_complete commit_fn _ rec_v ip_v Hwf Hrv_in Hown_v) as Hlu_ipv.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st u nd_u rec_u Hinv Hnd_u Hru_in) as Hnrev_uu.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st u nd_u rec_v Hinv Hnd_u Hrv_in) as Hnrev_uv.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st v nd_v rec_u Hinv Hnd_v Hru_in) as Hnrev_vu.
  pose proof (SysInv_active_peer_not_gset_revoked commit_fn st v nd_v rec_v Hinv Hnd_v Hrv_in) as Hnrev_vv.
  set (pkt := {|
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
    net_relay := pkt :: st.(net_relay);
  |}).
  set (st2 := {|
    sys_time := st1.(sys_time);
    server := st1.(server);
    nodes := st1.(nodes);
    net_ctrl := st1.(net_ctrl);
    net_deltas := st1.(net_deltas);
    net_data := pkt :: st1.(net_data);
    net_relay := st1.(net_relay);
  |}).
  set (nd_v' := {|
    nd_id := nd_v.(nd_id);
    nd_pubkey := nd_v.(nd_pubkey);
    nd_local_table := nd_v.(nd_local_table);
    nd_max_epoch := nd_v.(nd_max_epoch);
    nd_rev_set := nd_v.(nd_rev_set);
    nd_delivered := pkt :: nd_v.(nd_delivered);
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
  exists st1, st2, st3, pkt, nd_v'.
  repeat split.
  - eapply Step_SendViaBlindRelay
      with (nid := u) (nd := nd_u) (local_kt := st.(server).(srv_table))
           (self_rec := rec_u) (peer_rec := rec_v).
    + exact Hnd_u.
    + exact Htab_u.
    + exact Hlease.
    + rewrite Hpku. exact Hlu_u.
    + exact Hown_u.
    + exact Hlu_ipv.
    + exact Hnrev_uv.
    + rewrite Hpku. exact Hnrev_uu.
  - eapply Step_BlindRelayForward with (pkt := pkt).
    + simpl. left; reflexivity.
    + reflexivity.
  - eapply Step_ReceiveDirect
      with (nid := v) (nd := nd_v) (local_kt := st.(server).(srv_table))
           (pkt := pkt) (sender_rec := rec_u) (self_rec := rec_v).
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
  - simpl. symmetry; exact Hpkv.
  - simpl. rewrite update_node_eq. reflexivity.
  - simpl. left; reflexivity.
Qed.

Theorem key_table_convergence_step :
  forall commit_fn st u nd,
    Reachable commit_fn st ->
    In {| cm_signed := true; cm_table := st.(server).(srv_table) |} st.(net_ctrl) ->
    st.(nodes) u = Some nd ->
    (nd.(nd_max_epoch) < st.(server).(srv_epoch) \/
     (nd.(nd_local_table) = None /\ nd.(nd_max_epoch) = st.(server).(srv_epoch))) ->
    lease_valid st.(sys_time) st.(server).(srv_table) ->
    exists st' nd',
      Step commit_fn st st' /\
      st'.(nodes) u = Some nd' /\
      nd'.(nd_local_table) = Some st.(server).(srv_table) /\
      nd'.(nd_max_epoch) = st.(server).(srv_epoch).
Proof.
  intros commit_fn st u nd Hreach Hcm Hnd Hcond Hlease.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  set (cm := {| cm_signed := true; cm_table := st.(server).(srv_table) |}).
  set (nd' := {|
    nd_id := nd.(nd_id);
    nd_pubkey := nd.(nd_pubkey);
    nd_local_table := Some cm.(cm_table);
    nd_max_epoch := cm.(cm_table).(kt_epoch);
    nd_rev_set := nd.(nd_rev_set);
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
    + simpl. rewrite (inv_srv_epoch _ _ Hinv). exact Hcond.
    + simpl. exact Hlease.
  - simpl. rewrite update_node_eq. reflexivity.
  - simpl. exact (inv_srv_epoch _ _ Hinv).
Qed.

Theorem lease_refresh_restores_sync :
  forall commit_fn st u nd,
    Reachable commit_fn st ->
    st.(nodes) u = Some nd ->
    exists st1 st2 nd',
      Step commit_fn st st1 /\
      Step commit_fn st1 st2 /\
      st2.(nodes) u = Some nd' /\
      nd'.(nd_local_table) = Some st2.(server).(srv_table) /\
      nd'.(nd_max_epoch) = st2.(server).(srv_epoch) /\
      lease_valid st2.(sys_time) st2.(server).(srv_table).
Proof.
  intros commit_fn st u nd Hreach Hnd.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (inv_nodes _ _ Hinv u nd Hnd) as [Hnd_le _].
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
  set (nd' := {|
    nd_id := nd.(nd_id);
    nd_pubkey := nd.(nd_pubkey);
    nd_local_table := Some new_table;
    nd_max_epoch := new_epoch;
    nd_rev_set := nd.(nd_rev_set);
    nd_delivered := nd.(nd_delivered);
  |}).
  set (st2 := {|
    sys_time := st1.(sys_time);
    server := st1.(server);
    nodes := update_node st1.(nodes) u nd';
    net_ctrl := st1.(net_ctrl);
    net_deltas := st1.(net_deltas);
    net_data := st1.(net_data);
    net_relay := st1.(net_relay);
  |}).
  exists st1, st2, nd'.
  repeat split.
  - apply Step_RefreshLease.
  - eapply Step_NodeSync with (nid := u) (nd := nd) (cm := cm).
    + exact Hnd.
    + simpl. left; reflexivity.
    + reflexivity.
    + left. simpl. unfold new_epoch. apply le_n_S. exact Hnd_le.
    + exact (lease_valid_fresh_window st.(sys_time)).
  - simpl. rewrite update_node_eq. reflexivity.
  - exact (proj1 (lease_valid_fresh_window st.(sys_time))).
  - exact (proj2 (lease_valid_fresh_window st.(sys_time))).
Qed.

(** ** Option A: In-Person ML-KEM-1024 Commitment & Registration Binding *)

Theorem mlkem_registration_preserves_commitment :
  forall commit_fn st,
    Reachable commit_fn st ->
    (forall kt r mk,
       In kt st.(server).(srv_history) ->
       In r kt.(kt_entries) ->
       r.(pr_mlkem_key) = Some mk ->
       r.(pr_mlkem_commit) = Some (commit_fn mk)) /\
    (forall nid nd kt r mk,
       st.(nodes) nid = Some nd ->
       nd.(nd_local_table) = Some kt ->
       In r kt.(kt_entries) ->
       r.(pr_mlkem_key) = Some mk ->
       r.(pr_mlkem_commit) = Some (commit_fn mk)).
Proof.
  intros commit_fn st Hreach.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  assert (Hhist :
    forall kt r mk,
      In kt st.(server).(srv_history) ->
      In r kt.(kt_entries) ->
      r.(pr_mlkem_key) = Some mk ->
      r.(pr_mlkem_commit) = Some (commit_fn mk)).
  {
    intros kt r mk Hkt Hr Hmk.
    pose proof (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) kt Hkt) as [Hpr _].
    pose proof (proj1 (Forall_forall _ _) Hpr r Hr) as Hrwf.
    exact (WF_PeerRecord_mlkem_commit commit_fn r mk Hrwf Hmk).
  }
  split; [exact Hhist |].
  intros nid nd kt r mk Hnd Hkt Hr Hmk.
  destruct (inv_nodes _ _ Hinv nid nd Hnd) as [_ [Htab _]].
  destruct (Htab kt Hkt) as [Hlt_hist _].
  exact (Hhist kt r mk Hlt_hist Hr Hmk).
Qed.

(** Both ML-KEM public keys AND ML-KEM commitments are globally unique across
    distinct peers in every authentic table and every synced node's table. *)
Theorem mlkem_keys_globally_unique :
  forall commit_fn st,
    Reachable commit_fn st ->
    (forall kt r1 r2 mk,
       In kt st.(server).(srv_history) ->
       In r1 kt.(kt_entries) ->
       In r2 kt.(kt_entries) ->
       r1.(pr_mlkem_key) = Some mk ->
       r2.(pr_mlkem_key) = Some mk ->
       r1 = r2) /\
    (forall nid nd kt r1 r2 mk,
       st.(nodes) nid = Some nd ->
       nd.(nd_local_table) = Some kt ->
       In r1 kt.(kt_entries) ->
       In r2 kt.(kt_entries) ->
       r1.(pr_mlkem_key) = Some mk ->
       r2.(pr_mlkem_key) = Some mk ->
       r1 = r2) /\
    (forall kt r1 r2 h,
       In kt st.(server).(srv_history) ->
       In r1 kt.(kt_entries) ->
       In r2 kt.(kt_entries) ->
       r1.(pr_mlkem_commit) = Some h ->
       r2.(pr_mlkem_commit) = Some h ->
       r1 = r2) /\
    (forall nid nd kt r1 r2 h,
       st.(nodes) nid = Some nd ->
       nd.(nd_local_table) = Some kt ->
       In r1 kt.(kt_entries) ->
       In r2 kt.(kt_entries) ->
       r1.(pr_mlkem_commit) = Some h ->
       r2.(pr_mlkem_commit) = Some h ->
       r1 = r2).
Proof.
  intros commit_fn st Hreach.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  assert (Hhist_mk :
    forall kt r1 r2 mk,
      In kt st.(server).(srv_history) ->
      In r1 kt.(kt_entries) ->
      In r2 kt.(kt_entries) ->
      r1.(pr_mlkem_key) = Some mk ->
      r2.(pr_mlkem_key) = Some mk ->
      r1 = r2).
  {
    intros kt r1 r2 mk Hkt Hr1 Hr2 Hmk1 Hmk2.
    pose proof (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) kt Hkt)
      as [_ [_ [_ [_ [_ [Hmlkem_u _]]]]]].
    exact (Hmlkem_u r1 r2 mk Hr1 Hr2 Hmk1 Hmk2).
  }
  assert (Hhist_cm :
    forall kt r1 r2 h,
      In kt st.(server).(srv_history) ->
      In r1 kt.(kt_entries) ->
      In r2 kt.(kt_entries) ->
      r1.(pr_mlkem_commit) = Some h ->
      r2.(pr_mlkem_commit) = Some h ->
      r1 = r2).
  {
    intros kt r1 r2 h Hkt Hr1 Hr2 Hcm1 Hcm2.
    pose proof (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) kt Hkt)
      as [_ [_ [_ [_ [_ [_ [Hcomm_u _]]]]]]].
    exact (Hcomm_u r1 r2 h Hr1 Hr2 Hcm1 Hcm2).
  }
  split; [exact Hhist_mk |].
  split.
  - intros nid nd kt r1 r2 mk Hnd Hkt Hr1 Hr2 Hmk1 Hmk2.
    destruct (inv_nodes _ _ Hinv nid nd Hnd) as [_ [Htab _]].
    destruct (Htab kt Hkt) as [Hlt_hist _].
    exact (Hhist_mk kt r1 r2 mk Hlt_hist Hr1 Hr2 Hmk1 Hmk2).
  - split; [exact Hhist_cm |].
    intros nid nd kt r1 r2 h Hnd Hkt Hr1 Hr2 Hcm1 Hcm2.
    destruct (inv_nodes _ _ Hinv nid nd Hnd) as [_ [Htab _]].
    destruct (Htab kt Hkt) as [Hlt_hist _].
    exact (Hhist_cm kt r1 r2 h Hlt_hist Hr1 Hr2 Hcm1 Hcm2).
Qed.

(** ** Signed Incremental KeyTableDelta Synchronization *)

Lemma srv_revoked_monotone_step :
  forall commit_fn st st' entry,
    Step commit_fn st st' ->
    In entry st.(server).(srv_revoked) ->
    In entry st'.(server).(srv_revoked).
Proof.
  intros commit_fn st st' entry Hstep Hrev.
  destruct Hstep; simpl; try exact Hrev; right; exact Hrev.
Qed.

Lemma srv_revoked_monotone :
  forall commit_fn st st' entry,
    Steps commit_fn st st' ->
    In entry st.(server).(srv_revoked) ->
    In entry st'.(server).(srv_revoked).
Proof.
  intros commit_fn st st' entry Hsteps Hrev.
  induction Hsteps.
  - exact Hrev.
  - exact (srv_revoked_monotone_step commit_fn st2 st3 entry H (IHHsteps Hrev)).
Qed.

Theorem delta_sync_preserves_authenticity_and_wf :
  forall commit_fn st,
    Reachable commit_fn st ->
    (forall u nd local_kt dm,
       st.(nodes) u = Some nd ->
       nd.(nd_local_table) = Some local_kt ->
       In dm st.(net_deltas) ->
       dm.(dm_signed) = true ->
       dm.(dm_delta).(kd_base_epoch) = nd.(nd_max_epoch) ->
       nd.(nd_max_epoch) < dm.(dm_delta).(kd_new_epoch) ->
       dm.(dm_delta).(kd_issued_at) < dm.(dm_delta).(kd_expires_at) ->
       st.(sys_time) <= dm.(dm_delta).(kd_expires_at) ->
       apply_delta local_kt dm.(dm_delta) = dm.(dm_target) ->
       exists st' nd',
         Step commit_fn st st' /\
         Reachable commit_fn st' /\
         st'.(nodes) u = Some nd' /\
         nd'.(nd_local_table) = Some (apply_delta local_kt dm.(dm_delta)) /\
         In (apply_delta local_kt dm.(dm_delta)) st'.(server).(srv_history) /\
         WF_KeyTable commit_fn (apply_delta local_kt dm.(dm_delta)) /\
         SortedByNodeId (apply_delta local_kt dm.(dm_delta)).(kt_entries) /\
         nd.(nd_max_epoch) < nd'.(nd_max_epoch)) /\
    (forall dm,
       In dm st.(net_deltas) ->
       dm.(dm_signed) = true ->
       In dm.(dm_target) st.(server).(srv_history) /\
       WF_KeyTable commit_fn dm.(dm_target)) /\
    (forall forged_delta forged_target st1 st2 v nd',
       ~ In forged_target st.(server).(srv_history) ->
       st1 = {|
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
       Steps commit_fn st1 st2 ->
       st2.(server).(srv_history) = st.(server).(srv_history) ->
       st2.(nodes) v = Some nd' ->
       nd'.(nd_local_table) <> Some forged_target).
Proof.
  intros commit_fn st Hreach.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  split; [| split].
  - intros u nd local_kt dm Hnd Hkt Hdm Hsig Hbase Hlt Hwin Hlease Happly.
    set (next_table := apply_delta local_kt dm.(dm_delta)).
    set (nd' := {|
      nd_id := nd.(nd_id);
      nd_pubkey := nd.(nd_pubkey);
      nd_local_table := Some next_table;
      nd_max_epoch := dm.(dm_delta).(kd_new_epoch);
      nd_rev_set := nd.(nd_rev_set);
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
    assert (Hstep : Step commit_fn st st').
    {
      eapply Step_NodeSyncDelta with (nid := u) (nd := nd) (local_kt := local_kt) (dm := dm);
        assumption.
    }
    assert (Hreach' : Reachable commit_fn st')
      by exact (Steps_Snoc commit_fn init_state st st' Hreach Hstep).
    assert (Hnd' : st'.(nodes) u = Some nd')
      by (simpl; rewrite update_node_eq; reflexivity).
    destruct (reachable_nodes_authentic_and_wf commit_fn st' u nd' next_table Hreach' Hnd' eq_refl)
      as [Hhist' Hwf'].
    assert (Hs' : SortedByNodeId next_table.(kt_entries))
      by (destruct Hwf' as [_ [Hs _]]; exact Hs).
    exists st', nd'.
    split; [exact Hstep |].
    split; [exact Hreach' |].
    split; [exact Hnd' |].
    split; [reflexivity |].
    split; [exact Hhist' |].
    split; [exact Hwf' |].
    split; [exact Hs' | exact Hlt].
  - intros dm Hdm Hsig.
    destruct (inv_signed_delta_in_history _ _ Hinv dm Hdm Hsig) as [_ [_ [Htarget _]]].
    split; [exact Htarget |].
    exact (proj1 (Forall_forall _ _) (inv_history_wf _ _ Hinv) _ Htarget).
  - intros forged_delta forged_target st1 st2 v nd' Hnot_in Hst1 Hsteps12 Hhist_eq Hnd' Heq_forged.
    assert (Hstep_forge : Step commit_fn st st1).
    { rewrite Hst1. apply Step_AdversaryForgeDelta. }
    assert (Hreach2 : Reachable commit_fn st2)
      by exact (Steps_trans commit_fn init_state st1 st2
                  (Steps_Snoc commit_fn init_state st st1 Hreach Hstep_forge) Hsteps12).
    destruct (reachable_nodes_authentic_and_wf commit_fn st2 v nd' forged_target Hreach2 Hnd' Heq_forged)
      as [Hin2 _].
    rewrite Hhist_eq in Hin2.
    exact (Hnot_in Hin2).
Qed.

Theorem delta_sync_enforces_revocation :
  forall commit_fn st pk e_rev t_rev u nd local_kt dm,
    Reachable commit_fn st ->
    In (pk, e_rev, t_rev) st.(server).(srv_revoked) ->
    st.(nodes) u = Some nd ->
    nd.(nd_local_table) = Some local_kt ->
    In dm st.(net_deltas) ->
    dm.(dm_signed) = true ->
    dm.(dm_delta).(kd_base_epoch) = nd.(nd_max_epoch) ->
    nd.(nd_max_epoch) < dm.(dm_delta).(kd_new_epoch) ->
    dm.(dm_delta).(kd_issued_at) < dm.(dm_delta).(kd_expires_at) ->
    st.(sys_time) <= dm.(dm_delta).(kd_expires_at) ->
    apply_delta local_kt dm.(dm_delta) = dm.(dm_target) ->
    e_rev <= dm.(dm_delta).(kd_new_epoch) ->
    lookup_by_key (apply_delta local_kt dm.(dm_delta)) pk = None /\
    exists st1 nd1,
      Step commit_fn st st1 /\
      st1.(nodes) u = Some nd1 /\
      nd1.(nd_local_table) = Some (apply_delta local_kt dm.(dm_delta)) /\
      nd1.(nd_max_epoch) = dm.(dm_delta).(kd_new_epoch) /\
      (forall st2 nd2,
         Steps commit_fn st1 st2 ->
         st2.(nodes) u = Some nd2 ->
         (forall kt2, nd2.(nd_local_table) = Some kt2 -> lookup_by_key kt2 pk = None) /\
         (forall st3 nd3 pkt,
            Step commit_fn st2 st3 ->
            st3.(nodes) u = Some nd3 ->
            pkt.(dp_sender_pk) = pk ->
            In pkt nd3.(nd_delivered) ->
            In pkt nd2.(nd_delivered)) /\
         (forall kt2 dst_ip peer_rec,
            nd2.(nd_local_table) = Some kt2 ->
            lookup_by_ip kt2 dst_ip = Some peer_rec ->
            peer_rec.(pr_pubkey) <> pk)).
Proof.
  intros commit_fn st pk e_rev t_rev u nd local_kt dm
    Hreach Hrev Hnd Hkt Hdm Hsig Hbase Hlt Hwin Hlease Happly Hrev_le.
  pose proof (SysInv_reachable commit_fn st Hreach) as Hinv.
  destruct (inv_signed_delta_in_history _ _ Hinv dm Hdm Hsig) as [_ [_ [Htarget _]]].
  assert (Hnext_hist : In (apply_delta local_kt dm.(dm_delta)) st.(server).(srv_history))
    by (rewrite Happly; exact Htarget).
  assert (Hnone : lookup_by_key (apply_delta local_kt dm.(dm_delta)) pk = None).
  {
    apply (inv_revoked_enforced _ _ Hinv pk e_rev t_rev _ Hrev Hnext_hist).
    simpl. exact Hrev_le.
  }
  split; [exact Hnone |].
  set (next_table := apply_delta local_kt dm.(dm_delta)).
  set (nd1 := {|
    nd_id := nd.(nd_id);
    nd_pubkey := nd.(nd_pubkey);
    nd_local_table := Some next_table;
    nd_max_epoch := dm.(dm_delta).(kd_new_epoch);
    nd_rev_set := nd.(nd_rev_set);
    nd_delivered := nd.(nd_delivered);
  |}).
  set (st1 := {|
    sys_time := st.(sys_time);
    server := st.(server);
    nodes := update_node st.(nodes) u nd1;
    net_ctrl := st.(net_ctrl);
    net_deltas := st.(net_deltas);
    net_data := st.(net_data);
    net_relay := st.(net_relay);
  |}).
  assert (Hstep1 : Step commit_fn st st1).
  {
    eapply Step_NodeSyncDelta with (nid := u) (nd := nd) (local_kt := local_kt) (dm := dm);
      assumption.
  }
  assert (Hnd1 : st1.(nodes) u = Some nd1)
    by (simpl; rewrite update_node_eq; reflexivity).
  exists st1, nd1.
  split; [exact Hstep1 |].
  split; [exact Hnd1 |].
  split; [reflexivity |].
  split; [reflexivity |].
  intros st2 nd2 Hsteps12 Hnd2.
  assert (Hreach1 : Reachable commit_fn st1)
    by exact (Steps_Snoc commit_fn init_state st st1 Hreach Hstep1).
  assert (Hreach2 : Reachable commit_fn st2)
    by exact (Steps_trans commit_fn init_state st1 st2 Hreach1 Hsteps12).
  assert (Hrev2 : In (pk, e_rev, t_rev) st2.(server).(srv_revoked)).
  {
    apply (srv_revoked_monotone commit_fn st1 st2 _ Hsteps12).
    exact (srv_revoked_monotone_step commit_fn st st1 _ Hstep1 Hrev).
  }
  destruct (node_epoch_monotone commit_fn st1 st2 u nd1 Hsteps12 Hnd1) as [nd2' [Hnd2' Hle12]].
  rewrite Hnd2 in Hnd2'. inversion Hnd2'; subst nd2'.
  assert (Hrev_le2 : e_rev <= nd2.(nd_max_epoch))
    by exact (nat_le_trans _ _ _ Hrev_le Hle12).
  pose proof (SysInv_reachable commit_fn st2 Hreach2) as Hinv2.
  destruct (inv_nodes _ _ Hinv2 u nd2 Hnd2) as [_ [Htab2 _]].
  destruct (revocation_enforced_after_sync commit_fn st2 pk e_rev t_rev Hreach2 Hrev2)
    as [Hpart_a Hpart_b].
  split.
  - intros kt2 Hkt2.
    destruct (Htab2 kt2 Hkt2) as [Hlt2_hist Hlt2_ep].
    apply Hpart_a; [exact Hlt2_hist | rewrite Hlt2_ep; exact Hrev_le2].
  - exact (Hpart_b u nd2 Hnd2 Hrev_le2).
Qed.

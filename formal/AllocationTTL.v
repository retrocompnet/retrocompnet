From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Import Types.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Client Overlay IP Allocation TTL State Machine *)

Definition ttl_buckets : list nat := [2; 7; 20; 54; 148; 365].

Definition max_bucket_idx : nat := 5.

Definition bucket_days (idx : nat) : nat :=
  nth idx ttl_buckets 365.

Definition period_healthy (pkt_count pings_ok pings_total : nat) : bool :=
  (1 <=? pkt_count) && (1 <=? pings_total) && (pings_total <=? 2 * pings_ok).

Definition ttl_step (idx : nat) (healthy : bool) : option nat :=
  if healthy then
    Some (Nat.min (S idx) max_bucket_idx)
  else
    match idx with
    | 0 => None
    | S idx' => Some idx'
    end.

Fixpoint ttl_decay_steps (steps idx : nat) : option nat :=
  match steps with
  | 0 => Some idx
  | S steps' =>
      match ttl_step idx false with
      | None => None
      | Some idx' => ttl_decay_steps steps' idx'
      end
  end.

Fixpoint ttl_reclamation_days (idx : nat) : nat :=
  match idx with
  | 0 => bucket_days 0
  | S idx' => bucket_days (S idx') + ttl_reclamation_days idx'
  end.

(** ** Helper for Bounded Case Analysis on Bucket Indices [0..5] *)

Local Ltac destruct_idx idx H :=
  destruct idx as [| [| [| [| [| [| idx]]]]]];
  [| | | | | | exfalso;
    repeat (apply le_S_n in H); inversion H].

(** ** Main Allocation TTL Theorems *)

Theorem bucket_days_bounds :
  forall idx, idx <= max_bucket_idx -> 2 <= bucket_days idx <= 365.
Proof.
  intros idx H.
  unfold max_bucket_idx in H.
  destruct_idx idx H; split; apply nat_leb_le; reflexivity.
Qed.

Theorem bucket_days_strictly_increasing :
  forall i j, i < j -> j <= max_bucket_idx -> bucket_days i < bucket_days j.
Proof.
  intros i j Hij Hj.
  unfold max_bucket_idx, lt in *.
  destruct_idx j Hj;
  try (exfalso; inversion Hij; fail);
  destruct_idx i Hij;
  try (exfalso; apply (proj2 (nat_leb_le _ _)) in Hij; discriminate);
  apply nat_leb_le; reflexivity.
Qed.

Theorem ttl_step_preserves_bounds :
  forall idx healthy idx',
    idx <= max_bucket_idx ->
    ttl_step idx healthy = Some idx' ->
    idx' <= max_bucket_idx.
Proof.
  intros idx healthy idx' Hle Hstep.
  unfold max_bucket_idx in *.
  destruct healthy; destruct_idx idx Hle; simpl in Hstep;
    inversion Hstep; subst; apply nat_leb_le; reflexivity.
Qed.

Theorem ttl_healthy_monotone :
  forall idx idx',
    idx <= max_bucket_idx ->
    ttl_step idx true = Some idx' ->
    idx <= idx' /\ bucket_days idx <= bucket_days idx'.
Proof.
  intros idx idx' Hle Hstep.
  unfold max_bucket_idx in Hle.
  destruct_idx idx Hle; simpl in Hstep; inversion Hstep; subst;
    split; apply nat_leb_le; reflexivity.
Qed.

Theorem ttl_healthy_saturates_at_365 :
  ttl_step max_bucket_idx true = Some max_bucket_idx /\
  bucket_days max_bucket_idx = 365.
Proof.
  split; reflexivity.
Qed.

Theorem ttl_unhealthy_dealloc_bound :
  forall idx,
    idx <= max_bucket_idx ->
    ttl_decay_steps (S idx) idx = None /\ S idx <= 6.
Proof.
  intros idx Hle.
  unfold max_bucket_idx in Hle.
  destruct_idx idx Hle; (split; [reflexivity | apply nat_leb_le; reflexivity]).
Qed.

Theorem ttl_max_reclamation_days :
  ttl_reclamation_days 5 = 596.
Proof.
  reflexivity.
Qed.

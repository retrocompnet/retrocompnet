From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Import Types.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * A/B Rootfs Automated Upgrades & Crash-Safe Persisted [/data] + OverlayFS

    This module formalizes two hardware-resilience subsystems of RCN endpoints
    using strictly Rocq 9.3.0's [Corelib] with zero axioms and zero admitted
    proofs:

    1. **A/B Rootfs OTA & Exact [raspi-alpine] U-Boot [uboot.dat] State Machine:**
       Models the 1024-byte CRC32-protected [uboot.dat] boot state and exact
       [boot.cmd] fallback logic ([BOOT_LIMIT := 2], CRC32 failure fallback to
       [SlotA] with counter [0 -> 1], inactive-only flashing, mid-flash and
       mid-switch power-cut faults, and healthy-only [AB_ConfirmBoot]).
       Proves:
       - [ab_flash_preserves_active_slot]
       - [ab_at_least_one_good_slot_invariant]
       - [ab_bad_ota_rolls_back_in_two_boots]
       - [ab_bad_ota_rolls_back_from_a_to_b]
       - [ab_corrupt_uboot_dat_recovers_to_slot_a]
       - [ab_corrupt_uboot_dat_recovers_to_slot_b_in_three_boots]

    2. **Crash-Safe Persisted [/data] + OverlayFS Power-Pull Model:**
       Models the immutable read-only lowerdir rootfs ([fs_lower_ro]),
       persisted [/data] ext4 ([data=journal,commit=1], [fs_upper_data]),
       SQLite [journal_mode=DELETE] + [synchronous=FULL] rollback journal
       ([fs_db_committed], [fs_db_journal]), and volatile [tmpfs] [/var/log]
       & [/run] ([fs_tmpfs]).
       Proves:
       - [power_pull_preserves_ro_rootfs]
       - [power_pull_preserves_committed_db_and_rolls_back_in_flight]
       - [committed_tx_durable_across_power_pull]
       - [overlay_upgrade_visible_when_unshadowed]
       - [overlay_persisted_data_survives_upgrade] *)

(** ** Part 1: A/B Rootfs OTA & U-Boot [uboot.dat] State Machine *)

Inductive Slot : Type :=
| SlotA
| SlotB.

Definition other_slot (s : Slot) : Slot :=
  match s with
  | SlotA => SlotB
  | SlotB => SlotA
  end.

Lemma other_slot_involutive : forall s, other_slot (other_slot s) = s.
Proof.
  destruct s; reflexivity.
Qed.

Lemma other_slot_neq : forall s, other_slot s <> s.
Proof.
  destruct s; discriminate.
Qed.

Inductive SlotState : Type :=
| SlotGood
| SlotBad
| SlotPartialFlash.

(** Models the 1024-byte [uboot.dat] record protected by CRC32 over bytes
    [0x000..0x3FB]: either a CRC-valid [(counter, active)] pair or a
    CRC-corrupted record ([UDCorrupt]). *)
Inductive UbootDat : Type :=
| UDValid (counter : nat) (active : Slot)
| UDCorrupt.

(** Exact [raspi-alpine/builder] [boot.cmd] retry threshold. *)
Definition BOOT_LIMIT : nat := 2.

Record ABState := {
  ab_slot_a : SlotState;
  ab_slot_b : SlotState;
  ab_uboot : UbootDat;
  ab_running : Slot;
  ab_booted_ok : bool;
}.

Definition slot_of (st : ABState) (s : Slot) : SlotState :=
  match s with
  | SlotA => st.(ab_slot_a)
  | SlotB => st.(ab_slot_b)
  end.

Definition set_slot (st : ABState) (s : Slot) (v : SlotState) : ABState :=
  match s with
  | SlotA =>
      {| ab_slot_a := v;
         ab_slot_b := st.(ab_slot_b);
         ab_uboot := st.(ab_uboot);
         ab_running := st.(ab_running);
         ab_booted_ok := st.(ab_booted_ok) |}
  | SlotB =>
      {| ab_slot_a := st.(ab_slot_a);
         ab_slot_b := v;
         ab_uboot := st.(ab_uboot);
         ab_running := st.(ab_running);
         ab_booted_ok := st.(ab_booted_ok) |}
  end.

Lemma slot_of_set_slot_same :
  forall st s v, slot_of (set_slot st s v) s = v.
Proof.
  intros st [] v; reflexivity.
Qed.

Lemma slot_of_set_slot_other :
  forall st s v, slot_of (set_slot st (other_slot s) v) s = slot_of st s.
Proof.
  intros st [] v; reflexivity.
Qed.

Lemma ab_running_set_slot :
  forall st s v, (set_slot st s v).(ab_running) = st.(ab_running).
Proof.
  intros st [] v; reflexivity.
Qed.

(** Exact U-Boot [boot.cmd] slot-selection and counter-update function:
    - On CRC32 failure ([UDCorrupt]), fall back to [SlotA] with counter [0 -> 1].
    - On valid [UDValid c s], if [BOOT_LIMIT <=? c] then switch to
      [other_slot s] and reset counter to [0]; otherwise boot [s] and
      increment counter to [S c]. *)
Definition uboot_select (ud : UbootDat) : (Slot * UbootDat) :=
  match ud with
  | UDCorrupt => (SlotA, UDValid 1 SlotA)
  | UDValid c s =>
      if BOOT_LIMIT <=? c then
        (other_slot s, UDValid 0 (other_slot s))
      else
        (s, UDValid (S c) s)
  end.

Definition ab_reboot (st : ABState) : ABState :=
  let '(next_slot, next_ud) := uboot_select st.(ab_uboot) in
  {| ab_slot_a := st.(ab_slot_a);
     ab_slot_b := st.(ab_slot_b);
     ab_uboot := next_ud;
     ab_running := next_slot;
     ab_booted_ok :=
       match slot_of st next_slot with
       | SlotGood => true
       | _ => false
       end |}.

Definition ab_set_uboot (st : ABState) (ud : UbootDat) : ABState :=
  {| ab_slot_a := st.(ab_slot_a);
     ab_slot_b := st.(ab_slot_b);
     ab_uboot := ud;
     ab_running := st.(ab_running);
     ab_booted_ok := st.(ab_booted_ok) |}.

(** Small-step operational semantics of the A/B OTA and U-Boot state machine.
    Flashing and slot switching only execute when the currently running slot
    booted cleanly ([st.(ab_booted_ok) = true]), and flashing ONLY ever writes
    to [other_slot st.(ab_running)]. *)
Inductive ABStep : ABState -> ABState -> Prop :=
| AB_FlashInactiveComplete : forall st sig_verified verified_img,
    st.(ab_booted_ok) = true ->
    sig_verified = true ->
    ABStep st (set_slot st (other_slot st.(ab_running)) verified_img)
| AB_FlashInactivePowerCut : forall st,
    st.(ab_booted_ok) = true ->
    ABStep st (set_slot st (other_slot st.(ab_running)) SlotPartialFlash)
| AB_SwitchSlotClean : forall st sig_verified,
    st.(ab_booted_ok) = true ->
    sig_verified = true ->
    slot_of st (other_slot st.(ab_running)) <> SlotPartialFlash ->
    ABStep st (ab_set_uboot st (UDValid 0 (other_slot st.(ab_running))))
| AB_SwitchSlotPowerCut : forall st,
    ABStep st (ab_set_uboot st UDCorrupt)
| AB_Reboot : forall st,
    ABStep st (ab_reboot st)
| AB_ConfirmBoot : forall st,
    st.(ab_booted_ok) = true ->
    ABStep st (ab_set_uboot st (UDValid 0 st.(ab_running))).

Inductive ABSteps : ABState -> ABState -> Prop :=
| ABSteps_Refl : forall st, ABSteps st st
| ABSteps_Snoc : forall st1 st2 st3,
    ABSteps st1 st2 ->
    ABStep st2 st3 ->
    ABSteps st1 st3.

(** Flashing transitions (clean flash or mid-flash power cut). *)
Inductive ABFlashStep : ABState -> ABState -> Prop :=
| ABFlash_Complete : forall st sig_verified verified_img,
    st.(ab_booted_ok) = true ->
    sig_verified = true ->
    ABFlashStep st (set_slot st (other_slot st.(ab_running)) verified_img)
| ABFlash_PowerCut : forall st,
    st.(ab_booted_ok) = true ->
    ABFlashStep st (set_slot st (other_slot st.(ab_running)) SlotPartialFlash).

(** Theorem 1: Both [AB_FlashInactiveComplete] and [AB_FlashInactivePowerCut]
    are valid [ABStep] transitions that NEVER modify or corrupt the currently
    running slot. *)
Theorem ab_flash_preserves_active_slot :
  forall st st',
    ABFlashStep st st' ->
    ABStep st st' /\
    st'.(ab_running) = st.(ab_running) /\
    slot_of st' st.(ab_running) = slot_of st st.(ab_running).
Proof.
  intros st st' Hflash.
  destruct Hflash as [st sig_verified verified_img Hboot Hsig | st Hboot].
  - repeat split.
    + eapply AB_FlashInactiveComplete; [exact Hboot | exact Hsig].
    + apply ab_running_set_slot.
    + apply slot_of_set_slot_other.
  - repeat split.
    + apply AB_FlashInactivePowerCut; exact Hboot.
    + apply ab_running_set_slot.
    + apply slot_of_set_slot_other.
Qed.

(** Inductive safety invariant for A/B rootfs transitions:
    1. At least one of [SlotA] or [SlotB] is [SlotGood];
    2. Whenever [ab_booted_ok = true], the currently running slot is [SlotGood]. *)
Definition ABInv (st : ABState) : Prop :=
  (st.(ab_slot_a) = SlotGood \/ st.(ab_slot_b) = SlotGood) /\
  (st.(ab_booted_ok) = true -> slot_of st st.(ab_running) = SlotGood).

Lemma ABInv_from_good_running :
  forall st,
    slot_of st st.(ab_running) = SlotGood ->
    ABInv st.
Proof.
  intros st Hgood.
  split.
  - unfold slot_of in Hgood.
    destruct (st.(ab_running)); [left | right]; exact Hgood.
  - intros _. exact Hgood.
Qed.

Lemma ABInv_step :
  forall st st',
    ABInv st ->
    ABStep st st' ->
    ABInv st'.
Proof.
  intros st st' [Hone Hrun_good] Hstep.
  destruct Hstep as
      [ st sig_verified verified_img Hboot Hsig
      | st Hboot
      | st sig_verified Hboot Hsig Hnot_partial
      | st
      | st
      | st Hboot ].
  - (* AB_FlashInactiveComplete *)
    specialize (Hrun_good Hboot).
    split.
    + unfold slot_of in Hrun_good.
      destruct (st.(ab_running)) eqn:Hrun; simpl in *.
      * left. exact Hrun_good.
      * right. exact Hrun_good.
    + intros _.
      rewrite ab_running_set_slot.
      rewrite slot_of_set_slot_other. exact Hrun_good.
  - (* AB_FlashInactivePowerCut *)
    specialize (Hrun_good Hboot).
    split.
    + unfold slot_of in Hrun_good.
      destruct (st.(ab_running)) eqn:Hrun; simpl in *.
      * left. exact Hrun_good.
      * right. exact Hrun_good.
    + intros _.
      rewrite ab_running_set_slot.
      rewrite slot_of_set_slot_other. exact Hrun_good.
  - (* AB_SwitchSlotClean *)
    split; simpl; [exact Hone | exact Hrun_good].
  - (* AB_SwitchSlotPowerCut *)
    split; simpl; [exact Hone | exact Hrun_good].
  - (* AB_Reboot *)
    unfold ab_reboot.
    destruct (uboot_select st.(ab_uboot)) as [next_slot next_ud].
    split; simpl.
    + exact Hone.
    + intro Hboot_ok.
      destruct next_slot; simpl in *;
        destruct (ab_slot_a st) eqn:Ha; destruct (ab_slot_b st) eqn:Hb;
        try reflexivity; discriminate Hboot_ok.
  - (* AB_ConfirmBoot *)
    split; simpl; [exact Hone | exact Hrun_good].
Qed.

Lemma ABInv_steps :
  forall st0 st,
    ABInv st0 ->
    ABSteps st0 st ->
    ABInv st.
Proof.
  intros st0 st Hinv Hsteps.
  induction Hsteps as [st | st1 st2 st3 H12 IH Hstep].
  - exact Hinv.
  - eapply ABInv_step; [exact (IH Hinv) | exact Hstep].
Qed.

(** Theorem 2: Starting from any state where the running slot is [SlotGood],
    across ANY arbitrary sequence of [ABStep] transitions (including bad OTAs,
    mid-flash power cuts, mid-switch [uboot.dat] corruptions, and repeated
    reboots), at least one of [SlotA] or [SlotB] ALWAYS remains [SlotGood]. *)
Theorem ab_at_least_one_good_slot_invariant :
  forall st0 st,
    slot_of st0 st0.(ab_running) = SlotGood ->
    ABSteps st0 st ->
    st.(ab_slot_a) = SlotGood \/ st.(ab_slot_b) = SlotGood.
Proof.
  intros st0 st Hgood Hsteps.
  destruct (ABInv_steps st0 st (ABInv_from_good_running st0 Hgood) Hsteps) as [Hone _].
  exact Hone.
Qed.

(** Theorem 3a: Bad OTA in [SlotB] rolls back deterministically to [SlotA] on
    Boot 3 (after [BOOT_LIMIT = 2] failed attempts on [SlotB]). *)
Theorem ab_bad_ota_rolls_back_in_two_boots :
  forall st0,
    st0.(ab_slot_a) = SlotGood ->
    st0.(ab_slot_b) <> SlotGood ->
    st0.(ab_uboot) = UDValid 0 SlotB ->
    let st1 := ab_reboot st0 in
    let st2 := ab_reboot st1 in
    let st3 := ab_reboot st2 in
    ABStep st0 st1 /\
    ABStep st1 st2 /\
    ABStep st2 st3 /\
    st1.(ab_running) = SlotB /\
    st1.(ab_booted_ok) = false /\
    st1.(ab_uboot) = UDValid 1 SlotB /\
    st2.(ab_running) = SlotB /\
    st2.(ab_booted_ok) = false /\
    st2.(ab_uboot) = UDValid 2 SlotB /\
    st3.(ab_running) = SlotA /\
    st3.(ab_booted_ok) = true /\
    st3.(ab_uboot) = UDValid 0 SlotA.
Proof.
  intros st0 Ha Hb Hud.
  cbv zeta.
  repeat split.
  - apply AB_Reboot.
  - apply AB_Reboot.
  - apply AB_Reboot.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl.
    destruct (ab_slot_b st0); [exfalso; apply Hb; reflexivity | reflexivity | reflexivity].
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl.
    destruct (ab_slot_b st0); [exfalso; apply Hb; reflexivity | reflexivity | reflexivity].
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl. rewrite Ha. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
Qed.

(** Theorem 3b (Symmetric): Bad OTA in [SlotA] rolls back deterministically to
    [SlotB] on Boot 3 (after [BOOT_LIMIT = 2] failed attempts on [SlotA]). *)
Theorem ab_bad_ota_rolls_back_from_a_to_b :
  forall st0,
    st0.(ab_slot_b) = SlotGood ->
    st0.(ab_slot_a) <> SlotGood ->
    st0.(ab_uboot) = UDValid 0 SlotA ->
    let st1 := ab_reboot st0 in
    let st2 := ab_reboot st1 in
    let st3 := ab_reboot st2 in
    ABStep st0 st1 /\
    ABStep st1 st2 /\
    ABStep st2 st3 /\
    st1.(ab_running) = SlotA /\
    st1.(ab_booted_ok) = false /\
    st1.(ab_uboot) = UDValid 1 SlotA /\
    st2.(ab_running) = SlotA /\
    st2.(ab_booted_ok) = false /\
    st2.(ab_uboot) = UDValid 2 SlotA /\
    st3.(ab_running) = SlotB /\
    st3.(ab_booted_ok) = true /\
    st3.(ab_uboot) = UDValid 0 SlotB.
Proof.
  intros st0 Hb Ha Hud.
  cbv zeta.
  repeat split.
  - apply AB_Reboot.
  - apply AB_Reboot.
  - apply AB_Reboot.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl.
    destruct (ab_slot_a st0); [exfalso; apply Ha; reflexivity | reflexivity | reflexivity].
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl.
    destruct (ab_slot_a st0); [exfalso; apply Ha; reflexivity | reflexivity | reflexivity].
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl. rewrite Hb. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
Qed.

(** Theorem 4a: If [ab_slot_a = SlotGood] and [uboot.dat] fails CRC32
    ([UDCorrupt]), a single [AB_Reboot] deterministically falls back to [SlotA]
    and boots cleanly ([ab_running = SlotA], [ab_booted_ok = true],
    [ab_uboot = UDValid 1 SlotA]). *)
Theorem ab_corrupt_uboot_dat_recovers_to_slot_a :
  forall st0,
    st0.(ab_slot_a) = SlotGood ->
    st0.(ab_uboot) = UDCorrupt ->
    let st1 := ab_reboot st0 in
    ABStep st0 st1 /\
    st1.(ab_running) = SlotA /\
    st1.(ab_booted_ok) = true /\
    st1.(ab_uboot) = UDValid 1 SlotA.
Proof.
  intros st0 Ha Hud.
  cbv zeta.
  repeat split.
  - apply AB_Reboot.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl. rewrite Ha. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
Qed.

(** Theorem 4b (Complete CRC32 Corruption Recovery): Even if [uboot.dat] is
    corrupted ([UDCorrupt]) at a moment when [SlotA <> SlotGood] and only
    [SlotB = SlotGood], U-Boot's CRC32 fallback ([SlotA], counter [1]) exhausts
    [BOOT_LIMIT = 2] on Boot 2 and deterministically recovers onto [SlotB] on
    Boot 3 ([ab_running = SlotB], [ab_booted_ok = true],
    [ab_uboot = UDValid 0 SlotB]). *)
Theorem ab_corrupt_uboot_dat_recovers_to_slot_b_in_three_boots :
  forall st0,
    st0.(ab_slot_a) <> SlotGood ->
    st0.(ab_slot_b) = SlotGood ->
    st0.(ab_uboot) = UDCorrupt ->
    let st1 := ab_reboot st0 in
    let st2 := ab_reboot st1 in
    let st3 := ab_reboot st2 in
    ABStep st0 st1 /\
    ABStep st1 st2 /\
    ABStep st2 st3 /\
    st1.(ab_running) = SlotA /\
    st1.(ab_booted_ok) = false /\
    st1.(ab_uboot) = UDValid 1 SlotA /\
    st2.(ab_running) = SlotA /\
    st2.(ab_booted_ok) = false /\
    st2.(ab_uboot) = UDValid 2 SlotA /\
    st3.(ab_running) = SlotB /\
    st3.(ab_booted_ok) = true /\
    st3.(ab_uboot) = UDValid 0 SlotB.
Proof.
  intros st0 Ha Hb Hud.
  cbv zeta.
  repeat split.
  - apply AB_Reboot.
  - apply AB_Reboot.
  - apply AB_Reboot.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl.
    destruct (ab_slot_a st0); [exfalso; apply Ha; reflexivity | reflexivity | reflexivity].
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl.
    destruct (ab_slot_a st0); [exfalso; apply Ha; reflexivity | reflexivity | reflexivity].
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl. rewrite Hb. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
Qed.

(** ** Part 2: Crash-Safe Persisted [/data] + OverlayFS Power-Pull Model *)

Record FSState := {
  fs_lower_ro : nat -> option nat;
  fs_upper_data : nat -> option nat;
  fs_db_committed : nat;
  fs_db_journal : option nat;
  fs_tmpfs : list nat;
}.

Definition overlay_lookup (st : FSState) (k : nat) : option nat :=
  match st.(fs_upper_data) k with
  | Some v => Some v
  | None => st.(fs_lower_ro) k
  end.

Definition fs_begin_tx (st : FSState) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_committed := st.(fs_db_committed);
     fs_db_journal := Some st.(fs_db_committed);
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_write_in_flight (st : FSState) (dirty_val : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_committed := dirty_val;
     fs_db_journal := st.(fs_db_journal);
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_commit_tx (st : FSState) (new_val : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_committed := new_val;
     fs_db_journal := None;
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_write_upper (st : FSState) (k v : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := fun x => if x =? k then Some v else st.(fs_upper_data) x;
     fs_db_committed := st.(fs_db_committed);
     fs_db_journal := st.(fs_db_journal);
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_write_tmpfs (st : FSState) (entry : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_committed := st.(fs_db_committed);
     fs_db_journal := st.(fs_db_journal);
     fs_tmpfs := st.(fs_tmpfs) ++ [entry] |}.

(** Sudden power unplug: wipes volatile [tmpfs] ([/var/log], [/run]) and
    executes SQLite [journal_mode=DELETE] rollback recovery, while preserving
    the read-only lowerdir rootfs and persisted [/data] ext4 upperdir. *)
Definition fs_power_pull (st : FSState) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_committed :=
       match st.(fs_db_journal) with
       | Some prev => prev
       | None => st.(fs_db_committed)
       end;
     fs_db_journal := None;
     fs_tmpfs := [] |}.

(** Small-step operational semantics of persisted [/data] ext4 + SQLite
    ([journal_mode=DELETE], [synchronous=FULL]) + volatile [tmpfs]. *)
Inductive FSStep : FSState -> FSState -> Prop :=
| FS_BeginTx : forall st,
    st.(fs_db_journal) = None ->
    FSStep st (fs_begin_tx st)
| FS_WriteInFlight : forall st prev dirty_val,
    st.(fs_db_journal) = Some prev ->
    FSStep st (fs_write_in_flight st dirty_val)
| FS_CommitTx : forall st prev new_val,
    st.(fs_db_journal) = Some prev ->
    FSStep st (fs_commit_tx st new_val)
| FS_WriteUpperData : forall st k v,
    FSStep st (fs_write_upper st k v)
| FS_WriteTmpfs : forall st entry,
    FSStep st (fs_write_tmpfs st entry)
| FS_PowerPull : forall st,
    FSStep st (fs_power_pull st).

Inductive FSSteps : FSState -> FSState -> Prop :=
| FSSteps_Refl : forall st, FSSteps st st
| FSSteps_Snoc : forall st1 st2 st3,
    FSSteps st1 st2 ->
    FSStep st2 st3 ->
    FSSteps st1 st3.

Lemma fs_step_preserves_ro_rootfs :
  forall st st',
    FSStep st st' ->
    st'.(fs_lower_ro) = st.(fs_lower_ro).
Proof.
  intros st st' Hstep.
  destruct Hstep; reflexivity.
Qed.

(** Theorem 5: Across ANY sequence of [FSStep] transitions (including
    arbitrary [FS_PowerPull]s, SQLite transactions, [/data] writes, and
    [tmpfs] writes), the read-only lowerdir rootfs [fs_lower_ro] is 100%
    unchanged. *)
Theorem power_pull_preserves_ro_rootfs :
  forall st0 st,
    FSSteps st0 st ->
    st.(fs_lower_ro) = st0.(fs_lower_ro).
Proof.
  intros st0 st Hsteps.
  induction Hsteps as [st | st1 st2 st3 H12 IH Hstep].
  - reflexivity.
  - rewrite (fs_step_preserves_ro_rootfs st2 st3 Hstep).
    exact IH.
Qed.

(** Theorem 6a: Power-pull crash safety for SQLite ([journal_mode=DELETE],
    [synchronous=FULL]):
    1. When committed ([fs_db_journal = None], [fs_db_committed = v]),
       [FS_PowerPull] preserves [fs_db_committed = v] verbatim (zero hanging
       writes lost) along with [fs_lower_ro] and [fs_upper_data], wiping only
       volatile [fs_tmpfs];
    2. When power is pulled mid-transaction right after [FS_BeginTx],
       [FS_PowerPull] deterministically restores [fs_db_committed = v] and
       clears the rollback journal;
    3. Even when an uncommitted dirty page write ([FS_WriteInFlight dirty_val])
       occurred mid-transaction before power loss, [FS_PowerPull] still
       deterministically rolls back [fs_db_committed] to the exact
       pre-transaction value [v] (zero torn state / zero DB corruption). *)
Theorem power_pull_preserves_committed_db_and_rolls_back_in_flight :
  forall st v,
    st.(fs_db_journal) = None ->
    st.(fs_db_committed) = v ->
    (let st_pull := fs_power_pull st in
     FSStep st st_pull /\
     st_pull.(fs_db_committed) = v /\
     st_pull.(fs_db_journal) = None /\
     st_pull.(fs_tmpfs) = [] /\
     st_pull.(fs_lower_ro) = st.(fs_lower_ro) /\
     st_pull.(fs_upper_data) = st.(fs_upper_data)) /\
    (let st_tx := fs_begin_tx st in
     let st_rec := fs_power_pull st_tx in
     FSStep st st_tx /\
     FSStep st_tx st_rec /\
     st_rec.(fs_db_committed) = v /\
     st_rec.(fs_db_journal) = None /\
     st_rec.(fs_tmpfs) = []) /\
    (forall dirty_val,
     let st_tx := fs_begin_tx st in
     let st_dirty := fs_write_in_flight st_tx dirty_val in
     let st_rec := fs_power_pull st_dirty in
     FSStep st st_tx /\
     FSStep st_tx st_dirty /\
     FSStep st_dirty st_rec /\
     st_rec.(fs_db_committed) = v /\
     st_rec.(fs_db_journal) = None /\
     st_rec.(fs_tmpfs) = []).
Proof.
  intros st v Hjour Hcomm.
  cbv zeta.
  split; [| split].
  - repeat split.
    + apply FS_PowerPull.
    + unfold fs_power_pull. simpl. rewrite Hjour. exact Hcomm.
  - repeat split.
    + apply FS_BeginTx. exact Hjour.
    + apply FS_PowerPull.
    + unfold fs_power_pull, fs_begin_tx. simpl. exact Hcomm.
  - intro dirty_val.
    repeat split.
    + apply FS_BeginTx. exact Hjour.
    + eapply FS_WriteInFlight. reflexivity.
    + apply FS_PowerPull.
    + unfold fs_power_pull, fs_write_in_flight, fs_begin_tx. simpl. exact Hcomm.
Qed.

(** Theorem 6b: Full SQLite transaction durability across sudden power pull —
    [FS_BeginTx] -> [FS_CommitTx new_val] -> [FS_PowerPull] deterministically
    retains [new_val] in [fs_db_committed] with zero hanging writes lost. *)
Theorem committed_tx_durable_across_power_pull :
  forall st new_val,
    st.(fs_db_journal) = None ->
    let st_tx := fs_begin_tx st in
    let st_committed := fs_commit_tx st_tx new_val in
    let st_pull := fs_power_pull st_committed in
    FSStep st st_tx /\
    FSStep st_tx st_committed /\
    FSStep st_committed st_pull /\
    st_pull.(fs_db_committed) = new_val /\
    st_pull.(fs_db_journal) = None /\
    st_pull.(fs_tmpfs) = [].
Proof.
  intros st new_val Hjour.
  cbv zeta.
  repeat split.
  - apply FS_BeginTx. exact Hjour.
  - eapply FS_CommitTx. reflexivity.
  - apply FS_PowerPull.
Qed.

(** Swapping the immutable read-only lowerdir rootfs during an A/B upgrade
    while preserving [/data] ([fs_upper_data]) and SQLite DB state. *)
Definition fs_swap_lower_ro (st : FSState) (new_lower : nat -> option nat) : FSState :=
  {| fs_lower_ro := new_lower;
     fs_upper_data := st.(fs_upper_data);
     fs_db_committed := st.(fs_db_committed);
     fs_db_journal := st.(fs_db_journal);
     fs_tmpfs := st.(fs_tmpfs) |}.

(** Theorem 7a: Any unshadowed system config path [p] ([fs_upper_data p = None])
    immediately exposes the upgraded rootfs value [new_lower p] through
    [overlay_lookup] after an A/B rootfs lowerdir swap. *)
Theorem overlay_upgrade_visible_when_unshadowed :
  forall st new_lower p,
    st.(fs_upper_data) p = None ->
    overlay_lookup (fs_swap_lower_ro st new_lower) p = new_lower p.
Proof.
  intros st new_lower p Hunshadowed.
  unfold overlay_lookup, fs_swap_lower_ro. simpl.
  rewrite Hunshadowed.
  reflexivity.
Qed.

(** Theorem 7b: Conversely, any persisted [/data] path [p] shadowed in
    [fs_upper_data] ([fs_upper_data p = Some v]) survives an A/B rootfs
    lowerdir swap untouched through [overlay_lookup]. *)
Theorem overlay_persisted_data_survives_upgrade :
  forall st new_lower p v,
    st.(fs_upper_data) p = Some v ->
    overlay_lookup (fs_swap_lower_ro st new_lower) p = Some v.
Proof.
  intros st new_lower p v Hupper.
  unfold overlay_lookup, fs_swap_lower_ro. simpl.
  rewrite Hupper.
  reflexivity.
Qed.

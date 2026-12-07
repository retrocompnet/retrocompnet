From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.
From RCN Require Import Types.

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * A/B Rootfs Automated Upgrades & Multi-Step Crash-Safe Persisted [/data] +
      OverlayFS (Copy-Up Shadowing & Whiteouts)

    This module formalizes two hardware-resilience subsystems of RCN endpoints
    using strictly Rocq 9.3.0's [Corelib] with zero axioms and zero admitted
    proofs:

    1. **A/B Rootfs OTA & Exact [raspi-alpine] U-Boot [uboot.dat] State Machine:**
       Models the 1024-byte CRC32-protected [uboot.dat] boot state and exact
       [boot.cmd] fallback logic ([BOOT_LIMIT := 2], CRC32 failure fallback to
       [SlotA] with counter [0 -> 1], authentic [OTASigValid] manifest-to-image
       binding under the pinned authority key, inactive-only flashing, mid-flash
       and mid-switch power-cut faults, and guarded [AB_ConfirmBoot] matching
       [endpoint/updater/uboot.go]).
       Proves:
       - [ab_flash_preserves_active_slot]
       - [ab_confirm_boot_guard_sound]
       - [ab_at_least_one_good_slot_invariant]
       - [ab_bad_ota_rolls_back_in_two_boots]
       - [ab_bad_ota_rolls_back_from_a_to_b]
       - [ab_corrupt_uboot_dat_recovers_to_slot_a]
       - [ab_corrupt_uboot_dat_recovers_to_slot_b_in_three_boots]

    2. **Multi-Step Crash-Safe Persisted [/data] (SQLite DELETE-Journal) +
         OverlayFS Copy-Up Shadowing & Whiteouts:**
       Models the immutable read-only lowerdir rootfs ([fs_lower_ro]),
       persisted [/data] ext4 upperdir ([UpperEntry]: absent, copy-up [UFile],
       or [UWhiteout]), multi-step SQLite [journal_mode=DELETE] +
       [synchronous=FULL] transaction phases ([TxIdle], [TxWritingJournal],
       [TxWritingDB], [TxUnlinkingJournal]) with separate on-disk database and
       rollback-journal states ([JAbsent], [JPartial], [JSynced]), and volatile
       [tmpfs] ([fs_tmpfs]).
       Proves:
       - [power_pull_preserves_ro_rootfs]
       - [power_pull_preserves_committed_db_and_rolls_back_in_flight]
       - [committed_tx_durable_across_power_pull]
       - [overlay_upgrade_visible_when_unshadowed]
       - [overlay_persisted_data_survives_upgrade]
       - [overlay_shadow_and_whiteout_semantics] *)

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

(** Pinned OTA signing authority key and signed manifest binding an image
    digest to its verified signature under [auth_key]. *)
Definition AuthorityKey := nat.

Record OTAManifest := {
  ota_version : nat;
  ota_img_digest : nat;
  ota_sig : nat;
}.

(** Authentic OTA verification predicate binding [(manifest, verified_img)]
    under the pinned authority key [auth_key] (replaces the dummy boolean):
    1. [verify_sig auth_key manifest] holds (authentic signature under pinned key);
    2. [img_hash verified_img = manifest.(ota_img_digest)] (SHA-256/384 digest match);
    3. [verified_img <> SlotPartialFlash] (complete, verified rootfs image). *)
Definition OTASigValid
    (auth_key : AuthorityKey)
    (verify_sig : AuthorityKey -> OTAManifest -> Prop)
    (img_hash : SlotState -> nat)
    (m : OTAManifest)
    (img : SlotState) : Prop :=
  verify_sig auth_key m /\
  img_hash img = m.(ota_img_digest) /\
  img <> SlotPartialFlash.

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

(** Exact U-Boot [boot.cmd] slot-selection and counter-update function. *)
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
    - [AB_FlashInactiveComplete] and [AB_SwitchSlotClean] require authentic
      [OTASigValid auth_key verify_sig img_hash manifest verified_img];
    - [AB_ConfirmBoot] matches [ConfirmBootForSlot] in
      [endpoint/updater/uboot.go] (and [ConfirmBootSerializedForSlot] in
      [endpoint/updater/ab.go]): requires
      [ab_uboot = UDValid c s /\ 0 < c /\ s = ab_running] (errors on
      [UDCorrupt], no-ops when [c = 0], refuses when [s <> ab_running]). *)
Inductive ABStep
    (auth_key : AuthorityKey)
    (verify_sig : AuthorityKey -> OTAManifest -> Prop)
    (img_hash : SlotState -> nat) : ABState -> ABState -> Prop :=
| AB_FlashInactiveComplete : forall st manifest verified_img,
    st.(ab_booted_ok) = true ->
    OTASigValid auth_key verify_sig img_hash manifest verified_img ->
    ABStep auth_key verify_sig img_hash st
      (set_slot st (other_slot st.(ab_running)) verified_img)
| AB_FlashInactivePowerCut : forall st,
    st.(ab_booted_ok) = true ->
    ABStep auth_key verify_sig img_hash st
      (set_slot st (other_slot st.(ab_running)) SlotPartialFlash)
| AB_SwitchSlotClean : forall st manifest verified_img,
    st.(ab_booted_ok) = true ->
    OTASigValid auth_key verify_sig img_hash manifest verified_img ->
    slot_of st (other_slot st.(ab_running)) = verified_img ->
    ABStep auth_key verify_sig img_hash st
      (ab_set_uboot st (UDValid 0 (other_slot st.(ab_running))))
| AB_SwitchSlotPowerCut : forall st,
    ABStep auth_key verify_sig img_hash st (ab_set_uboot st UDCorrupt)
| AB_Reboot : forall st,
    ABStep auth_key verify_sig img_hash st (ab_reboot st)
| AB_ConfirmBoot : forall st c s,
    st.(ab_booted_ok) = true ->
    st.(ab_uboot) = UDValid c s ->
    0 < c ->
    s = st.(ab_running) ->
    ABStep auth_key verify_sig img_hash st
      (ab_set_uboot st (UDValid 0 st.(ab_running))).

Inductive ABSteps
    (auth_key : AuthorityKey)
    (verify_sig : AuthorityKey -> OTAManifest -> Prop)
    (img_hash : SlotState -> nat) : ABState -> ABState -> Prop :=
| ABSteps_Refl : forall st, ABSteps auth_key verify_sig img_hash st st
| ABSteps_Snoc : forall st1 st2 st3,
    ABSteps auth_key verify_sig img_hash st1 st2 ->
    ABStep auth_key verify_sig img_hash st2 st3 ->
    ABSteps auth_key verify_sig img_hash st1 st3.

Inductive ABFlashStep
    (auth_key : AuthorityKey)
    (verify_sig : AuthorityKey -> OTAManifest -> Prop)
    (img_hash : SlotState -> nat) : ABState -> ABState -> Prop :=
| ABFlash_Complete : forall st manifest verified_img,
    st.(ab_booted_ok) = true ->
    OTASigValid auth_key verify_sig img_hash manifest verified_img ->
    ABFlashStep auth_key verify_sig img_hash st
      (set_slot st (other_slot st.(ab_running)) verified_img)
| ABFlash_PowerCut : forall st,
    st.(ab_booted_ok) = true ->
    ABFlashStep auth_key verify_sig img_hash st
      (set_slot st (other_slot st.(ab_running)) SlotPartialFlash).

(** Theorem 1a: Both [AB_FlashInactiveComplete] and [AB_FlashInactivePowerCut]
    are valid [ABStep] transitions that NEVER modify or corrupt the currently
    running slot. *)
Theorem ab_flash_preserves_active_slot :
  forall auth_key verify_sig img_hash st st',
    ABFlashStep auth_key verify_sig img_hash st st' ->
    ABStep auth_key verify_sig img_hash st st' /\
    st'.(ab_running) = st.(ab_running) /\
    slot_of st' st.(ab_running) = slot_of st st.(ab_running).
Proof.
  intros auth_key verify_sig img_hash st st' Hflash.
  destruct Hflash as [st manifest verified_img Hboot Hsig | st Hboot].
  - repeat split.
    + eapply AB_FlashInactiveComplete; [exact Hboot | exact Hsig].
    + apply ab_running_set_slot.
    + apply slot_of_set_slot_other.
  - repeat split.
    + apply AB_FlashInactivePowerCut; exact Hboot.
    + apply ab_running_set_slot.
    + apply slot_of_set_slot_other.
Qed.

(** Theorem 1b: [AB_ConfirmBoot] matches [endpoint/updater/uboot.go]:
    refuses on [UDCorrupt], does not fire when [c = 0], and refuses when
    [uboot.dat]'s active slot [s <> ab_running]. *)
Definition CanConfirmBoot (st : ABState) : Prop :=
  st.(ab_booted_ok) = true /\
  exists c s, st.(ab_uboot) = UDValid c s /\ 0 < c /\ s = st.(ab_running).

Theorem ab_confirm_boot_guard_sound :
  forall st,
    (st.(ab_uboot) = UDCorrupt -> ~ CanConfirmBoot st) /\
    (forall s, st.(ab_uboot) = UDValid 0 s -> ~ CanConfirmBoot st) /\
    (forall c s, st.(ab_uboot) = UDValid c s -> s <> st.(ab_running) -> ~ CanConfirmBoot st).
Proof.
  intro st.
  split; [| split].
  - intros Hcor [_ [c [s [Hud _]]]]. rewrite Hcor in Hud. discriminate.
  - intros s Hzero [_ [c [s' [Hud [Hpos _]]]]].
    rewrite Hzero in Hud. inversion Hud; subst. inversion Hpos.
  - intros c s Hud Hneq [_ [c' [s' [Hud' [_ Heq]]]]].
    rewrite Hud in Hud'. inversion Hud'; subst. exact (Hneq eq_refl).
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
  forall auth_key verify_sig img_hash st st',
    ABInv st ->
    ABStep auth_key verify_sig img_hash st st' ->
    ABInv st'.
Proof.
  intros auth_key verify_sig img_hash st st' [Hone Hrun_good] Hstep.
  destruct Hstep as
      [ st manifest verified_img Hboot Hsig
      | st Hboot
      | st manifest verified_img Hboot Hsig Hslot_eq
      | st
      | st
      | st c s Hboot Hud Hpos Hs_eq ].
  - specialize (Hrun_good Hboot).
    split.
    + unfold slot_of in Hrun_good.
      destruct (st.(ab_running)) eqn:Hrun; simpl in *; [left | right]; exact Hrun_good.
    + intros _.
      rewrite ab_running_set_slot, slot_of_set_slot_other. exact Hrun_good.
  - specialize (Hrun_good Hboot).
    split.
    + unfold slot_of in Hrun_good.
      destruct (st.(ab_running)) eqn:Hrun; simpl in *; [left | right]; exact Hrun_good.
    + intros _.
      rewrite ab_running_set_slot, slot_of_set_slot_other. exact Hrun_good.
  - split; simpl; [exact Hone | exact Hrun_good].
  - split; simpl; [exact Hone | exact Hrun_good].
  - unfold ab_reboot.
    destruct (uboot_select st.(ab_uboot)) as [next_slot next_ud].
    split; simpl; [exact Hone |].
    intro Hboot_ok.
    destruct next_slot; simpl in *;
      destruct (ab_slot_a st) eqn:Ha; destruct (ab_slot_b st) eqn:Hb;
      try reflexivity; discriminate Hboot_ok.
  - split; simpl; [exact Hone | exact Hrun_good].
Qed.

Lemma ABInv_steps :
  forall auth_key verify_sig img_hash st0 st,
    ABInv st0 ->
    ABSteps auth_key verify_sig img_hash st0 st ->
    ABInv st.
Proof.
  intros auth_key verify_sig img_hash st0 st Hinv Hsteps.
  induction Hsteps as [st | st1 st2 st3 H12 IH Hstep].
  - exact Hinv.
  - eapply ABInv_step; [exact (IH Hinv) | exact Hstep].
Qed.

Theorem ab_at_least_one_good_slot_invariant :
  forall auth_key verify_sig img_hash st0 st,
    slot_of st0 st0.(ab_running) = SlotGood ->
    ABSteps auth_key verify_sig img_hash st0 st ->
    st.(ab_slot_a) = SlotGood \/ st.(ab_slot_b) = SlotGood.
Proof.
  intros auth_key verify_sig img_hash st0 st Hgood Hsteps.
  destruct (ABInv_steps auth_key verify_sig img_hash st0 st
              (ABInv_from_good_running st0 Hgood) Hsteps) as [Hone _].
  exact Hone.
Qed.

Theorem ab_bad_ota_rolls_back_in_two_boots :
  forall auth_key verify_sig img_hash st0,
    st0.(ab_slot_a) = SlotGood ->
    st0.(ab_slot_b) <> SlotGood ->
    st0.(ab_uboot) = UDValid 0 SlotB ->
    let st1 := ab_reboot st0 in
    let st2 := ab_reboot st1 in
    let st3 := ab_reboot st2 in
    ABStep auth_key verify_sig img_hash st0 st1 /\
    ABStep auth_key verify_sig img_hash st1 st2 /\
    ABStep auth_key verify_sig img_hash st2 st3 /\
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
  intros auth_key verify_sig img_hash st0 Ha Hb Hud.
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

Theorem ab_bad_ota_rolls_back_from_a_to_b :
  forall auth_key verify_sig img_hash st0,
    st0.(ab_slot_b) = SlotGood ->
    st0.(ab_slot_a) <> SlotGood ->
    st0.(ab_uboot) = UDValid 0 SlotA ->
    let st1 := ab_reboot st0 in
    let st2 := ab_reboot st1 in
    let st3 := ab_reboot st2 in
    ABStep auth_key verify_sig img_hash st0 st1 /\
    ABStep auth_key verify_sig img_hash st1 st2 /\
    ABStep auth_key verify_sig img_hash st2 st3 /\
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
  intros auth_key verify_sig img_hash st0 Hb Ha Hud.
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

Theorem ab_corrupt_uboot_dat_recovers_to_slot_a :
  forall auth_key verify_sig img_hash st0,
    st0.(ab_slot_a) = SlotGood ->
    st0.(ab_uboot) = UDCorrupt ->
    let st1 := ab_reboot st0 in
    ABStep auth_key verify_sig img_hash st0 st1 /\
    st1.(ab_running) = SlotA /\
    st1.(ab_booted_ok) = true /\
    st1.(ab_uboot) = UDValid 1 SlotA.
Proof.
  intros auth_key verify_sig img_hash st0 Ha Hud.
  cbv zeta.
  repeat split.
  - apply AB_Reboot.
  - unfold ab_reboot. rewrite Hud. reflexivity.
  - unfold ab_reboot. rewrite Hud. simpl. rewrite Ha. reflexivity.
  - unfold ab_reboot. rewrite Hud. reflexivity.
Qed.

Theorem ab_corrupt_uboot_dat_recovers_to_slot_b_in_three_boots :
  forall auth_key verify_sig img_hash st0,
    st0.(ab_slot_a) <> SlotGood ->
    st0.(ab_slot_b) = SlotGood ->
    st0.(ab_uboot) = UDCorrupt ->
    let st1 := ab_reboot st0 in
    let st2 := ab_reboot st1 in
    let st3 := ab_reboot st2 in
    ABStep auth_key verify_sig img_hash st0 st1 /\
    ABStep auth_key verify_sig img_hash st1 st2 /\
    ABStep auth_key verify_sig img_hash st2 st3 /\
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
  intros auth_key verify_sig img_hash st0 Ha Hb Hud.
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

(** ** Part 2: Multi-Step SQLite DELETE-Journal Crash Recovery & OverlayFS
       Copy-Up Shadowing / Whiteout Semantics *)

(** Linux OverlayFS upperdir entry at a path in [/data/etc]:
    - [UAbsent]:   no upperdir entry -> lowerdir rootfs file is visible;
    - [UFile v]:   persisted / copied-up file in [/data] -> shadows lowerdir;
    - [UWhiteout]: character 0/0 whiteout in [/data] -> hides lowerdir file. *)
Inductive UpperEntry : Type :=
| UAbsent
| UFile (v : nat)
| UWhiteout.

(** On-disk SQLite rollback-journal file state ([journal_mode=DELETE],
    [synchronous=FULL]). *)
Inductive JournalDisk : Type :=
| JAbsent
| JPartial (orig_val : nat)
| JSynced (orig_val : nat).

(** Explicit multi-step SQLite DELETE-journal transaction phases covering
    every physical crash point before the atomic journal-unlink commit point. *)
Inductive TxPhase : Type :=
| TxIdle
| TxWritingJournal (orig_val : nat) (pending_val : nat) (journal_synced : bool)
| TxWritingDB (orig_val : nat) (pending_val : nat) (db_synced : bool)
| TxUnlinkingJournal (orig_val : nat) (new_val : nat).

Record FSState := {
  fs_lower_ro : nat -> option nat;
  fs_upper_data : nat -> UpperEntry;
  fs_db_file : nat;
  fs_journal_disk : JournalDisk;
  fs_tx_phase : TxPhase;
  fs_last_committed : nat;
  fs_tmpfs : list nat;
}.

Definition overlay_lookup (st : FSState) (k : nat) : option nat :=
  match st.(fs_upper_data) k with
  | UAbsent => st.(fs_lower_ro) k
  | UFile v => Some v
  | UWhiteout => None
  end.

Definition fs_start_journal (st : FSState) (target : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_file := st.(fs_db_file);
     fs_journal_disk := JPartial st.(fs_db_file);
     fs_tx_phase := TxWritingJournal st.(fs_db_file) target false;
     fs_last_committed := st.(fs_last_committed);
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_sync_journal (st : FSState) (orig target : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_file := st.(fs_db_file);
     fs_journal_disk := JSynced orig;
     fs_tx_phase := TxWritingJournal orig target true;
     fs_last_committed := st.(fs_last_committed);
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_write_db_page (st : FSState) (orig target dirty_val : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_file := dirty_val;
     fs_journal_disk := st.(fs_journal_disk);
     fs_tx_phase := TxWritingDB orig target false;
     fs_last_committed := st.(fs_last_committed);
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_sync_db (st : FSState) (orig target : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_file := target;
     fs_journal_disk := st.(fs_journal_disk);
     fs_tx_phase := TxWritingDB orig target true;
     fs_last_committed := st.(fs_last_committed);
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_begin_unlink_journal (st : FSState) (orig target : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_file := st.(fs_db_file);
     fs_journal_disk := st.(fs_journal_disk);
     fs_tx_phase := TxUnlinkingJournal orig target;
     fs_last_committed := st.(fs_last_committed);
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_finish_unlink_journal (st : FSState) (target : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_file := target;
     fs_journal_disk := JAbsent;
     fs_tx_phase := TxIdle;
     fs_last_committed := target;
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_set_upper (st : FSState) (k : nat) (e : UpperEntry) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := fun x => if x =? k then e else st.(fs_upper_data) x;
     fs_db_file := st.(fs_db_file);
     fs_journal_disk := st.(fs_journal_disk);
     fs_tx_phase := st.(fs_tx_phase);
     fs_last_committed := st.(fs_last_committed);
     fs_tmpfs := st.(fs_tmpfs) |}.

Definition fs_write_tmpfs (st : FSState) (entry : nat) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_file := st.(fs_db_file);
     fs_journal_disk := st.(fs_journal_disk);
     fs_tx_phase := st.(fs_tx_phase);
     fs_last_committed := st.(fs_last_committed);
     fs_tmpfs := st.(fs_tmpfs) ++ [entry] |}.

(** Sudden power unplug + SQLite cold-boot hot-journal recovery:
    - Wipes volatile [tmpfs] and resets in-flight [fs_tx_phase := TxIdle];
    - If a synced hot journal [JSynced orig] exists on disk, SQLite replays
      [orig] into [fs_db_file] and unlinks the journal ([JAbsent]);
    - If only an unsynced partial journal [JPartial _] exists on disk, SQLite
      discards the invalid hot journal ([JAbsent]) and leaves [fs_db_file]
      intact (which [FSInv] proves was never mutated before journal fsync!);
    - If [JAbsent], [fs_db_file] is preserved verbatim. *)
Definition fs_power_pull (st : FSState) : FSState :=
  {| fs_lower_ro := st.(fs_lower_ro);
     fs_upper_data := st.(fs_upper_data);
     fs_db_file :=
       match st.(fs_journal_disk) with
       | JSynced orig => orig
       | JPartial _ => st.(fs_db_file)
       | JAbsent => st.(fs_db_file)
       end;
     fs_journal_disk := JAbsent;
     fs_tx_phase := TxIdle;
     fs_last_committed := st.(fs_last_committed);
     fs_tmpfs := [] |}.

(** Multi-step operational semantics of persisted [/data] ext4 + SQLite
    ([journal_mode=DELETE], [synchronous=FULL]) + OverlayFS upperdir +
    volatile [tmpfs]. *)
Inductive FSStep : FSState -> FSState -> Prop :=
| FS_TxStartJournal : forall st target,
    st.(fs_tx_phase) = TxIdle ->
    st.(fs_journal_disk) = JAbsent ->
    FSStep st (fs_start_journal st target)
| FS_TxSyncJournal : forall st orig target,
    st.(fs_tx_phase) = TxWritingJournal orig target false ->
    st.(fs_journal_disk) = JPartial orig ->
    FSStep st (fs_sync_journal st orig target)
| FS_TxWriteDBFromJournal : forall st orig target dirty_val,
    st.(fs_tx_phase) = TxWritingJournal orig target true ->
    st.(fs_journal_disk) = JSynced orig ->
    FSStep st (fs_write_db_page st orig target dirty_val)
| FS_TxWriteDBMore : forall st orig target dirty_val,
    st.(fs_tx_phase) = TxWritingDB orig target false ->
    st.(fs_journal_disk) = JSynced orig ->
    FSStep st (fs_write_db_page st orig target dirty_val)
| FS_TxSyncDB : forall st orig target,
    st.(fs_tx_phase) = TxWritingDB orig target false ->
    st.(fs_journal_disk) = JSynced orig ->
    FSStep st (fs_sync_db st orig target)
| FS_TxBeginUnlinkJournal : forall st orig target,
    st.(fs_tx_phase) = TxWritingDB orig target true ->
    st.(fs_journal_disk) = JSynced orig ->
    st.(fs_db_file) = target ->
    FSStep st (fs_begin_unlink_journal st orig target)
| FS_TxFinishUnlinkJournal : forall st orig target,
    st.(fs_tx_phase) = TxUnlinkingJournal orig target ->
    st.(fs_journal_disk) = JSynced orig ->
    st.(fs_db_file) = target ->
    FSStep st (fs_finish_unlink_journal st target)
| FS_WriteUpperFile : forall st k v,
    FSStep st (fs_set_upper st k (UFile v))
| FS_WhiteoutUpper : forall st k,
    FSStep st (fs_set_upper st k UWhiteout)
| FS_ClearUpper : forall st k,
    FSStep st (fs_set_upper st k UAbsent)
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

(** Multi-step inductive crash-recovery invariant tying together [fs_tx_phase],
    [fs_journal_disk], [fs_db_file], and [fs_last_committed]. *)
Definition FSInv (st : FSState) : Prop :=
  match st.(fs_tx_phase) with
  | TxIdle =>
      st.(fs_journal_disk) = JAbsent /\
      st.(fs_db_file) = st.(fs_last_committed)
  | TxWritingJournal orig _ false =>
      st.(fs_journal_disk) = JPartial orig /\
      orig = st.(fs_last_committed) /\
      st.(fs_db_file) = st.(fs_last_committed)
  | TxWritingJournal orig _ true =>
      st.(fs_journal_disk) = JSynced orig /\
      orig = st.(fs_last_committed) /\
      st.(fs_db_file) = st.(fs_last_committed)
  | TxWritingDB orig _ false =>
      st.(fs_journal_disk) = JSynced orig /\
      orig = st.(fs_last_committed)
  | TxWritingDB orig target true =>
      st.(fs_journal_disk) = JSynced orig /\
      orig = st.(fs_last_committed) /\
      st.(fs_db_file) = target
  | TxUnlinkingJournal orig target =>
      st.(fs_journal_disk) = JSynced orig /\
      orig = st.(fs_last_committed) /\
      st.(fs_db_file) = target
  end.

Lemma fs_inv_step :
  forall st st', FSInv st -> FSStep st st' -> FSInv st'.
Proof.
  intros st st' Hinv Hstep.
  destruct Hstep; unfold FSInv in *; simpl in *;
    try (rewrite H in Hinv); try exact Hinv.
  - (* FS_TxStartJournal *)
    destruct Hinv as [_ Hdb].
    split; [reflexivity | split; [exact Hdb | exact Hdb]].
  - (* FS_TxSyncJournal *)
    destruct Hinv as [_ [Horig Hdb]].
    split; [reflexivity | split; [exact Horig | exact Hdb]].
  - (* FS_TxWriteDBFromJournal *)
    destruct Hinv as [_ [Horig _]].
    split; [exact H0 | exact Horig].
  - (* FS_TxSyncDB *)
    destruct Hinv as [_ Horig].
    split; [exact H0 | split; [exact Horig | reflexivity]].
  - (* FS_TxFinishUnlinkJournal *)
    split; reflexivity.
  - (* FS_PowerPull *)
    split; [reflexivity |].
    destruct (fs_tx_phase st) as [| orig pend [|] | orig pend [|] | orig target];
      destruct Hinv as [Hj Hrest]; rewrite Hj.
    + exact Hrest.
    + destruct Hrest as [Horig _]. exact Horig.
    + destruct Hrest as [_ Hdb]. exact Hdb.
    + destruct Hrest as [Horig _]. exact Horig.
    + exact Hrest.
    + destruct Hrest as [Horig _]. exact Horig.
Qed.

Lemma fs_inv_steps :
  forall st0 st, FSInv st0 -> FSSteps st0 st -> FSInv st.
Proof.
  intros st0 st Hinv Hsteps.
  induction Hsteps as [st | st1 st2 st3 H12 IH Hstep].
  - exact Hinv.
  - exact (fs_inv_step st2 st3 (IH Hinv) Hstep).
Qed.

Lemma fs_step_preserves_ro_rootfs :
  forall st st',
    FSStep st st' ->
    st'.(fs_lower_ro) = st.(fs_lower_ro).
Proof.
  intros st st' Hstep.
  destruct Hstep; reflexivity.
Qed.

(** Theorem 5: Across ANY sequence of [FSStep] transitions, the read-only
    lowerdir rootfs [fs_lower_ro] is 100% unchanged. *)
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

(** Theorem 6a: Multi-step crash-recovery safety for SQLite
    ([journal_mode=DELETE], [synchronous=FULL]):
    From ANY valid initial state [st0] ([FSInv st0]), across ANY arbitrary
    multi-step execution [FSSteps st0 st] — no matter which crash point the
    system is currently in ([TxIdle], [TxWritingJournal (synced=false/true)],
    [TxWritingDB (synced=false/true)] with arbitrary torn dirty pages, or
    [TxUnlinkingJournal]) — executing [FS_PowerPull] deterministically recovers:
    1. [fs_db_file = st.(fs_last_committed)] (zero torn writes, zero corruption);
    2. [fs_journal_disk = JAbsent] and [fs_tx_phase = TxIdle];
    3. [FSInv (fs_power_pull st)] preserved for future transactions;
    4. [fs_lower_ro] and [fs_upper_data] untouched, wiping only [fs_tmpfs]. *)
Theorem power_pull_preserves_committed_db_and_rolls_back_in_flight :
  forall st0 st,
    FSInv st0 ->
    FSSteps st0 st ->
    let st_rec := fs_power_pull st in
    FSStep st st_rec /\
    FSInv st_rec /\
    st_rec.(fs_db_file) = st.(fs_last_committed) /\
    st_rec.(fs_last_committed) = st.(fs_last_committed) /\
    st_rec.(fs_journal_disk) = JAbsent /\
    st_rec.(fs_tx_phase) = TxIdle /\
    st_rec.(fs_tmpfs) = [] /\
    st_rec.(fs_lower_ro) = st0.(fs_lower_ro) /\
    st_rec.(fs_upper_data) = st.(fs_upper_data).
Proof.
  intros st0 st Hinv0 Hsteps st_rec.
  pose proof (fs_inv_steps st0 st Hinv0 Hsteps) as Hinv.
  assert (Hpull : FSStep st st_rec) by apply FS_PowerPull.
  pose proof (fs_inv_step st st_rec Hinv Hpull) as Hinv_rec.
  assert (Hdb_rec : st_rec.(fs_db_file) = st.(fs_last_committed)).
  { unfold FSInv in Hinv_rec. simpl in Hinv_rec. exact (proj2 Hinv_rec). }
  split; [exact Hpull |].
  split; [exact Hinv_rec |].
  split; [exact Hdb_rec |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [simpl; exact (power_pull_preserves_ro_rootfs st0 st Hsteps) | reflexivity].
Qed.

(** Theorem 6b: Full 6-step SQLite DELETE-journal commit durability across
    sudden power pull — executing the complete sequence
    [FS_TxStartJournal -> FS_TxSyncJournal -> FS_TxWriteDBFromJournal ->
     FS_TxSyncDB -> FS_TxBeginUnlinkJournal -> FS_TxFinishUnlinkJournal]
    commits [new_val], and any subsequent [FS_PowerPull] (even after a later
    uncommitted transaction crashes mid-write!) deterministically retains
    [new_val] in [fs_db_file]. *)
Theorem committed_tx_durable_across_power_pull :
  forall st dirty_val new_val,
    FSInv st ->
    st.(fs_tx_phase) = TxIdle ->
    let orig := st.(fs_db_file) in
    let st1 := fs_start_journal st new_val in
    let st2 := fs_sync_journal st1 orig new_val in
    let st3 := fs_write_db_page st2 orig new_val dirty_val in
    let st4 := fs_sync_db st3 orig new_val in
    let st5 := fs_begin_unlink_journal st4 orig new_val in
    let st6 := fs_finish_unlink_journal st5 new_val in
    let st_pull := fs_power_pull st6 in
    FSSteps st st6 /\
    FSStep st6 st_pull /\
    FSInv st6 /\
    FSInv st_pull /\
    st6.(fs_last_committed) = new_val /\
    st_pull.(fs_db_file) = new_val /\
    st_pull.(fs_journal_disk) = JAbsent /\
    st_pull.(fs_tx_phase) = TxIdle /\
    st_pull.(fs_tmpfs) = [].
Proof.
  intros st dirty_val new_val Hinv Hidle orig st1 st2 st3 st4 st5 st6 st_pull.
  unfold FSInv in Hinv. rewrite Hidle in Hinv. destruct Hinv as [Hj Hdb].
  assert (Hinv_full : FSInv st) by (unfold FSInv; rewrite Hidle; split; assumption).
  assert (Hs1 : FSStep st st1) by (apply FS_TxStartJournal; assumption).
  assert (Hs2 : FSStep st1 st2) by (apply FS_TxSyncJournal; reflexivity).
  assert (Hs3 : FSStep st2 st3) by (apply FS_TxWriteDBFromJournal; reflexivity).
  assert (Hs4 : FSStep st3 st4) by (apply FS_TxSyncDB; reflexivity).
  assert (Hs5 : FSStep st4 st5) by (apply FS_TxBeginUnlinkJournal; reflexivity).
  assert (Hs6 : FSStep st5 st6) by (apply (FS_TxFinishUnlinkJournal st5 orig new_val); reflexivity).
  assert (Hsteps : FSSteps st st6).
  {
    eapply FSSteps_Snoc; [
      eapply FSSteps_Snoc; [
        eapply FSSteps_Snoc; [
          eapply FSSteps_Snoc; [
            eapply FSSteps_Snoc; [
              eapply FSSteps_Snoc; [apply FSSteps_Refl | exact Hs1]
            | exact Hs2]
          | exact Hs3]
        | exact Hs4]
      | exact Hs5]
    | exact Hs6].
  }
  pose proof (fs_inv_steps st st6 Hinv_full Hsteps) as Hinv6.
  assert (Hpull : FSStep st6 st_pull) by apply FS_PowerPull.
  pose proof (fs_inv_step st6 st_pull Hinv6 Hpull) as Hinv_pull.
  split; [exact Hsteps |].
  split; [exact Hpull |].
  split; [exact Hinv6 |].
  split; [exact Hinv_pull |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity | reflexivity].
Qed.

(** Swapping the immutable read-only lowerdir rootfs during an A/B upgrade
    while preserving [/data] upperdir ([fs_upper_data]) and SQLite DB state. *)
Definition fs_swap_lower_ro (st : FSState) (new_lower : nat -> option nat) : FSState :=
  {| fs_lower_ro := new_lower;
     fs_upper_data := st.(fs_upper_data);
     fs_db_file := st.(fs_db_file);
     fs_journal_disk := st.(fs_journal_disk);
     fs_tx_phase := st.(fs_tx_phase);
     fs_last_committed := st.(fs_last_committed);
     fs_tmpfs := st.(fs_tmpfs) |}.

(** Theorem 7a: Any unshadowed system config path [p] ([fs_upper_data p = UAbsent])
    immediately exposes the upgraded rootfs value [new_lower p] through
    [overlay_lookup] after an A/B rootfs lowerdir swap. *)
Theorem overlay_upgrade_visible_when_unshadowed :
  forall st new_lower p,
    st.(fs_upper_data) p = UAbsent ->
    overlay_lookup (fs_swap_lower_ro st new_lower) p = new_lower p.
Proof.
  intros st new_lower p Hunshadowed.
  unfold overlay_lookup, fs_swap_lower_ro. simpl.
  rewrite Hunshadowed.
  reflexivity.
Qed.

(** Theorem 7b: Conversely, any persisted [/data] copy-up file [UFile v]
    survives an A/B rootfs lowerdir swap untouched through [overlay_lookup]. *)
Theorem overlay_persisted_data_survives_upgrade :
  forall st new_lower p v,
    st.(fs_upper_data) p = UFile v ->
    overlay_lookup (fs_swap_lower_ro st new_lower) p = Some v.
Proof.
  intros st new_lower p v Hupper.
  unfold overlay_lookup, fs_swap_lower_ro. simpl.
  rewrite Hupper.
  reflexivity.
Qed.

(** Theorem 7c (Honest OverlayFS Copy-Up Shadowing & Whiteout Characterization):
    After an A/B rootfs lowerdir swap installing [new_lower p = Some v_new]:
    1. If [fs_upper_data p = UWhiteout], the upgraded rootfs file is HIDDEN
       ([overlay_lookup = None]);
    2. If [fs_upper_data p = UFile v_old] with [v_old <> v_new], the stale
       [/data/etc] copy-up SHADOWS the upgrade ([overlay_lookup = Some v_old <> Some v_new]);
    3. Exact necessary & sufficient visibility condition AND [FS_ClearUpper]
       recovery:
       - [overlay_lookup (fs_swap_lower_ro st new_lower) p = Some v_new <->
          st.(fs_upper_data) p = UAbsent \/ st.(fs_upper_data) p = UFile v_new];
       - Clearing an upper shadowing or whiteout entry at [p] via
         [FS_ClearUpper] ([fs_set_upper (fs_swap_lower_ro st new_lower) p UAbsent])
         is a valid [FSStep] that immediately restores visibility of
         [new_lower p] ([= Some v_new]). *)
Theorem overlay_shadow_and_whiteout_semantics :
  forall st new_lower p v_new,
    new_lower p = Some v_new ->
    (st.(fs_upper_data) p = UWhiteout ->
     overlay_lookup (fs_swap_lower_ro st new_lower) p = None) /\
    (forall v_old,
       st.(fs_upper_data) p = UFile v_old ->
       v_old <> v_new ->
       overlay_lookup (fs_swap_lower_ro st new_lower) p = Some v_old /\
       overlay_lookup (fs_swap_lower_ro st new_lower) p <> Some v_new) /\
    ((overlay_lookup (fs_swap_lower_ro st new_lower) p = Some v_new <->
      st.(fs_upper_data) p = UAbsent \/ st.(fs_upper_data) p = UFile v_new) /\
     (let st_swapped := fs_swap_lower_ro st new_lower in
      let st_cleared := fs_set_upper st_swapped p UAbsent in
      FSStep st_swapped st_cleared /\
      st_cleared.(fs_upper_data) p = UAbsent /\
      overlay_lookup st_cleared p = new_lower p /\
      overlay_lookup st_cleared p = Some v_new)).
Proof.
  intros st new_lower p v_new Hnew.
  split; [| split].
  - unfold overlay_lookup, fs_swap_lower_ro; simpl.
    intro Hwo. rewrite Hwo. reflexivity.
  - unfold overlay_lookup, fs_swap_lower_ro; simpl.
    intros v_old Hfile Hneq.
    rewrite Hfile. split; [reflexivity |].
    intro Heq. inversion Heq. exact (Hneq H0).
  - split.
    + unfold overlay_lookup, fs_swap_lower_ro; simpl.
      split; intro H.
      * destruct (fs_upper_data st p) as [| v_old |].
        -- left; reflexivity.
        -- inversion H; subst. right; reflexivity.
        -- discriminate.
      * destruct H as [Habs | Hfile].
        -- rewrite Habs. exact Hnew.
        -- rewrite Hfile. reflexivity.
    + cbv zeta.
      split; [apply FS_ClearUpper |].
      unfold overlay_lookup, fs_set_upper, fs_swap_lower_ro; simpl.
      rewrite nat_eqb_refl.
      split; [reflexivity | split; [reflexivity | exact Hnew]].
Qed.

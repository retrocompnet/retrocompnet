From Corelib Require Import Init.Nat Init.Peano Init.Datatypes Init.Logic Lists.ListDef.

#[local] Set Warnings "-abstract-large-number".

Open Scope nat_scope.
Open Scope bool_scope.
Open Scope list_scope.

(** * Self-Contained Corelib Arithmetic and List Preliminaries

    All proofs in this formalization rely strictly on Rocq 9.3.0's [Corelib]
    with zero axioms and zero external dependencies. *)

Notation "[ ]" := nil (format "[ ]") : list_scope.
Notation "[ x ]" := (cons x nil) : list_scope.
Notation "[ x ; y ; .. ; z ]" := (cons x (cons y .. (cons z nil) ..))
  (format "[ '[' x ; '/' y ; '/' .. ; '/' z ']' ]") : list_scope.

(** ** Basic [nat] Arithmetic Lemmas *)

Lemma nat_add_0_r : forall n, n + 0 = n.
Proof. intro n. symmetry. apply plus_n_O. Qed.

Lemma nat_add_succ_r : forall n m, n + S m = S (n + m).
Proof. intros n m. symmetry. apply plus_n_Sm. Qed.

Lemma nat_add_comm : forall n m, n + m = m + n.
Proof.
  induction n as [| n IH]; intros m; simpl.
  - symmetry. apply nat_add_0_r.
  - rewrite IH, nat_add_succ_r. reflexivity.
Qed.

Lemma nat_add_assoc : forall n m p, n + (m + p) = (n + m) + p.
Proof.
  induction n as [| n IH]; intros m p; simpl.
  - reflexivity.
  - f_equal. apply IH.
Qed.

Lemma nat_add_cancel_l : forall p n m, p + n = p + m -> n = m.
Proof.
  induction p as [| p IH]; intros n m H; simpl in H.
  - exact H.
  - apply IH. exact (eq_add_S _ _ H).
Qed.

Lemma nat_mul_0_r : forall n, n * 0 = 0.
Proof. intro n. symmetry. apply mult_n_O. Qed.

Lemma nat_mul_1_r : forall n, n * 1 = n.
Proof.
  induction n as [| n IH]; simpl.
  - reflexivity.
  - f_equal. exact IH.
Qed.

Lemma nat_mul_succ_r : forall n m, n * S m = n * m + n.
Proof. intros n m. symmetry. apply mult_n_Sm. Qed.

Lemma nat_mul_comm : forall n m, n * m = m * n.
Proof.
  induction n as [| n IH]; intros m; simpl.
  - symmetry. apply nat_mul_0_r.
  - rewrite IH, nat_mul_succ_r, nat_add_comm. reflexivity.
Qed.

Lemma nat_mul_add_distr_r : forall n m p, (n + m) * p = n * p + m * p.
Proof.
  induction n as [| n IH]; intros m p; simpl.
  - reflexivity.
  - rewrite IH, nat_add_assoc. reflexivity.
Qed.

Lemma nat_mul_add_distr_l : forall n m p, n * (m + p) = n * m + n * p.
Proof.
  intros n m p.
  rewrite nat_mul_comm, nat_mul_add_distr_r.
  rewrite (nat_mul_comm m n), (nat_mul_comm p n).
  reflexivity.
Qed.

Lemma nat_mul_assoc : forall n m p, n * (m * p) = (n * m) * p.
Proof.
  induction n as [| n IH]; intros m p; simpl.
  - reflexivity.
  - rewrite IH, nat_mul_add_distr_r. reflexivity.
Qed.

Lemma nat_sub_0_r : forall n, n - 0 = n.
Proof. destruct n; reflexivity. Qed.

Lemma nat_sub_diag : forall n, n - n = 0.
Proof. induction n; simpl; auto. Qed.

Lemma nat_sub_succ_r_le : forall a b, S b <= a -> S (a - S b) = a - b.
Proof.
  induction a as [| a IH]; intros b H.
  - inversion H.
  - destruct b as [| b]; simpl.
    + rewrite nat_sub_0_r. reflexivity.
    + apply IH. apply le_S_n. exact H.
Qed.

(** ** Order Lemmas on [nat] *)

Lemma nat_le_refl : forall n, n <= n.
Proof. exact le_n. Qed.

Lemma nat_le_0_l : forall n, 0 <= n.
Proof. induction n; constructor; assumption. Qed.

Lemma nat_le_trans : forall n m p, n <= m -> m <= p -> n <= p.
Proof.
  intros n m p H1 H2. induction H2.
  - exact H1.
  - apply le_S. exact IHle.
Qed.

Lemma nat_lt_le_trans : forall n m p, n < m -> m <= p -> n < p.
Proof. intros n m p. exact (nat_le_trans (S n) m p). Qed.

Lemma nat_le_lt_trans : forall n m p, n <= m -> m < p -> n < p.
Proof.
  intros n m p H1 H2.
  apply nat_le_trans with (m := S m).
  - apply le_n_S. exact H1.
  - exact H2.
Qed.

Lemma nat_lt_trans : forall n m p, n < m -> m < p -> n < p.
Proof.
  intros n m p H1 H2.
  apply nat_lt_le_trans with (m := m).
  - exact H1.
  - apply le_S_n. apply le_S. exact H2.
Qed.

Lemma nat_le_Sn_n_false : forall n, ~ (S n <= n).
Proof.
  induction n as [| n IH]; intro H.
  - inversion H.
  - apply IH. apply le_S_n. exact H.
Qed.

Lemma nat_lt_irrefl : forall n, ~ (n < n).
Proof. exact nat_le_Sn_n_false. Qed.

Lemma nat_le_not_lt : forall n m, n <= m -> ~ (m < n).
Proof.
  intros n m H1 H2.
  apply (nat_lt_irrefl n).
  exact (nat_le_lt_trans n m n H1 H2).
Qed.

Lemma nat_lt_not_le : forall n m, n < m -> ~ (m <= n).
Proof.
  intros n m H1 H2.
  apply (nat_lt_irrefl n).
  exact (nat_lt_le_trans n m n H1 H2).
Qed.

Lemma nat_le_add_r : forall n m, n <= n + m.
Proof.
  induction m as [| m IH].
  - rewrite nat_add_0_r. apply nat_le_refl.
  - rewrite nat_add_succ_r. apply le_S. exact IH.
Qed.

Lemma nat_add_le_mono_l : forall p n m, n <= m -> p + n <= p + m.
Proof.
  induction p as [| p IH]; intros n m H; simpl.
  - exact H.
  - apply le_n_S. apply IH. exact H.
Qed.

Lemma nat_add_le_mono_r : forall p n m, n <= m -> n + p <= m + p.
Proof.
  intros p n m H.
  rewrite (nat_add_comm n p), (nat_add_comm m p).
  apply nat_add_le_mono_l. exact H.
Qed.

Lemma nat_add_le_mono : forall a b c d, a <= b -> c <= d -> a + c <= b + d.
Proof.
  intros a b c d H1 H2.
  apply nat_le_trans with (m := b + c).
  - apply nat_add_le_mono_r. exact H1.
  - apply nat_add_le_mono_l. exact H2.
Qed.

Lemma nat_add_lt_mono_l : forall p n m, n < m -> p + n < p + m.
Proof.
  intros p n m H. unfold lt.
  rewrite <- nat_add_succ_r.
  apply nat_add_le_mono_l. exact H.
Qed.

Lemma nat_add_lt_mono_r : forall p n m, n < m -> n + p < m + p.
Proof.
  intros p n m H.
  rewrite (nat_add_comm n p), (nat_add_comm m p).
  apply nat_add_lt_mono_l. exact H.
Qed.

Lemma nat_mul_le_mono_r : forall p n m, n <= m -> n * p <= m * p.
Proof.
  intros p n m H. induction H; simpl.
  - apply nat_le_refl.
  - apply nat_le_trans with (m := m * p).
    + exact IHle.
    + rewrite nat_add_comm. apply nat_le_add_r.
Qed.

Lemma nat_mul_le_mono_l : forall p n m, n <= m -> p * n <= p * m.
Proof.
  intros p n m H.
  rewrite (nat_mul_comm p n), (nat_mul_comm p m).
  apply nat_mul_le_mono_r. exact H.
Qed.

Lemma nat_mul_lt_mono_pos_r : forall p n m, 0 < p -> n < m -> n * p < m * p.
Proof.
  intros p n m Hp Hnm.
  apply nat_lt_le_trans with (m := S n * p).
  - simpl. rewrite nat_add_comm.
    apply nat_le_lt_trans with (m := n * p + 0).
    + rewrite nat_add_0_r. apply nat_le_refl.
    + apply nat_add_lt_mono_l. exact Hp.
  - apply nat_mul_le_mono_r. exact Hnm.
Qed.

Lemma nat_lt_trichotomy : forall n m, n < m \/ n = m \/ m < n.
Proof.
  induction n as [| n IH]; intros [| m].
  - right; left; reflexivity.
  - left. apply le_n_S. apply nat_le_0_l.
  - right; right. apply le_n_S. apply nat_le_0_l.
  - destruct (IH m) as [H | [H | H]].
    + left. apply le_n_S. exact H.
    + right; left; f_equal; exact H.
    + right; right. apply le_n_S. exact H.
Qed.

Lemma nat_le_lt_dec : forall n m, n <= m \/ m < n.
Proof.
  intros n m.
  destruct (nat_lt_trichotomy n m) as [H | [H | H]].
  - left. apply le_S_n. apply le_S. exact H.
  - left. subst. apply nat_le_refl.
  - right. exact H.
Qed.

Lemma nat_eq_dec : forall n m : nat, {n = m} + {n <> m}.
Proof.
  induction n as [| n IH]; intros [| m].
  - left; reflexivity.
  - right; discriminate.
  - right; discriminate.
  - destruct (IH m) as [H | H].
    + left; f_equal; exact H.
    + right; intro Heq; apply H; exact (eq_add_S _ _ Heq).
Qed.

Lemma nat_eqb_refl : forall n, Nat.eqb n n = true.
Proof. induction n; simpl; auto. Qed.

Lemma nat_eqb_eq : forall n m, Nat.eqb n m = true <-> n = m.
Proof.
  induction n as [| n IH]; intros [| m]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - f_equal. apply IH. exact H.
  - apply IH. exact (eq_add_S _ _ H).
Qed.

Lemma nat_eqb_neq : forall n m, Nat.eqb n m = false <-> n <> m.
Proof.
  intros n m. split; intro H.
  - intro Heq. subst. rewrite nat_eqb_refl in H. discriminate.
  - destruct (Nat.eqb n m) eqn:E.
    + exfalso. apply H. apply nat_eqb_eq. exact E.
    + reflexivity.
Qed.

Lemma nat_leb_le : forall n m, Nat.leb n m = true <-> n <= m.
Proof.
  induction n as [| n IH]; intros [| m]; simpl; split; intro H.
  - apply nat_le_refl.
  - reflexivity.
  - apply nat_le_0_l.
  - reflexivity.
  - discriminate.
  - inversion H.
  - apply le_n_S. apply IH. exact H.
  - apply IH. apply le_S_n. exact H.
Qed.

Lemma nat_sub_le : forall a b, a - b <= a.
Proof.
  induction a as [| a IH]; intros [| b]; simpl.
  - apply nat_le_refl.
  - apply nat_le_refl.
  - apply nat_le_refl.
  - apply le_S. apply IH.
Qed.

(** ** Euclidean Modulo Specification from [Corelib.Init.Nat.divmod] *)

Lemma nat_divmod_spec :
  forall x y q u,
    u <= y ->
    let '(q', u') := Nat.divmod x y q u in
    x + q * S y + (y - u) = q' * S y + (y - u') /\ u' <= y.
Proof.
  induction x as [| x IH]; intros y q u Hu; simpl.
  - split; [reflexivity | exact Hu].
  - destruct u as [| u'].
    + specialize (IH y (S q) y (nat_le_refl y)).
      destruct (Nat.divmod x y (S q) y) as [q' u'] eqn:E.
      destruct IH as [Heq Hu'].
      split; [| exact Hu'].
      rewrite <- Heq.
      rewrite nat_sub_0_r, nat_sub_diag, nat_add_0_r.
      simpl.
      rewrite nat_add_succ_r. f_equal.
      rewrite (nat_add_comm y (q * S y)).
      rewrite nat_add_assoc. reflexivity.
    + assert (Hu' : u' <= y) by (apply le_S_n; apply le_S; exact Hu).
      specialize (IH y q u' Hu').
      destruct (Nat.divmod x y q u') as [q' u''] eqn:E.
      destruct IH as [Heq Hu''].
      split; [| exact Hu''].
      rewrite <- Heq.
      rewrite <- (nat_sub_succ_r_le y u' Hu).
      rewrite nat_add_succ_r. reflexivity.
Qed.

Lemma nat_div_mod_spec :
  forall a b, 0 < b -> a = (a / b) * b + (a mod b) /\ (a mod b) < b.
Proof.
  intros a [| b'] Hb.
  - inversion Hb.
  - unfold Nat.div, Nat.modulo.
    pose proof (nat_divmod_spec a b' 0 b' (nat_le_refl b')) as Hspec.
    destruct (Nat.divmod a b' 0 b') as [q' u'] eqn:E.
    simpl.
    destruct Hspec as [Heq Hu'].
    rewrite nat_add_0_r, nat_sub_diag, nat_add_0_r in Heq.
    split.
    + exact Heq.
    + apply le_n_S. apply nat_sub_le.
Qed.

Lemma nat_mod_unique :
  forall a b q r, r < b -> a = q * b + r -> a mod b = r.
Proof.
  intros a b q r Hrb Ha.
  assert (Hb : 0 < b) by (apply nat_le_lt_trans with (m := r); [apply nat_le_0_l | exact Hrb]).
  destruct (nat_div_mod_spec a b Hb) as [Hdm Hmb].
  set (q' := a / b) in *.
  set (r' := a mod b) in *.
  rewrite Ha in Hdm.
  destruct (nat_lt_trichotomy q q') as [Hlt | [Heq | Hgt]].
  - exfalso.
    assert (H1 : q * b + r < S q * b).
    {
      simpl. rewrite (nat_add_comm b (q * b)).
      apply nat_add_lt_mono_l. exact Hrb.
    }
    assert (H2 : S q * b <= q' * b + r').
    {
      apply nat_le_trans with (m := q' * b).
      - apply nat_mul_le_mono_r. exact Hlt.
      - apply nat_le_add_r.
    }
    rewrite <- Hdm in H2.
    exact (nat_lt_not_le _ _ H1 H2).
  - rewrite Heq in Hdm.
    symmetry. eapply nat_add_cancel_l. exact Hdm.
  - exfalso.
    assert (H1 : q' * b + r' < S q' * b).
    {
      simpl. rewrite (nat_add_comm b (q' * b)).
      apply nat_add_lt_mono_l. exact Hmb.
    }
    assert (H2 : S q' * b <= q * b + r).
    {
      apply nat_le_trans with (m := q * b).
      - apply nat_mul_le_mono_r. exact Hgt.
      - apply nat_le_add_r.
    }
    rewrite Hdm in H2.
    exact (nat_lt_not_le _ _ H1 H2).
Qed.

(** ** Basic [list] Definitions and Lemmas *)

Fixpoint In {A : Type} (a : A) (l : list A) : Prop :=
  match l with
  | nil => False
  | b :: m => b = a \/ In a m
  end.

Inductive NoDup {A : Type} : list A -> Prop :=
| NoDup_nil : NoDup nil
| NoDup_cons : forall x l, ~ In x l -> NoDup l -> NoDup (x :: l).

Fixpoint filter {A : Type} (f : A -> bool) (l : list A) : list A :=
  match l with
  | nil => nil
  | x :: l' => if f x then x :: filter f l' else filter f l'
  end.

Fixpoint find {A : Type} (f : A -> bool) (l : list A) : option A :=
  match l with
  | nil => None
  | x :: l' => if f x then Some x else find f l'
  end.

Fixpoint existsb {A : Type} (f : A -> bool) (l : list A) : bool :=
  match l with
  | nil => false
  | x :: l' => f x || existsb f l'
  end.

Lemma in_map : forall {A B : Type} (f : A -> B) l x,
  In x l -> In (f x) (map f l).
Proof.
  intros A B f l x. induction l as [| a l IH]; simpl; intro H.
  - contradiction.
  - destruct H as [-> | H].
    + left; reflexivity.
    + right; apply IH; exact H.
Qed.

Lemma in_map_iff : forall {A B : Type} (f : A -> B) l y,
  In y (map f l) <-> exists x, f x = y /\ In x l.
Proof.
  intros A B f l y. induction l as [| a l IH]; simpl; split; intro H.
  - contradiction.
  - destruct H as [x [_ Hx]]. contradiction.
  - destruct H as [Heq | H].
    + exists a. split; [exact Heq | left; reflexivity].
    + destruct (proj1 IH H) as [x [Hfx Hx]].
      exists x. split; [exact Hfx | right; exact Hx].
  - destruct H as [x [Hfx [-> | Hx]]].
    + left; exact Hfx.
    + right; apply (proj2 IH). exists x. split; assumption.
Qed.

Lemma in_app_iff : forall {A : Type} (l1 l2 : list A) x,
  In x (l1 ++ l2) <-> In x l1 \/ In x l2.
Proof.
  intros A l1 l2 x. induction l1 as [| a l1 IH]; simpl; split; intro H.
  - right; exact H.
  - destruct H as [H | H]; [contradiction | exact H].
  - destruct H as [Heq | H].
    + left; left; exact Heq.
    + destruct (proj1 IH H) as [H1 | H2].
      * left; right; exact H1.
      * right; exact H2.
  - destruct H as [[Heq | H1] | H2].
    + left; exact Heq.
    + right; apply (proj2 IH); left; exact H1.
    + right; apply (proj2 IH); right; exact H2.
Qed.

Lemma Forall_forall : forall {A : Type} (P : A -> Prop) l,
  Forall P l <-> forall x, In x l -> P x.
Proof.
  intros A P l. induction l as [| a l IH]; split; intro H.
  - intros x Hx. contradiction.
  - constructor.
  - inversion H; subst. intros x [-> | Hx].
    + exact H2.
    + apply (proj1 IH H3). exact Hx.
  - constructor.
    + apply H. left; reflexivity.
    + apply (proj2 IH). intros x Hx. apply H. right; exact Hx.
Qed.

Lemma filter_In : forall {A : Type} (f : A -> bool) x l,
  In x (filter f l) <-> In x l /\ f x = true.
Proof.
  intros A f x l. induction l as [| a l IH]; simpl; split; intro H.
  - contradiction.
  - destruct H as [H _]. contradiction.
  - destruct (f a) eqn:E.
    + destruct H as [-> | H].
      * split; [left; reflexivity | exact E].
      * destruct (proj1 IH H) as [Hin Hfx].
        split; [right; exact Hin | exact Hfx].
    + destruct (proj1 IH H) as [Hin Hfx].
      split; [right; exact Hin | exact Hfx].
  - destruct H as [[-> | Hin] Hfx].
    + rewrite Hfx. left; reflexivity.
    + destruct (f a) eqn:E.
      * right. apply (proj2 IH). split; assumption.
      * apply (proj2 IH). split; assumption.
Qed.

Lemma find_some : forall {A : Type} (f : A -> bool) l x,
  find f l = Some x -> In x l /\ f x = true.
Proof.
  intros A f l x. induction l as [| a l IH]; simpl; intro H.
  - discriminate.
  - destruct (f a) eqn:E.
    + inversion H; subst. split; [left; reflexivity | exact E].
    + destruct (IH H) as [Hin Hfx]. split; [right; exact Hin | exact Hfx].
Qed.

Lemma find_none : forall {A : Type} (f : A -> bool) l,
  find f l = None -> forall x, In x l -> f x = false.
Proof.
  intros A f l. induction l as [| a l IH]; simpl; intros H x Hx.
  - contradiction.
  - destruct (f a) eqn:E; [discriminate |].
    destruct Hx as [-> | Hx].
    + exact E.
    + exact (IH H x Hx).
Qed.

Lemma find_none_iff : forall {A : Type} (f : A -> bool) l,
  find f l = None <-> forall x, In x l -> f x = false.
Proof.
  intros A f l. split.
  - apply find_none.
  - induction l as [| a l IH]; simpl; intro H.
    + reflexivity.
    + rewrite (H a (or_introl eq_refl)).
      apply IH. intros x Hx. apply H. right; exact Hx.
Qed.

Lemma existsb_exists : forall {A : Type} (f : A -> bool) l,
  existsb f l = true <-> exists x, In x l /\ f x = true.
Proof.
  intros A f l. induction l as [| a l IH]; simpl; split; intro H.
  - discriminate.
  - destruct H as [x [Hx _]]. contradiction.
  - destruct (f a) eqn:E.
    + exists a. split; [left; reflexivity | exact E].
    + destruct (proj1 IH H) as [x [Hx Hfx]].
      exists x. split; [right; exact Hx | exact Hfx].
  - destruct H as [x [[-> | Hx] Hfx]].
    + rewrite Hfx. reflexivity.
    + destruct (f a); [reflexivity |].
      apply (proj2 IH). exists x. split; assumption.
Qed.

Lemma NoDup_filter : forall {A : Type} (f : A -> bool) l,
  NoDup l -> NoDup (filter f l).
Proof.
  intros A f l Hnd. induction Hnd as [| x l Hnin Hnd IH]; simpl.
  - constructor.
  - destruct (f x).
    + constructor.
      * intro Hin. apply Hnin. exact (proj1 (proj1 (filter_In f x l) Hin)).
      * exact IH.
    + exact IH.
Qed.

Lemma NoDup_map_unique : forall {A B : Type} (f : A -> B) l x y,
  NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [| a l IH]; intros x y Hnd Hx Hy Hfeq; simpl in *.
  - contradiction.
  - inversion Hnd; subst.
    destruct Hx as [<- | Hx]; destruct Hy as [<- | Hy].
    + reflexivity.
    + exfalso. apply H1. rewrite Hfeq. apply in_map. exact Hy.
    + exfalso. apply H1. rewrite <- Hfeq. apply in_map. exact Hx.
    + exact (IH x y H2 Hx Hy Hfeq).
Qed.

Lemma map_ext_in : forall {A B : Type} (f g : A -> B) l,
  (forall x, In x l -> f x = g x) -> map f l = map g l.
Proof.
  intros A B f g l. induction l as [| a l IH]; simpl; intro H.
  - reflexivity.
  - f_equal.
    + apply H. left; reflexivity.
    + apply IH. intros x Hx. apply H. right; exact Hx.
Qed.

Lemma map_map : forall {A B C : Type} (f : A -> B) (g : B -> C) l,
  map g (map f l) = map (fun x => g (f x)) l.
Proof.
  intros A B C f g l. induction l as [| a l IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma nat_compare_refl : forall n, Nat.compare n n = Eq.
Proof.
  induction n as [| n IH]; simpl; [reflexivity | exact IH].
Qed.

Lemma nat_compare_eq : forall n m, Nat.compare n m = Eq -> n = m.
Proof.
  induction n as [| n IH]; intros [| m] H; simpl in H;
    try reflexivity; try discriminate.
  f_equal. apply IH. exact H.
Qed.

Lemma nat_compare_eq_iff : forall n m, Nat.compare n m = Eq <-> n = m.
Proof.
  intros n m; split; [apply nat_compare_eq | intros ->; apply nat_compare_refl].
Qed.

Lemma nat_compare_lt_iff : forall n m, Nat.compare n m = Lt <-> n < m.
Proof.
  induction n as [| n IH]; intros [| m]; simpl; split; intro H;
    try discriminate; try (inversion H; fail).
  - apply le_n_S. apply nat_le_0_l.
  - reflexivity.
  - apply le_n_S. apply IH. exact H.
  - apply IH. apply le_S_n. exact H.
Qed.

Lemma nat_compare_gt_iff : forall n m, Nat.compare n m = Gt <-> m < n.
Proof.
  induction n as [| n IH]; intros [| m]; simpl; split; intro H;
    try discriminate; try (inversion H; fail).
  - apply le_n_S. apply nat_le_0_l.
  - reflexivity.
  - apply le_n_S. apply IH. exact H.
  - apply IH. apply le_S_n. exact H.
Qed.

Lemma nat_compare_antisym : forall n m, Nat.compare m n = CompOpp (Nat.compare n m).
Proof.
  induction n as [| n IH]; intros [| m]; simpl;
    try reflexivity.
  apply IH.
Qed.

Lemma nat_compare_lt_trans :
  forall a b c, Nat.compare a b = Lt -> Nat.compare b c = Lt -> Nat.compare a c = Lt.
Proof.
  induction a as [| a IH]; intros [| b] [| c] Hab Hbc; simpl in *;
    try discriminate; try reflexivity.
  exact (IH b c Hab Hbc).
Qed.

(** * Core Identifiers and Overlay IP Addressing for Retrocomp Network (RCN) *)

Definition NodeId := nat.
Definition PubKey := nat.
Definition UnderlayAddr := nat.
Definition OverlayIP := nat.
Definition MLKEMPubKey := nat.
Definition MLKEMCommit := nat.

(** Data-plane transit modes. Including [CentralCoord] as an explicit third
    constructor ensures that [no_central_data_transit] is proved by genuine
    reachability induction over [Step] rather than a vacuous 2-constructor
    case split. *)
Inductive TransitMode : Type :=
| DirectP2P
| BlindRelay
| CentralCoord.

Definition ipv4 (a b c d : nat) : OverlayIP :=
  a * 16777216 + b * 65536 + c * 256 + d.

(** Corrected RFC1918 [10.0.0.0/8] overlay subnet predicates:
    - Service subnet:    [10.254.0.0/16]
    - Management subnet: [10.253.0.0/16]
    - Client subnet:     [10.128.0.0/10] (10.128.0.0 .. 10.191.255.255) *)

Definition is_service_ip (ip : OverlayIP) : Prop :=
  ipv4 10 254 0 0 <= ip < ipv4 10 255 0 0.

Definition is_mgmt_ip (ip : OverlayIP) : Prop :=
  ipv4 10 253 0 0 <= ip < ipv4 10 254 0 0.

Definition is_client_ip (ip : OverlayIP) : Prop :=
  ipv4 10 128 0 0 <= ip < ipv4 10 192 0 0.

Definition rpc_server_ip : OverlayIP := ipv4 10 254 254 254.
Definition dns_server_ip : OverlayIP := ipv4 10 254 254 253.

(** ** Exact Algebraic Identities for Power-of-2 IPv4 Multipliers

    We prove [65536 = 256 * 256], [8388608 = 128 * 65536], and
    [16777216 = 256 * 65536] algebraically on [Nat.of_uint] without ever
    expanding large literals into unary Peano form. *)

Lemma tail_add_eq : forall n m, Nat.tail_add n m = n + m.
Proof.
  induction n as [| n IH]; intros m; simpl.
  - reflexivity.
  - rewrite IH, nat_add_succ_r. reflexivity.
Qed.

Lemma tail_addmul_eq : forall r n m, Nat.tail_addmul r n m = r + n * m.
Proof.
  intros r n m. revert r. induction n as [| n IH]; intros r; simpl.
  - rewrite nat_add_0_r. reflexivity.
  - rewrite IH, tail_add_eq.
    rewrite (nat_add_comm m r), nat_add_assoc. reflexivity.
Qed.

Lemma tail_mul_eq : forall n m, Nat.tail_mul n m = n * m.
Proof. intros n m. unfold Nat.tail_mul. rewrite tail_addmul_eq. reflexivity. Qed.

(** Direct digit-by-digit decimal factorization of the three IPv4 constants. *)
Lemma eq_65536_dec : 65536 = 536 + 1000 * 65.
Proof.
  change 65536 with
    (Nat.of_uint (Decimal.D6 (Decimal.D5 (Decimal.D5 (Decimal.D3 (Decimal.D6 Decimal.Nil)))))).
  unfold Nat.of_uint.
  cbn [Nat.of_uint_acc].
  repeat rewrite tail_mul_eq.
  replace (10 * 0) with 0 by reflexivity.
  replace (S (S (S (S (S (S 0)))))) with 6 by reflexivity.
  replace (10 * 6) with 60 by reflexivity.
  replace (S (S (S (S (S 60))))) with 65 by reflexivity.
  change (S (S (S (S (S (10 * 65)))))) with (5 + 10 * 65).
  change (S (S (S (10 * (5 + 10 * 65))))) with (3 + 10 * (5 + 10 * 65)).
  change (S (S (S (S (S (S (10 * (3 + 10 * (5 + 10 * 65)))))))))
    with (6 + 10 * (3 + 10 * (5 + 10 * 65))).
  rewrite !nat_mul_add_distr_l, !nat_mul_assoc.
  replace (10 * 3) with 30 by reflexivity.
  replace (10 * 10) with 100 by reflexivity.
  replace (100 * 5) with 500 by reflexivity.
  replace (100 * 10) with 1000 by reflexivity.
  rewrite !nat_add_assoc.
  replace (6 + 30 + 500) with 536 by reflexivity.
  reflexivity.
Qed.

Lemma eq_65536 : 65536 = 256 * 256.
Proof.
  rewrite eq_65536_dec.
  assert (H256 : 256 * 256 = 16 * (16 * 256)).
  { rewrite nat_mul_assoc. reflexivity. }
  rewrite H256.
  assert (H1 : 16 * 256 = 96 + 1000 * 4) by reflexivity.
  rewrite H1, nat_mul_add_distr_l.
  assert (H2 : 16 * 96 = 536 + 1000 * 1) by reflexivity.
  rewrite H2.
  rewrite (nat_mul_assoc 16 1000 4), (nat_mul_comm 16 1000), <- (nat_mul_assoc 1000 16 4).
  assert (H3 : 16 * 4 = 64) by reflexivity.
  rewrite H3, <- nat_add_assoc, <- nat_mul_add_distr_l.
  reflexivity.
Qed.

Lemma eq_8388608_dec : 8388608 = 608 + 1000 * (388 + 1000 * 8).
Proof.
  change 8388608 with
    (Nat.of_uint (Decimal.D8 (Decimal.D3 (Decimal.D8 (Decimal.D8 (Decimal.D6 (Decimal.D0 (Decimal.D8 Decimal.Nil)))))))).
  unfold Nat.of_uint.
  cbn [Nat.of_uint_acc].
  repeat rewrite tail_mul_eq.
  replace (10 * 0) with 0 by reflexivity.
  replace (S (S (S (S (S (S (S (S 0)))))))) with 8 by reflexivity.
  replace (10 * 8) with 80 by reflexivity.
  replace (S (S (S 80))) with 83 by reflexivity.
  replace (10 * 83) with 830 by reflexivity.
  replace (S (S (S (S (S (S (S (S 830)))))))) with 838 by reflexivity.
  change (S (S (S (S (S (S (S (S (10 * 838))))))))) with (8 + 10 * 838).
  change (S (S (S (S (S (S (10 * (8 + 10 * 838)))))))) with (6 + 10 * (8 + 10 * 838)).
  change (S (S (S (S (S (S (S (S (10 * (10 * (6 + 10 * (8 + 10 * 838))))))))))))
    with (8 + 10 * (10 * (6 + 10 * (8 + 10 * 838)))).
  rewrite (nat_mul_assoc 10 10).
  assert (H100 : 10 * 10 = 100) by reflexivity; rewrite H100.
  rewrite (nat_mul_add_distr_l 100 6).
  rewrite nat_add_assoc.
  assert (H608 : 8 + 100 * 6 = 608) by reflexivity; rewrite H608.
  rewrite (nat_mul_assoc 100 10).
  assert (H1000 : 100 * 10 = 1000) by reflexivity; rewrite H1000.
  f_equal.
Qed.

Lemma eq_8388608 : 8388608 = 128 * 65536.
Proof.
  rewrite eq_8388608_dec, eq_65536_dec.
  rewrite (nat_mul_add_distr_l 128 536).
  assert (H128a : 128 * 536 = 32 * (4 * 536)) by (rewrite nat_mul_assoc; reflexivity).
  rewrite H128a.
  assert (H4 : 4 * 536 = 144 + 1000 * 2) by reflexivity.
  rewrite H4, (nat_mul_add_distr_l 32 144).
  assert (H32a : 32 * 144 = 608 + 1000 * 4) by reflexivity.
  rewrite H32a.
  rewrite (nat_mul_assoc 32 1000 2), (nat_mul_comm 32 1000), <- (nat_mul_assoc 1000 32 2).
  assert (H32b : 32 * 2 = 64) by reflexivity.
  rewrite H32b.
  rewrite (nat_mul_assoc 128 1000 65), (nat_mul_comm 128 1000), <- (nat_mul_assoc 1000 128 65).
  assert (H128b : 128 * 65 = 2 * (64 * 65)) by (rewrite nat_mul_assoc; reflexivity).
  rewrite H128b.
  assert (H64 : 64 * 65 = 160 + 1000 * 4) by reflexivity.
  rewrite H64, (nat_mul_add_distr_l 2 160).
  assert (H2a : 2 * 160 = 320) by reflexivity.
  rewrite H2a.
  rewrite (nat_mul_assoc 2 1000 4), (nat_mul_comm 2 1000), <- (nat_mul_assoc 1000 2 4).
  assert (H2b : 2 * 4 = 8) by reflexivity.
  rewrite H2b.
  rewrite <- (nat_add_assoc 608 (1000 * 4)).
  rewrite <- (nat_add_assoc 608 (1000 * 4 + 1000 * 64)).
  apply f_equal2; [reflexivity |].
  rewrite <- (nat_mul_add_distr_l 1000 4 64).
  rewrite <- (nat_mul_add_distr_l 1000 (4 + 64)).
  apply f_equal2; [reflexivity |].
  rewrite nat_add_assoc.
  assert (Hsum : 4 + 64 + 320 = 388) by reflexivity.
  rewrite Hsum.
  reflexivity.
Qed.

Lemma eq_16777216_dec : 16777216 = 216 + 1000 * (777 + 1000 * 16).
Proof.
  change 16777216 with
    (Nat.of_uint (Decimal.D1 (Decimal.D6 (Decimal.D7 (Decimal.D7 (Decimal.D7 (Decimal.D2 (Decimal.D1 (Decimal.D6 Decimal.Nil))))))))).
  unfold Nat.of_uint.
  cbn [Nat.of_uint_acc].
  repeat rewrite tail_mul_eq.
  replace (10 * 0) with 0 by reflexivity.
  replace (S 0) with 1 by reflexivity.
  replace (10 * 1) with 10 by reflexivity.
  replace (S (S (S (S (S (S 10)))))) with 16 by reflexivity.
  replace (10 * 16) with 160 by reflexivity.
  replace (S (S (S (S (S (S (S 160))))))) with 167 by reflexivity.
  change (S (S (S (S (S (S (S (10 * 167)))))))) with (7 + 10 * 167).
  change (S (S (S (S (S (S (S (10 * (7 + 10 * 167))))))))) with (7 + 10 * (7 + 10 * 167)).
  change (S (S (10 * (7 + 10 * (7 + 10 * 167))))) with (2 + 10 * (7 + 10 * (7 + 10 * 167))).
  change (S (10 * (2 + 10 * (7 + 10 * (7 + 10 * 167))))) with (1 + 10 * (2 + 10 * (7 + 10 * (7 + 10 * 167)))).
  change (S (S (S (S (S (S (10 * (1 + 10 * (2 + 10 * (7 + 10 * (7 + 10 * 167)))))))))))
    with (6 + 10 * (1 + 10 * (2 + 10 * (7 + 10 * (7 + 10 * 167))))).
  rewrite (nat_mul_add_distr_l 10 1).
  rewrite (nat_mul_assoc 10 10).
  assert (H100 : 10 * 10 = 100) by reflexivity; rewrite H100.
  rewrite (nat_mul_add_distr_l 100 2).
  rewrite (nat_mul_assoc 100 10).
  assert (H1000 : 100 * 10 = 1000) by reflexivity; rewrite H1000.
  rewrite !nat_add_assoc.
  assert (H216 : 6 + 10 * 1 + 100 * 2 = 216) by reflexivity; rewrite H216.
  apply f_equal2; [reflexivity |].
  apply f_equal2; [reflexivity |].
  assert (H167 : 167 = 7 + 10 * 16) by reflexivity; rewrite H167.
  rewrite (nat_mul_add_distr_l 10 7).
  rewrite (nat_mul_assoc 10 10), H100.
  rewrite (nat_mul_add_distr_l 100 7).
  rewrite (nat_mul_assoc 100 10 16), H1000.
  rewrite !nat_add_assoc.
  assert (H777 : 7 + 10 * 7 + 100 * 7 = 777) by reflexivity; rewrite H777.
  reflexivity.
Qed.

Lemma eq_16777216 : 16777216 = 256 * 65536.
Proof.
  assert (H256 : 256 = 2 * 128) by reflexivity; rewrite H256.
  rewrite <- nat_mul_assoc, <- eq_8388608.
  rewrite eq_16777216_dec, eq_8388608_dec.
  rewrite (nat_mul_add_distr_l 2 608).
  assert (H2_608 : 2 * 608 = 216 + 1000 * 1) by reflexivity; rewrite H2_608.
  rewrite (nat_mul_assoc 2 1000), (nat_mul_comm 2 1000), <- (nat_mul_assoc 1000 2).
  rewrite <- nat_add_assoc, <- nat_mul_add_distr_l.
  apply f_equal2; [reflexivity |].
  apply f_equal2; [reflexivity |].
  rewrite (nat_mul_add_distr_l 2 388).
  assert (H2_388 : 2 * 388 = 776) by reflexivity; rewrite H2_388.
  rewrite (nat_mul_assoc 2 1000 8), (nat_mul_comm 2 1000), <- (nat_mul_assoc 1000 2 8).
  assert (H2_8 : 2 * 8 = 16) by reflexivity; rewrite H2_8.
  rewrite nat_add_assoc.
  assert (H777 : 1 + 776 = 777) by reflexivity; rewrite H777.
  reflexivity.
Qed.

Lemma pos_65536 : 0 < 65536.
Proof.
  rewrite eq_65536.
  apply nat_le_lt_trans with (m := 0); [apply nat_le_refl |].
  change (256 * 256) with (S 255 + 255 * 256). apply le_n_S. apply nat_le_0_l.
Qed.

Lemma ipv4_0_0_mono_b : forall a b1 b2,
  b1 <= b2 -> ipv4 a b1 0 0 <= ipv4 a b2 0 0.
Proof.
  intros a b1 b2 Hb.
  unfold ipv4.
  simpl. rewrite !nat_add_0_r.
  apply nat_add_le_mono_l.
  apply nat_mul_le_mono_r.
  exact Hb.
Qed.

Lemma ipv4_within_slash16 : forall a b c d,
  c < 256 -> d < 256 ->
  ipv4 a b 0 0 <= ipv4 a b c d < ipv4 a (S b) 0 0.
Proof.
  intros a b c d Hc Hd.
  unfold ipv4.
  split.
  - simpl. rewrite !nat_add_0_r.
    rewrite <- nat_add_assoc.
    apply nat_le_add_r.
  - simpl (0 * 256). rewrite !nat_add_0_r.
    rewrite <- (nat_add_assoc (a * 16777216 + b * 65536)).
    rewrite <- (nat_add_assoc (a * 16777216)).
    apply nat_add_lt_mono_l.
    change (S b * 65536) with (65536 + b * 65536).
    rewrite (nat_add_comm 65536 (b * 65536)).
    apply nat_add_lt_mono_l.
    rewrite eq_65536.
    assert (Hc' : c <= 255) by (apply le_S_n; exact Hc).
    assert (Hd' : d <= 255) by (apply le_S_n; exact Hd).
    apply nat_le_lt_trans with (m := 255 * 256 + 255).
    + apply nat_add_le_mono; [apply nat_mul_le_mono_r; exact Hc' | exact Hd'].
    + unfold lt. rewrite nat_add_succ_r.
      change (S 255) with 256.
      rewrite nat_add_comm.
      change (256 + 255 * 256) with (256 * 256).
      apply nat_le_refl.
Qed.

(** ** Subnet Disjointness *)

Theorem service_mgmt_disjoint :
  forall ip, is_service_ip ip -> ~ is_mgmt_ip ip.
Proof.
  intros ip [Hsvc_lo _] [_ Hmgmt_hi].
  exact (nat_le_not_lt _ _ Hsvc_lo Hmgmt_hi).
Qed.

Theorem service_client_disjoint :
  forall ip, is_service_ip ip -> ~ is_client_ip ip.
Proof.
  intros ip [Hsvc_lo _] [_ Hcli_hi].
  assert (Hsep : ipv4 10 192 0 0 <= ipv4 10 254 0 0).
  { apply ipv4_0_0_mono_b. repeat constructor. }
  exact (nat_le_not_lt _ _ (nat_le_trans _ _ _ Hsep Hsvc_lo) Hcli_hi).
Qed.

Theorem mgmt_client_disjoint :
  forall ip, is_mgmt_ip ip -> ~ is_client_ip ip.
Proof.
  intros ip [Hmgmt_lo _] [_ Hcli_hi].
  assert (Hsep : ipv4 10 192 0 0 <= ipv4 10 253 0 0).
  { apply ipv4_0_0_mono_b. repeat constructor. }
  exact (nat_le_not_lt _ _ (nat_le_trans _ _ _ Hsep Hmgmt_lo) Hcli_hi).
Qed.

(** ** Well-Known Service Endpoints *)

Theorem rpc_is_service : is_service_ip rpc_server_ip.
Proof.
  unfold is_service_ip, rpc_server_ip.
  apply ipv4_within_slash16; repeat constructor.
Qed.

Theorem dns_is_service : is_service_ip dns_server_ip.
Proof.
  unfold is_service_ip, dns_server_ip.
  apply ipv4_within_slash16; repeat constructor.
Qed.

(** ** Formal Diagnosis of CIDR Bugs in [design.pdf] *)

(** A [/9] block has size [2^23 = 8388608]. The base address [10.127.0.0]
    is not divisible by [8388608], proving [10.127.0.0/9] is misaligned. *)
Theorem design_pdf_cidr_misaligned :
  ipv4 10 127 0 0 mod 8388608 <> 0.
Proof.
  assert (Hrem_lt : 127 * 65536 < 8388608).
  {
    rewrite eq_8388608.
    apply nat_mul_lt_mono_pos_r; [exact pos_65536 | repeat constructor].
  }
  assert (Heq : ipv4 10 127 0 0 = 20 * 8388608 + 127 * 65536).
  {
    unfold ipv4. simpl (0 * 256). rewrite !nat_add_0_r.
    rewrite eq_16777216, eq_8388608.
    rewrite !nat_mul_assoc.
    replace (10 * 256) with (20 * 128) by reflexivity.
    reflexivity.
  }
  rewrite (nat_mod_unique _ _ 20 (127 * 65536) Hrem_lt Heq).
  intro Hzero.
  assert (Hpos : 0 < 127 * 65536).
  {
    change 0 with (0 * 65536).
    apply nat_mul_lt_mono_pos_r; [exact pos_65536 | repeat constructor].
  }
  rewrite Hzero in Hpos.
  inversion Hpos.
Qed.

(** Using the upper [/9] ([10.128.0.0/9], spanning [10.128.0.0] to
    [10.255.255.255]) for client allocations collides with the service
    subnet [10.254.0.0/16] (including [rpc_server_ip]) and management
    subnet [10.253.0.0/16]. *)
Theorem design_pdf_upper_slash9_overlaps_service :
  (ipv4 10 128 0 0 <= rpc_server_ip < ipv4 11 0 0 0) /\
  is_service_ip rpc_server_ip.
Proof.
  split; [| exact rpc_is_service].
  destruct rpc_is_service as [Hlo Hhi].
  split.
  - apply nat_le_trans with (m := ipv4 10 254 0 0).
    + apply ipv4_0_0_mono_b. repeat constructor.
    + exact Hlo.
  - apply nat_lt_le_trans with (m := ipv4 10 255 0 0).
    + exact Hhi.
    + unfold ipv4. simpl (0 * 256). rewrite !nat_add_0_r.
      change 11 with (10 + 1).
      rewrite nat_mul_add_distr_r.
      change (1 * 16777216) with (16777216 + 0).
      rewrite nat_add_0_r.
      apply nat_add_le_mono_l.
      rewrite eq_16777216.
      apply nat_mul_le_mono_r.
      repeat constructor.
Qed.

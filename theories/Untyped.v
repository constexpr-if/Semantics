From Stdlib Require Import
  Utf8 Equivalence Morphisms.
From Corelib Require Import
  RelationClasses Basics Relation_Definitions.
From Paco Require Import
  paco.
From Semantics Require Import
  Fin Delay.
Import (notations) Delay.

Local Open Scope program_scope.

Inductive term (n : nat) : Type :=
| tmVar (x : Fin n)
| tmAbs (e : term (S n))
| tmApp (e1 e2 : term n).
Arguments tmVar {n} &.
Arguments tmAbs {n} &.
Arguments tmApp {n} &.

Declare Scope term_scope.
Delimit Scope term_scope with term.
Bind Scope term_scope with term.
Local Open Scope term_scope.

Declare Custom Entry term.
Notation "⟨ t ⟩" := t
  (at level 0, t custom term) : term_scope.
Notation "( t )" := t
  (in custom term at level 0, t custom term) : term_scope.
Notation "x" := x
  (in custom term at level 0, x constr at level 0) : term_scope.
Notation "'_'" := _
  (in custom term at level 0, only parsing) : term_scope.
Notation "$( x )" := x
  (in custom term at level 0, x constr, only parsing) : term_scope.
Notation "'#' n" := (tmVar n%inc)
  (in custom term at level 0, n constr at level 0) : term_scope.
Notation "'λ#' e" := (tmAbs e)
  (in custom term at level 200, e custom term at level 200) : term_scope.
Notation "e1 e2" := (tmApp e1 e2)
  (in custom term at level 10, left associativity) : term_scope.

Local Generalizable Variable m n o.

Definition ren := `(Fin m → Fin n).
Definition sub := `(Fin m → term n).

Definition ext `(ρ : ren m n) : ren (S m) (S n) :=
  λ x, match x with
  | incZ => incZ
  | incS x' => incS (ρ x')
  end.

Fixpoint rename `(ρ : ren m n) (e : term m) : term n :=
  match e with
  | ⟨#x⟩ => ⟨#(ρ x)⟩
  | ⟨λ# e'⟩ => ⟨λ# $(rename (ext ρ) e')⟩
  | ⟨e1 e2⟩ => ⟨$(rename ρ e1) $(rename ρ e2)⟩
  end.

Definition exts `(σ : sub m n) : sub (S m) (S n) :=
  λ x, match x with
  | incZ => ⟨#incZ⟩
  | incS x' => rename (n := S n) incS (σ x')
  end.
Notation "⇑ σ" := (exts σ)
  (at level 0, σ at level 0).

Reserved Notation "e [ σ ]"
  (in custom term at level 1, σ constr, left associativity).
Fixpoint subst `(σ : sub m n) (e : term m) : term n :=
  match e with
  | ⟨#x⟩ => σ x
  | ⟨λ# e'⟩ => ⟨λ# e'[⇑σ]⟩
  | ⟨e1 e2⟩ => ⟨e1[σ] e2[σ]⟩
  end
where "e [ σ ]" := (subst σ e) (in custom term) : term_scope.

Theorem rename_ext {m n} (ρ1 ρ2 : ren m n) :
  (∀ x, ρ1 x = ρ2 x) → ∀ e, rename ρ1 e = rename ρ2 e.
Proof.
  intros Hρeq e; revert n ρ1 ρ2 Hρeq.
  induction e as [m|m|m]; intros; cbn.
  - now rewrite Hρeq.
  - f_equal. apply IHe. intros [|x]; [reflexivity|]. cbn. f_equal. apply Hρeq.
  - f_equal.
    + apply IHe1, Hρeq.
    + apply IHe2, Hρeq.
Qed.

Theorem rename_id {n} (e : term n) :
  rename id e = id e.
Proof.
  induction e; cbn; cbv [id] in *.
  - reflexivity.
  - f_equal. rewrite <-IHe at 2. apply rename_ext. now intros [|x].
  - now f_equal.
Qed.

Theorem rename_rename {m n o} (ρ2 : ren n o) (ρ1 : ren m n) :
  ∀ e, rename ρ2 (rename ρ1 e) = rename (ρ2 ∘ ρ1) e.
Proof.
  intros e; revert n o ρ2 ρ1. induction e as [m|m|m]; intros; cbn.
  - reflexivity.
  - f_equal. rewrite IHe. apply rename_ext.
    intros [|x]; reflexivity.
  - now f_equal.
Qed.

Theorem subst_ext {m n} (σ1 σ2 : sub m n) :
  (∀ x, σ1 x = σ2 x) → ∀ e, ⟨e[σ1]⟩ = ⟨e[σ2]⟩.
Proof.
  intros Hσeq e; revert n σ1 σ2 Hσeq.
  induction e as [m|m|m]; intros; cbn.
  - apply Hσeq.
  - f_equal. apply IHe. intros [|x]; [reflexivity|]. cbn. now rewrite Hσeq.
  - f_equal.
    + apply IHe1, Hσeq.
    + apply IHe2, Hσeq.
Qed.

Theorem subst_id {n} (e : term n) :
  ⟨e[tmVar]⟩ = ⟨e⟩.
Proof.
  induction e; cbn.
  - reflexivity.
  - f_equal. rewrite <-IHe at 2. apply subst_ext.
    intros [|x]; reflexivity.
  - now rewrite IHe1, IHe2.
Qed.

Theorem rename_subst {m n o} (ρ : ren m n) (σ : sub n o) :
  ∀ e, ⟨$(rename ρ e)[σ]⟩ = ⟨e[σ ∘ ρ]⟩.
Proof.
  intros e; revert n o ρ σ. induction e as [m|m|m]; intros; cbn.
  - reflexivity.
  - f_equal. rewrite IHe. apply subst_ext.
    intros [|x]; reflexivity.
  - now f_equal.
Qed.

Theorem subst_rename {m n o} (σ : sub m n) (ρ : ren n o) :
  ∀ e, rename ρ ⟨e[σ]⟩ = ⟨e[λ x, rename ρ (σ x)]⟩.
Proof.
  intros e; revert n o σ ρ. induction e as [m|m|m]; intros; cbn.
  - reflexivity.
  - f_equal. rewrite IHe. apply subst_ext. intros [|x]; [reflexivity|].
    cbn. rewrite !rename_rename. now apply rename_ext.
  - now f_equal.
Qed.

Theorem subst_subst {m n o} (σ1 : sub m n) (σ2 : sub n o) :
  ∀ e, ⟨e[σ1][σ2]⟩ = ⟨e[λ x, ⟨$(σ1 x)[σ2]⟩]⟩.
Proof.
  intros e; revert n o σ1 σ2. induction e; intros; cbn.
  - reflexivity.
  - f_equal. rewrite IHe. apply subst_ext. intros [|x]; [reflexivity|].
    cbn. rewrite rename_subst, subst_rename. now apply subst_ext.
  - now f_equal.
Qed.

Definition scons {m n} (e : term n) (σ : sub m n) : sub (S m) n :=
  λ x, match x with
  | incZ => e
  | incS x' => σ x'
  end.
Infix "⋅" := scons (at level 60, right associativity).

Definition contract {n} (e1 : term (S n)) (e2 : term n) : term n :=
  ⟨e1[e2 ⋅ tmVar]⟩.

Reserved Notation "e ▹ᵦ e'" (at level 70, no associativity).
Inductive beta {n} : relation (term n) :=
| beta_abs e e' :
    e ▹ᵦ e' →
    ⟨λ# e⟩ ▹ᵦ ⟨λ# e'⟩
| beta_l e1 e1' e2 :
    e1 ▹ᵦ e1' →
    ⟨e1 e2⟩ ▹ᵦ ⟨e1' e2⟩
| beta_r e1 e2 e2' :
    e2 ▹ᵦ e2' →
    ⟨e1 e2⟩ ▹ᵦ ⟨e1 e2'⟩
| beta_red e1 e2 :
    ⟨(λ#e1) e2⟩ ▹ᵦ contract e1 e2
where "e ▹ᵦ e'" := (beta e e').

Theorem contract_subst {m n} : ∀ (e1 : term (S m)) (e2 : term m) (σ : sub m n),
  ⟨$(contract e1 e2)[σ]⟩ = contract ⟨e1[⇑σ]⟩ ⟨e2[σ]⟩.
Proof.
  intros. unfold contract. rewrite !subst_subst. apply subst_ext.
  intros [|x]; [reflexivity|]. cbn. rewrite rename_subst.
  rewrite <-subst_id at 1. apply subst_ext. now intros x'.
Qed.

Theorem subst_beta_Proper {m n} σ :
  Proper (@beta m ==> @beta n) (subst σ).
Proof.
  intros e e' H; revert n σ. induction H; intros; cbn.
  - apply beta_abs, IHbeta.
  - apply beta_l, IHbeta.
  - apply beta_r, IHbeta.
  - rewrite contract_subst. apply (beta_red ⟨e1 [⇑σ]⟩ ⟨e2[σ]⟩).
Qed.

Reserved Notation "e ▹ᵦ* e'" (at level 70, no associativity).
Inductive betas {n} : relation (term n) :=
| betas_refl {e} : e ▹ᵦ* e
| betas_step e e' e'' :
    e ▹ᵦ e' → e' ▹ᵦ* e'' →
    e ▹ᵦ* e''
where "e ▹ᵦ* e'" := (betas e e').

Instance betas_PreOrder {n} :
  PreOrder (@betas n).
Proof. split.
  - intros e. apply betas_refl.
  - intros e1 e2 e3 H12 H23. induction H12.
    + apply H23.
    + apply betas_step with e'; auto.
Qed.

Instance beta_betas_subrelation {n} :
  subrelation (@beta n) (@betas n).
Proof.
  intros e e' H. apply betas_step with e'.
  - apply H.
  - apply betas_refl.
Qed.

Instance subst_betas_Proper {m n} :
  ∀ σ : sub m n, Proper (betas ==> betas) (subst σ).
Proof.
  intros σ e e' Hbeta. induction Hbeta; intros.
  - reflexivity.
  - transitivity ⟨e'[σ]⟩.
    + apply beta_betas_subrelation, subst_beta_Proper, H.
    + apply IHHbeta.
Qed.

Reserved Notation "e ∥▹ e'" (at level 70, no associativity).
Inductive par {n} : term n → term n → Prop :=
| par_var x :
    ⟨#x⟩ ∥▹ ⟨#x⟩
| par_abs e e' :
    e ∥▹ e' →
    ⟨λ# e⟩ ∥▹ ⟨λ# e'⟩
| par_app e1 e1' e2 e2' :
    e1 ∥▹ e1' →
    e2 ∥▹ e2' →
    ⟨e1 e2⟩ ∥▹ ⟨e1' e2'⟩
| par_red e1 e1' e2 e2' :
    e1 ∥▹ e1' →
    e2 ∥▹ e2' →
    ⟨(λ# e1) e2⟩ ∥▹ contract e1' e2'
where "e ∥▹ e'" := (par e e').

Reserved Notation "e ∥▹* e'" (at level 70, no associativity).
Inductive pars {n} : term n → term n → Prop :=
| pars_refl {e} :
    e ∥▹* e
| pars_step {e e' e''} :
    e  ∥▹  e'  →
    e' ∥▹* e'' →
    e  ∥▹* e''
where "e ∥▹* e'" := (pars e e').

Fixpoint cd {n} (e : term n) : term n :=
  match e with
  | ⟨#x⟩ => ⟨#x⟩
  | ⟨λ# e'⟩ => ⟨λ# $(cd e')⟩
  | ⟨e1 e2⟩ =>
      match e1 with
      | ⟨λ# e1'⟩ => contract (cd e1') (cd e2)
      | _ => ⟨$(cd e1) $(cd e2)⟩
      end
  end.

Theorem par_abs_inv {n} : ∀ {e1 e2 : term (S n)},
  ⟨λ# e1⟩ ∥▹ ⟨λ# e2⟩ → e1 ∥▹ e2.
Proof.
  intros. now inversion H.
Qed.

Theorem par_refl {n} : ∀ {e : term n},
  e ∥▹ e.
Proof.
  intros e. induction e.
  - now apply par_var.
  - now apply par_abs.
  - now apply par_app.
Qed.

Theorem rename_contract {n m} : ∀ {ρ : ren n m} {e1 e2},
  rename ρ (contract e1 e2) = contract (rename (ext ρ) e1) (rename ρ e2).
Proof.
  intros. unfold contract.
  rewrite subst_rename, rename_subst. apply subst_ext.
  intros [|x]; reflexivity.
Qed.

Theorem rename_par_Proper {n m} : ∀ {ρ : ren n m},
  Proper (par ==> par) (rename ρ).
Proof.
  intros ρ e1 e2 H; revert m ρ.
  induction H; intros; cbn.
  - apply par_var.
  - now apply par_abs.
  - now apply par_app.
  - rewrite rename_contract. now apply par_red.
Qed.

Theorem subst_contract {n m} : ∀ {σ : sub n m} {e1 e2},
  ⟨$(contract e1 e2)[σ]⟩ = contract ⟨e1[⇑σ]⟩ ⟨e2[σ]⟩.
Proof.
  intros. unfold contract.
  rewrite !subst_subst. apply subst_ext.
  intros [|x]; [reflexivity|]. cbn.
  rewrite rename_subst. rewrite <-subst_id at 1.
  now apply subst_ext.
Qed.

Theorem subst_par_Proper {n m} :
  Proper (@pointwise_relation (Fin n) (term m) par ==> par ==> par) subst.
Proof.
  intros σ1 σ2 Hσ e1 e2 He; revert m σ1 σ2 Hσ; unfold pointwise_relation.
  induction He; intros.
  - apply Hσ.
  - apply par_abs, IHHe. intros [|x]; [apply par_refl|]; cbn.
    now apply rename_par_Proper.
  - apply par_app; [now apply IHHe1|now apply IHHe2].
  - rewrite subst_contract. apply par_red.
    + apply IHHe1. intros [|x]; [apply par_refl|]. cbn.
      now apply rename_par_Proper.
    + now apply IHHe2.
Qed.

Theorem par_cd {n} : ∀ e e' : term n,
  e ∥▹ e' → e' ∥▹ cd e.
Proof.
  intros. induction H; cbn.
  - apply par_var.
  - apply par_abs, IHpar.
  - destruct e1; cbn in *.
    + apply par_app; [apply IHpar1|apply IHpar2].
    + inversion H; subst; rename e' into e1'.
      apply par_abs_inv in H, IHpar1.
      now apply par_red.
    + apply par_app; [apply IHpar1|apply IHpar2].
  - unfold contract. apply subst_par_Proper.
    + intros [|x]; [apply IHpar2|apply par_refl].
    + apply IHpar1.
Qed.

Theorem par_diamond {n} : ∀ {e e1 e2 : term n},
  e ∥▹ e1 → e ∥▹ e2 → ∃ e3, e1 ∥▹ e3 ∧ e2 ∥▹ e3.
Proof.
  intros e e1 e2 H1 H2. exists (cd e). split; apply par_cd; assumption.
Qed.

Theorem par_strip {n} : ∀ {e e1 e2 : term n},
  e ∥▹ e1 → e ∥▹* e2 → ∃ e3, e1 ∥▹* e3 ∧ e2 ∥▹ e3.
Proof.
  intros e el er Hl Hr; revert el Hl.
  induction Hr as [e|e er err Hr Hrr IHpars]; intros; cbn.
  - exists el. split; [apply pars_refl|apply Hl].
  - destruct (par_diamond Hr Hl) as [e1[Hrl Hlr]].
    destruct (IHpars e1 Hrl) as [e1r [Hrlr Hrrl]].
    exists e1r. split.
    + apply (pars_step Hlr Hrlr).
    + apply Hrrl.
Qed.

Theorem par_confluence {n} : ∀ {e e1 e2 : term n},
  e ∥▹* e1 → e ∥▹* e2 → ∃ e3, e1 ∥▹* e3 ∧ e2 ∥▹* e3.
Proof.
  intros e el er eHl eHr. revert el eHl.
  induction eHr as [|e er err eHr erHr IHr]; intros; cbn.
  - exists el. split; [apply pars_refl|apply eHl].
  - destruct (par_strip eHr eHl) as [e1 [erHl elHr]].
    destruct (IHr e1 erHl) as [e1r [e1Hr errHl]].
    exists e1r. split; [apply (pars_step elHr e1Hr)|apply errHl].
Qed.

Theorem beta_par_subrelation {n} :
  subrelation (@beta n) (@par n).
Proof.
  intros e1 e2 H. induction H.
  - apply par_abs, IHbeta.
  - apply par_app; [apply IHbeta|apply par_refl].
  - apply par_app; [apply par_refl|apply IHbeta].
  - apply par_red; apply par_refl.
Qed.

Theorem betas_trans {n} : ∀ e1 e2 e3 : term n,
  e1 ▹ᵦ* e2 → e2 ▹ᵦ* e3 → e1 ▹ᵦ* e3.
Proof.
  intros e1 e2 e3 H12. induction H12.
  - auto.
  - intros. apply betas_step with e'; auto.
Qed.

Theorem betas_abs {n} : ∀ {e e' : term (S n)},
  e ▹ᵦ* e' → ⟨λ# e⟩ ▹ᵦ* ⟨λ# e'⟩.
Proof.
  intros. induction H.
  - apply betas_refl.
  - eapply betas_step.
    + apply beta_abs, H.
    + apply IHbetas.
Qed.

Theorem betas_app {n} : ∀ {e1 e1' e2 e2' : term n},
  e1 ▹ᵦ* e1' → e2 ▹ᵦ* e2' → ⟨e1 e2⟩ ▹ᵦ* ⟨e1' e2'⟩.
Proof.
  intros e1 e1' e2 e2' H1 H2. apply betas_trans with ⟨e1 e2'⟩.
  - induction H2 as [e2|e2 e2' e2''].
    + apply betas_refl.
    + apply betas_step with ⟨e1 e2'⟩.
      * apply beta_r, H.
      * apply IHbetas.
  - induction H1 as [e1|e1 e1' e1''].
    + apply betas_refl.
    + apply betas_step with ⟨e1' e2'⟩.
      * apply beta_l, H.
      * apply IHbetas.
Qed.

Theorem rename_beta_Proper {n m} : ∀ {ρ : ren n m},
  Proper (beta ==> beta) (rename ρ).
Proof.
  intros ρ e e' H. revert m ρ. induction H; intros; cbn.
  - now apply beta_abs.
  - now apply beta_l.
  - now apply beta_r.
  - rewrite rename_contract. now apply beta_red.
Qed.

Theorem rename_betas_Proper {n m} : ∀ {ρ : ren n m},
  Proper (betas ==> betas) (rename ρ).
Proof.
  intros ρ e e' H; revert m ρ. induction H; intros; cbn.
  - apply betas_refl.
  - apply betas_step with (rename ρ e').
    + now apply rename_beta_Proper.
    + now apply IHbetas.
Qed.

Theorem betas_subst {n m} : ∀ {σ1 σ2 : sub n m} {e},
  (∀ x, σ1 x ▹ᵦ* σ2 x) → ⟨e[σ1]⟩ ▹ᵦ* ⟨e[σ2]⟩.
Proof.
  intros. revert m σ1 σ2 H. induction e; intros; cbn.
  - rewrite H. apply betas_refl.
  - apply betas_abs, IHe. intros [|x]; cbn.
    + reflexivity.
    + now apply rename_betas_Proper.
  - apply betas_app.
    + now apply IHe1.
    + now apply IHe2.
Qed.

Theorem contract_betas_Proper {n} :
  Proper (betas ==> betas ==> betas) (@contract n).
Proof.
  intros e1 e1' H1 e2 e2' H2.
  apply betas_trans with (contract e1 e2').
  - clear e1' H1. unfold contract.
    apply betas_subst. intros [|x]; cbn.
    + apply H2.
    + apply betas_refl.
  - clear e2 H2. now apply subst_betas_Proper.
Qed.

Theorem par_betas {n} :
  subrelation (@par n) (@betas n).
Proof.
  intros e1 e2 Hpar. induction Hpar; intros; cbn.
  - constructor.
  - now apply betas_abs.
  - now apply betas_app.
  - eapply betas_step.
    + apply beta_red.
    + now apply contract_betas_Proper.
Qed.

Theorem betas_iff_pars {n} : ∀ {e e' : term n},
  e ▹ᵦ* e' ↔ e ∥▹* e'.
Proof. split; intros H.
  {
    induction H.
    - apply pars_refl.
    - apply (pars_step (e' := e')).
      + apply beta_par_subrelation, H.
      + apply IHbetas.
  }
  {
    induction H.
    - apply betas_refl.
    - apply betas_trans with e'.
      + now apply par_betas.
      + apply IHpars.
  }
Qed.

Theorem beta_confluence {n} : ∀ e e1 e2 : term n,
  e ▹ᵦ* e1 → e ▹ᵦ* e2 → ∃ e3, e1 ▹ᵦ* e3 ∧ e2 ▹ᵦ* e3.
Proof.
  intros e e1 e2 H1 H2. rewrite !betas_iff_pars in *.
  destruct (par_confluence H1 H2) as [e3[H13 H23]].
  exists e3; split; now rewrite betas_iff_pars.
Qed.

Inductive value {n} : term n → Prop :=
| value_var x : value ⟨#x⟩
| value_abs e : value ⟨λ# e⟩.

Theorem not_value_inv {n} (e : term n) :
  ¬value e → ∃ e1 e2, e = ⟨e1 e2⟩.
Proof.
  intros H. destruct e.
  - destruct H. constructor.
  - destruct H. constructor.
  - now exists e1, e2.
Qed.

Theorem value_dec {n} (e : term n) :
  value e ∨ ∃ e1 e2, e = ⟨e1 e2⟩.
Proof.
  destruct e.
  - left. constructor.
  - left. constructor.
  - right. apply not_value_inv. intros H. inversion H.
Qed.

Reserved Notation "e ▹ᵥ e'" (at level 70, no associativity).
Inductive cbv {n} : relation (term n) :=
| cbv_l {e1 e1' e2} :
    e1 ▹ᵥ e1' →
    ⟨e1 e2⟩ ▹ᵥ ⟨e1' e2⟩
| cbv_r {v e2 e2'} :
    value v → e2 ▹ᵥ e2' →
    ⟨v e2⟩ ▹ᵥ ⟨v e2'⟩
| cbv_beta {e v} :
    value v →
    ⟨(λ# e) v⟩ ▹ᵥ contract e v
where "e ▹ᵥ e'" := (cbv e e').

Theorem cbv_beta_subrelation {n} :
  subrelation (@cbv n) (@beta n).
Proof.
  intros e1 e2 H. induction H.
  - now apply beta_l.
  - now apply beta_r.
  - now apply beta_red.
Qed.

Fixpoint cbv_step {n} (e : term n) : option (term n) :=
  match e with
  | ⟨#_⟩ | ⟨λ# _⟩ => None
  | ⟨e1 e2⟩ =>
      match e1 with
      | ⟨#_⟩ => option_map (λ e2', ⟨e1 e2'⟩) (cbv_step e2)
      | ⟨λ# e1_⟩ =>
          match e2 with
          | ⟨#_⟩ | ⟨λ# _⟩ => Some (contract e1_ e2)
          | ⟨_ _⟩ => option_map (λ e2', ⟨e1 e2'⟩) (cbv_step e2)
          end
      | ⟨_ _⟩ => option_map (λ e1', ⟨e1' e2⟩) (cbv_step e1)
      end
  end.

(* Generated by: Claude Opus 5.5 *)
Theorem cbv_step_spec {n} :
  ∀ e e' : term n, cbv_step e = Some e' ↔ e ▹ᵥ e'.
Proof.
  intros e e'. split.
  - revert e'. induction e as [n x|n e1_ IH|n e1 IH1 e2 IH2]; intros e' H; cbn in H; try discriminate.
    destruct e1 as [x|e1_|e1a e1b].
    + destruct (cbv_step e2) eqn:E; cbn in H; inversion H; subst.
      apply cbv_r; [constructor|]. now apply IH2.
    + destruct e2 as [y|e2_|e2a e2b].
      * injection H as <-. apply cbv_beta. constructor.
      * injection H as <-. apply cbv_beta. constructor.
      * destruct (cbv_step ⟨e2a e2b⟩) eqn:E; cbn in H; inversion H; subst.
        apply cbv_r; [constructor|]. now apply IH2.
    + destruct (cbv_step ⟨e1a e1b⟩) eqn:E; cbn in H; inversion H; subst.
      apply cbv_l. now apply IH1.
  - intros H. induction H as [e1 e1' e2 H IH|v e2 e2' Hv H IH|e v Hv].
    + destruct e1 as [| |a b]; [inversion H|inversion H|].
      change (cbv_step ⟨⟨a b⟩ e2⟩) with (option_map (λ e1', ⟨e1' e2⟩) (cbv_step ⟨a b⟩)).
      now rewrite IH.
    + destruct e2 as [| |a b]; [inversion H|inversion H|].
      destruct Hv as [x|e].
      * change (cbv_step ⟨#x ⟨a b⟩⟩) with (option_map (λ e2', ⟨#x e2'⟩) (cbv_step ⟨a b⟩)).
        now rewrite IH.
      * change (cbv_step ⟨(λ# e) ⟨a b⟩⟩) with (option_map (λ e2', ⟨(λ# e) e2'⟩) (cbv_step ⟨a b⟩)).
        now rewrite IH.
    + now destruct Hv.
Qed.

Variant stuck := Stuck.

Definition cbv_eval {n} : term n → Delay.t (term n) :=
  Delay.iter (
    λ e, match cbv_step e with
    | None => Delay.ret (inr e)
    | Some e' => Delay.ret (inl e')
    end).

Reserved Notation "e ▹ᵥ* e'" (at level 70, no associativity).
Inductive cbvs {n} : relation (term n) :=
| cbvs_refl e :
    e ▹ᵥ* e
| cbvs_step e e' e'' :
    e ▹ᵥ e' → e' ▹ᵥ* e'' →
    e ▹ᵥ* e''
where "e ▹ᵥ* e'" := (cbvs e e').

Instance cbvs_Reflexive {n} :
  Reflexive (@cbvs n).
Proof. exact cbvs_refl. Qed.

Instance cbvs_Transitive {n} :
  Transitive (@cbvs n).
Proof.
  intros e e' e'' H H'. induction H; intros.
  - assumption.
  - apply cbvs_step with e'.
    + assumption.
    + apply IHcbvs, H'.
Qed.

Reserved Notation "e ⇓ v" (at level 70, no associativity).
Inductive bigstep {n} : relation (term n) :=
| bigstep_val {v} :
    value v →
    v ⇓ v
| bigstep_app {e1 e2} v1_ v2 v :
    e1 ⇓ ⟨λ# v1_⟩ → e2 ⇓ v2 → contract v1_ v2 ⇓ v →
    ⟨e1 e2⟩ ⇓ v
where "e ⇓ v" := (bigstep e v).

Theorem bigstep_value {n} {e v : term n} :
  e ⇓ v → value v.
Proof.
  intros. induction H.
  - assumption.
  - assumption.
Qed.

Theorem cbvs_l {n} (e1 v1 e2 : term n) :
  e1 ▹ᵥ* v1 → ⟨e1 e2⟩ ▹ᵥ* ⟨v1 e2⟩.
Proof.
  intros H. induction H.
  - constructor.
  - apply cbvs_step with ⟨e' e2⟩.
    + now apply cbv_l.
    + assumption.
Qed.

Theorem cbvs_r {n} (v1 e2 v2 : term n) :
  value v1 → e2 ▹ᵥ* v2 → ⟨v1 e2⟩ ▹ᵥ* ⟨v1 v2⟩.
Proof.
  intros Hv H. induction H.
  - constructor.
  - apply cbvs_step with ⟨v1 e'⟩.
    + apply (cbv_r Hv), H.
    + assumption.
Qed.

Theorem value_stuck {n} {v x : term n} :
  value v → ¬v ▹ᵥ x.
Proof.
  intros Hv H. inversion H; subst; inversion Hv.
Qed.

Theorem bigstep_app_inv {n} {e1 e2 v : term n} :
  ⟨e1 e2⟩ ⇓ v →
  ∃ v1_ v2, e1 ⇓ ⟨λ# v1_⟩ ∧ e2 ⇓ v2 ∧ contract v1_ v2 ⇓ v.
Proof.
  intros H. inversion H; subst.
  { inversion H0. }
  exists v1_, v2. repeat split; assumption.
Qed.

Theorem bigstep_val_inv {n} {v x : term n} :
  value v → v ⇓ x → v = x.
Proof.
  intros Hvalue H. inversion H; subst.
  - reflexivity.
  - inversion Hvalue.
Qed.

Theorem cbv_preserve_bigstep {n} {e e' v : term n} :
  e ▹ᵥ e' → (e ⇓ v ↔ e' ⇓ v).
Proof.
  intros H. split.
  - revert v. induction H as
    [ e1 e1' e2 He1 IHe1
    | v1 e2 e2' Hvalue1 He2 IHe2
    | e1_ v2 Hvalue2 ].
    + intros v H. destruct (bigstep_app_inv H) as [e1_[v2[Hv1[Hv2 Hv]]]].
      apply (bigstep_app e1_ v2).
      * now apply IHe1.
      * assumption.
      * assumption.
    + intros v H. destruct (bigstep_app_inv H) as [e1_[v2[Hv1[Hv2 Hv]]]].
      apply (bigstep_app e1_ v2).
      * assumption.
      * now apply IHe2.
      * assumption.
    + intros v H. destruct (bigstep_app_inv H) as [v1_[x[Hv1[Hv2 Hv]]]].
      pose proof (bigstep_val_inv Hvalue2 Hv2); clear Hvalue2 Hv2; subst.
      inversion Hv1; now subst.
  - revert v. induction H as
    [ e1 e1' e2 He1 IHe1
    | v1 e2 e2' Hvalue1 He2 IHe2
    | e1_ v2 Hvalue2 ].
    + intros v H. destruct (bigstep_app_inv H) as [e1_[v2[Hv1[Hv2 Hv]]]].
      apply (bigstep_app e1_ v2).
      * now apply IHe1.
      * assumption.
      * assumption.
    + intros v H. destruct (bigstep_app_inv H) as [e1_[v2[Hv1[Hv2 Hv]]]].
      apply (bigstep_app e1_ v2).
      * assumption.
      * now apply IHe2.
      * assumption.
    + intros v H. apply (bigstep_app e1_ v2).
      * apply bigstep_val, value_abs.
      * now apply bigstep_val.
      * assumption.
Qed.

Theorem bigstep_cbvs {n} (e v : term n) :
  e ⇓ v ↔ e ▹ᵥ* v ∧ value v.
Proof. split.
  - intros H. split. 2: apply (bigstep_value H).
    induction H.
    + constructor.
    + transitivity ⟨(λ# v1_) e2⟩.
      { now apply cbvs_l. }
      transitivity ⟨(λ# v1_) v2⟩.
      { apply cbvs_r. apply value_abs. assumption. }
      apply cbvs_step with (contract v1_ v2).
      { apply cbv_beta. apply (bigstep_value H0). }
      assumption.
  - intros [H Hv]. induction H.
    + now constructor.
    + specialize (IHcbvs Hv); clear Hv. clear H0.
      now apply (cbv_preserve_bigstep H).
Qed.

Theorem cbv_eval_observe {n} (e : term n) :
  Delay.observe (cbv_eval e)
  =
  match cbv_step e with
  | None => Delay.retF e
  | Some e' => Delay.tauF (cbv_eval e')
  end.
Proof.
  unfold cbv_eval. rewrite iter_unfold.
  now destruct (cbv_step e).
Qed.

Theorem cbv_eval_unfold {n} (e : term n) :
  cbv_eval e
  ≅
  match cbv_step e with
  | None => Delay.ret e
  | Some e' => Delay.tau (cbv_eval e')
  end.
Proof. Admitted.

Theorem cbv_eval_step {n} {e e' : term n} :
  e ▹ᵥ e' → cbv_eval e ≅ Delay.tau (cbv_eval e').
Proof. Admitted.

Theorem cbv_eval_spec {n} (e v : term n) :
  e ▹ᵥ* v ∧ value v ↔ cbv_eval e ≈ Delay.ret v ∧ value v.
Proof.
  split; intros [H Hvalue]; split. 2, 4: assumption.
  - induction H as [v|e e' e'' H H' IH].
    + rewrite (cbv_eval_unfold v). destruct v.
      * cbn. reflexivity.
      * cbn. reflexivity.
      * inversion Hvalue.
    + specialize (IH Hvalue). inversion H; subst.
      all: now rewrite (cbv_eval_step H), delay_eutt_dLater.
  - punfold H. unfold Delay.eutt_gen_ in H.
    remember (Delay.observe (cbv_eval e)) as o eqn:Ho.
    remember (Delay.observe (Delay.ret v)) as o' eqn:Ho'. cbn in Ho'.
    revert e Ho Ho'. induction H as [a|d1 d2 H|d1 o2 H IH|o1 d2 H IH];
      intros e Ho Ho'; try discriminate Ho'.
    + rewrite cbv_eval_observe in Ho. destruct (cbv_step e) as [e'|] eqn:E;
        try discriminate Ho.
      injection Ho as ->. injection Ho' as ->. reflexivity.
    + rewrite cbv_eval_observe in Ho. destruct (cbv_step e) as [e'|] eqn:E;
        try discriminate Ho.
      injection Ho as ->. apply cbvs_step with e'.
      * now apply cbv_step_spec.
      * now apply IH.
Qed.

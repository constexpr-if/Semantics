From Stdlib Require Import
  Utf8 Equivalence Morphisms.
From Corelib Require Import
  RelationClasses Basics Relation_Definitions.
From Semantics Require Import
  Fin.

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

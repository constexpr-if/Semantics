From Stdlib Require Import
  Utf8 Equivalence Morphisms.
From Paco Require Import
  paco.
From Semantics Require Import
  DoNotation.

Module Delay.
  Variant F (X : Type → Type) (A : Type) : Type :=
  | retF (a : A)
  | tauF (d : X A).
  Arguments retF {X A}.
  Arguments tauF {X A}.

  CoInductive t (A : Type) : Type := go { observe : F t A }.
  Arguments go {A}.
  Arguments observe {A}.

  Notation ret := (λ x, go (retF x)).
  Notation tau := (λ d, go (tauF d)).

  Section eq_def.
    Context {A : Type}
      (r : t A → t A → Prop).

    Variant eq_gen : F t A → F t A → Prop :=
    | eq_ret a : eq_gen (retF a) (retF a)
    | eq_tau d1 d2 : r d1 d2 → eq_gen (tauF d1) (tauF d2).
    Definition eq_gen_ := λ d1 d2, eq_gen (observe d1) (observe d2).
  End eq_def.

  Definition eq {A} : t A → t A → Prop :=
    paco2 eq_gen_ bot2.
  Hint Unfold eq : core.

  Section eutt_def.
    Context {A : Type}
      (r : t A → t A → Prop).

    Inductive eutt_gen : F t A → F t A → Prop :=
    | eutt_ret a : eutt_gen (retF a) (retF a)
    | eutt_tau d1 d2 : r d1 d2 → eutt_gen (tauF d1) (tauF d2)
    | eutt_l d1 o2 : eutt_gen (observe d1) o2 → eutt_gen (tauF d1) o2
    | eutt_r o1 d2 : eutt_gen o1 (observe d2) → eutt_gen o1 (tauF d2).
    Definition eutt_gen_ := λ d1 d2, eutt_gen (observe d1) (observe d2).
  End eutt_def.

  Definition eutt {A} : t A → t A → Prop :=
    paco2 eutt_gen_ bot2.
  Hint Unfold eutt : core.

  CoFixpoint fmap {A B} (f : A → B) (d : t A) : t B :=
    match observe d with
    | retF a => ret (f a)
    | tauF d' => tau (fmap f d')
    end.

  Definition bind {A B} (f : A → t B) : t A → t B :=
    cofix bind (d : t A) : t B :=
    match observe d with
    | retF a => f a
    | tauF d' => tau (bind d')
    end.

  CoFixpoint iter {A B} (f : A → t (A + B)) (a : A) : t B :=
    bind (λ fa : A + B, match fa with
    | inl a => tau (iter f a)
    | inr b => ret b
    end) (f a).
End Delay.
Import Delay.

Declare Scope delay_scope.
Delimit Scope delay_scope with delay.
Bind Scope delay_scope with Delay.t.
Local Open Scope delay_scope.

Infix "≅" := eq (at level 70, no associativity).
Infix "≈" := eutt (at level 70, no associativity).
Notation "d >>= f" := (bind f d)
  (at level 58, left associativity) : delay_scope.
Notation "';' x '<-' e B" := (e >>= (λ x, B))
  (in custom do_block) : delay_scope.

Theorem delay_observe_inj {A} {d1 d2 : Delay.t A} :
  observe d1 = observe d2 → d1 = d2.
Proof.
  intros. destruct d1 as [[a1|d1]], d2 as [[a2|d2]].
  2-3: discriminate.
  all: now injection H as ->.
Qed.

Theorem delay_eq_gen_mon {A} (r r' : Delay.t A → Delay.t A → Prop) {o1 o2} :
  (∀ d1 d2, r d1 d2 → r' d1 d2) →
  Delay.eq_gen r o1 o2 → Delay.eq_gen r' o1 o2.
Proof.
  intros LE IN. induction IN.
  - constructor.
  - constructor. eauto.
Qed.

Theorem delay_eq_gen__mon {A} :
  monotone2 (@eq_gen_ A).
Proof.
  intros d1 d2 r r' Heq Hr; cbv in r. destruct d1, d2.
  unfold eq_gen_; inversion Heq; cbn in *; subst; clear Heq;
  constructor; auto.
Qed.
Hint Resolve delay_eq_gen__mon : paco.

Theorem delay_eq_gen_mon_bot {A} {r : Delay.t A → Delay.t A → Prop} {o1 o2} :
  Delay.eq_gen bot2 o1 o2 → Delay.eq_gen r o1 o2.
Proof.
  intros. apply delay_eq_gen_mon with bot2.
  - contradiction.
  - assumption.
Qed.

Theorem delay_eq_inv {A} {d1 d2 : Delay.t A} :
  d1 ≅ d2 →
  match observe d1, observe d2 with
  | retF a, retF b => a = b
  | tauF d1', tauF d2' => d1' ≅ d2'
  | _, _ => False
  end.
Proof.
  intros H. punfold H. inversion_clear H.
  - reflexivity.
  - pclearbot. assumption.
Qed.

Theorem delay_eq_ret_inv {A} {a1 a2 : A} :
  ret a1 ≅ ret a2 → a1 = a2.
Proof. intros H%delay_eq_inv. assumption. Qed.

Theorem delay_eq_dLater_inv {A} {d1 d2 : Delay.t A} :
  tau d1 ≅ tau d2 → d1 ≅ d2.
Proof. intros H%delay_eq_inv. assumption. Qed.

Program Instance delay_eq_Equivalence {A} :
  Equivalence (@eq A).
Next Obligation.
  pcofix CIH. intros [[a|d]]; pfold; unfold eq_gen_; cbn.
  - constructor.
  - constructor. now right.
Qed. Next Obligation.
  pcofix CIH. intros d1 d2 Hd. pfold. punfold Hd. unfold eq_gen_ in *.
  destruct d1 as [[a1|d1]], d2 as [[a2|d2]]; cbn in *.
  - inversion_clear Hd. constructor.
  - inversion_clear Hd.
  - inversion_clear Hd.
  - inversion_clear Hd. pclearbot. constructor. right. apply CIH, H.
Qed. Next Obligation.
  pcofix CIH. intros [o1] [o2] [o3] H12 H23.
  pfold; punfold H12; punfold H23; unfold eq_gen_ in *; cbn in *.
  destruct o1 as [a1|d1], o2 as [a2|d2]; inversion_clear H12;
  destruct o3 as [d3|d3]; inversion_clear H23; constructor.
  right. pclearbot. now apply CIH with d2.
Qed.

Theorem delay_eq_gen_observe {A} {d1 d2 : Delay.t A} :
  Delay.eq_gen (upaco2 Delay.eq_gen_ bot2) (tauF d1) (tauF d2) →
  Delay.eq_gen (upaco2 Delay.eq_gen_ bot2) (observe d1) (observe d2).
Proof.
  intros H.
  remember (tauF d1) as o1 eqn:E1;
  remember (tauF d2) as o2 eqn:E2.
  induction H.
  - discriminate.
  - pclearbot. injection E1 as ->; injection E2 as ->. punfold H.
Qed.

Theorem delay_fmap_eq_Proper {A B} {f : A → B} :
  Proper (eq ==> eq) (fmap f).
Proof.
  pcofix CIH; intros [[a1|d1]] [[a2|d2]] Hd;
  pfold; punfold Hd; inversion_clear Hd.
  - constructor.
  - pclearbot. constructor. right. apply CIH, H.
Qed.

Theorem delay_fmap_id {A} :
  ∀ d : t A, fmap id d ≅ d.
Proof. pcofix CIH.
  intros [[a|d]]; pfold; cbn.
  - constructor.
  - constructor. now right.
Qed.

Theorem delay_fmap_compose {A B C} (g : B → C) (f : A → B):
  ∀ d : t A, fmap (g ∘ f) d ≅ fmap g (fmap f d).
Proof.
  pcofix CIH; pfold; intros [[a|d]]; cbn.
  - constructor.
  - constructor; now right.
Qed.

Theorem observe_fmap {A B} (f : A → B) (d : Delay.t A) :
  observe (Delay.fmap f d)
  =
  match observe d with
  | retF a => retF (f a)
  | tauF d' => tauF (Delay.fmap f d')
  end.
Proof. destruct d as [[a|d]]; reflexivity. Qed.

Theorem delay_observe_bind {A B} (f : A → Delay.t B) (d : Delay.t A) :
  observe (bind f d)
  =
  match observe d with
  | retF a => observe (f a)
  | tauF d' => tauF (bind f d')
  end.
Proof. destruct d as [[a|d]]; reflexivity. Qed.

Theorem delay_bind_delay_eq_Proper {A B} {f : A → t B} :
  Proper (eq ==> eq) (bind f).
Proof.
  pcofix CIH. intros [[a1|d1]] [[a2|d2]] Hd; pinversion Hd; subst.
  - apply (paco2_mon (r := bot2)).
    assert (bind f (ret a2) ≅ bind f (ret a2)) by reflexivity.
    apply H. intros ? ? [].
  - pfold. constructor. right. apply CIH, H1.
Qed.

Theorem delay_bind_l {A B} (f : A → t B) (a : A) :
  bind f (ret a) ≅ f a.
Proof.
  assert (f a ≅ f a) by reflexivity. punfold H.
Qed.

Theorem delay_bind_r {A} (d : t A) :
  bind ret d ≅ d.
Proof. revert d; pcofix CIH; pfold.
  destruct d as [[a|d]]; cbn.
  - constructor.
  - constructor. now right.
Qed.

Theorem delay_bind_assoc {A B C}
    (g : B → t C) (f : A → t B) (d : t A) :
  bind g (bind f d) ≅ bind (λ x, bind g (f x)) d.
Proof. revert g f d; pcofix CIH; intros g f [[a|d]].
  - apply (paco2_mon _ (r := bot2)); [| intros ? ? []].
    assert (bind g (f a) ≅ bind g (f a)) by reflexivity.
    punfold H.
  - pfold. constructor. right. apply CIH.
Qed.

Theorem delay_eutt_gen_mon {A} (r r' : Delay.t A → Delay.t A → Prop) {o1 o2} :
  (∀ d1 d2, r d1 d2 → r' d1 d2) →
  Delay.eutt_gen r o1 o2 → Delay.eutt_gen r' o1 o2.
Proof.
  intros LE IN. induction IN.
  - constructor.
  - constructor. eauto.
  - constructor. assumption.
  - constructor. assumption.
Qed.

Theorem delay_eutt_gen__mon {A} :
  monotone2 (@eutt_gen_ A).
Proof.
  intros [o1] [o2] r r' Hr H. unfold eutt_gen_ in *; cbn in *.
  induction Hr.
  - constructor.
  - constructor; apply H, H0.
  - constructor; apply IHHr.
  - constructor; apply IHHr.
Qed.
Hint Resolve delay_eutt_gen__mon : paco.

Theorem delay_eutt_gen_l_inv {A} (d : t A) o :
  eutt_gen (upaco2 eutt_gen_ bot2) (tauF d) o →
  eutt_gen (upaco2 eutt_gen_ bot2) (observe d) o.
Proof.
  intros H. remember (tauF d) as o' eqn:E. revert d E.
  induction H; intros d E; inversion E; subst.
  - constructor. pclearbot. punfold H.
  - exact H.
  - constructor; apply IHeutt_gen; reflexivity.
Qed.

Theorem delay_eutt_gen_r_inv {A} (d : t A) o :
  eutt_gen (upaco2 eutt_gen_ bot2) o (tauF d) →
  eutt_gen (upaco2 eutt_gen_ bot2) o (observe d).
Proof.
  intros H. remember (tauF d) as o' eqn:E. revert d E.
  induction H; intros d E; inversion E; subst.
  - constructor. pclearbot. punfold H.
  - constructor; apply IHeutt_gen; reflexivity.
  - exact H.
Qed.

Theorem delay_eutt_inv {A} {d1 d2 : Delay.t A} :
  d1 ≈ d2 →
  match observe d1, observe d2 with
  | retF a1, retF a2 => a1 = a2
  | retF a1, tauF d2' => ret a1 ≈ d2'
  | tauF d1', retF a2 => d1' ≈ ret a2
  | tauF d1', tauF d2' => d1' ≈ d2'
  end.
Proof.
  intros. punfold H. unfold eutt_gen_ in H.
  destruct (observe d1) as [a1|d1'], (observe d2) as [a2|d2'].
  - inversion_clear H. reflexivity.
  - pfold. apply delay_eutt_gen_r_inv. assumption.
  - pfold. apply delay_eutt_gen_l_inv. assumption.
  - pfold. apply delay_eutt_gen_r_inv, delay_eutt_gen_l_inv. assumption.
Qed.

Theorem delay_eutt_ret_inv {A} {a1 a2 : A} :
  ret a1 ≈ ret a2 → a1 = a2.
Proof. now intros H%delay_eutt_inv. Qed.

Theorem delay_eutt_dLater_inv {A} {d1 d2 : Delay.t A} :
  tau d1 ≈ tau d2 → d1 ≈ d2.
Proof. now intros H%delay_eutt_inv. Qed.

#[local]
Instance delay_eutt_Reflexive {A} :
  Reflexive (@eutt A).
Proof.
  pcofix CIH. intros [[a|d]]; pfold; cbn.
  - constructor.
  - constructor. now right.
Qed.

Theorem delay_eutt_gen_symmetry {A} {r r' : Delay.t A → Delay.t A → Prop} o1 o2 :
  (∀ d1 d2, r d1 d2 → r' d2 d1) →
  Delay.eutt_gen r o1 o2 → Delay.eutt_gen r' o2 o1.
Proof.
  intros Hr H. induction H.
  - constructor.
  - constructor. eauto.
  - constructor. assumption.
  - constructor. assumption.
Qed.

#[local]
Instance delay_eutt_Symmetric {A} :
  Symmetric (@eutt A).
Proof.
  pcofix CIH; pfold; unfold eutt_gen_.
  intros d1 d2 Hd. punfold Hd; induction Hd; subst; cbn.
  - constructor.
  - constructor. pclearbot. right. apply CIH, H.
  - constructor; apply IHHd.
  - constructor; apply IHHd.
Qed.

Theorem delay_eutt_gen_trans_now {A} (o1 o2 : F t A) a :
  eutt_gen (upaco2 eutt_gen_ bot2) o2 (retF a) →
  eutt_gen (upaco2 eutt_gen_ bot2) o1 o2 →
  eutt_gen (upaco2 eutt_gen_ bot2) o1 (retF a).
Proof.
  intros H23. remember (retF a) as o3 eqn:Heq3. revert o1.
  induction H23; intros; inversion Heq3; subst.
  - apply H.
  - apply IHeutt_gen.
    + reflexivity.
    + apply delay_eutt_gen_r_inv, H.
Qed.

#[local]
Instance delay_eutt_Transitive {A} :
  Transitive (@eutt A).
Proof.
  pcofix CIH. intros [o1] [o2] [o3] H12 H23.
  punfold H12; unfold eutt_gen_ in H12; cbn in H12; induction H12.
  - pfold. apply (delay_eutt_gen__mon _ _ (upaco2 eutt_gen_ bot2)); punfold H23.
    intros d1 d2 H. pclearbot. right. apply CIH with d1; [reflexivity|].
    apply H.
  - pclearbot. destruct o3 as [a3|d3].
    + pfold. constructor. eapply delay_eutt_gen__mon.
      unfold eutt_gen_. cbn. apply delay_eutt_gen_trans_now with (observe d2).
      * punfold H23. apply delay_eutt_gen_l_inv in H23. cbn in H23. apply H23.
      * punfold H.
      * clear CIH a3 d1 d2 H H23.
        intros d1 d2 H. pclearbot. left. eapply paco2_mon. apply H.
        intros ? ? [].
    + pfold. constructor. right. apply (CIH _ _ _ H).
      punfold H23. apply delay_eutt_gen_l_inv, delay_eutt_gen_r_inv in H23.
      pfold. apply H23.
  - pfold. specialize (IHeutt_gen H23). punfold IHeutt_gen.
    constructor; apply IHeutt_gen.
  - punfold H23. apply delay_eutt_gen_l_inv in H23. apply IHeutt_gen. pfold.
    apply H23.
Qed.

Program Instance delay_eutt_Equivalence {A} :
  Equivalence (@eutt A).

Theorem delay_eutt_dLater {A} (d : Delay.t A) :
  tau d ≈ d.
Proof.
  pfold. constructor.
  pose proof (delay_eutt_Reflexive d). punfold H.
Qed.

Instance delay_eutt_delay_eq_subrelation {A} :
  subrelation (@eq A) (@eutt A).
Proof.
  pcofix CIH.
  intros [o1] [o2] Hd.
  punfold Hd; unfold eq_gen_ in Hd; cbn in Hd. destruct Hd.
  - pfold. constructor.
  - pclearbot. pfold. constructor. right. apply CIH, H.
Qed.

Instance delay_fmap_eutt_Proper {A B} :
  Proper (pointwise_relation _ Logic.eq ==> Delay.eutt ==> Delay.eutt) (@Delay.fmap A B).
Proof. pcofix CIH.
  intros f1 f2 Hf [[a1|d1]] [[a2|d2]] Hd%delay_eutt_inv; cbn in *.
  all: pfold; unfold eutt_gen_; cbn.
  - subst. rewrite Hf. constructor.
  - rewrite Hf. constructor. rewrite observe_fmap.
    destruct d2 as [[a2|d2]]; cbn.
    + apply delay_eutt_ret_inv in Hd. subst. constructor.
    + admit.
  - admit.
  - admit.
Admitted.

Module KDelay.
  Definition t (A B : Type) : Type :=
    A → Delay.t B.
  Definition eq {A B} : t A B → t A B → Prop :=
    λ h1 h2, ∀ a, h1 a ≈ h2 a.
  Definition id_ {A} : t A A := λ a, ret a.
  Definition cat {A B C} (h : t A B) (k : t B C) : t A C :=
    λ a, h a >>= k.
  Definition case_ {A B C} (h : t A C) (k : t B C) : t (A + B) C :=
    λ x, match x with
    | inl a => h a
    | inr b => k b
    end.
  Definition inl_ {A B} : t A (A + B) :=
    λ a, id_ (inl a).
  Definition inr_ {A B} : t B (A + B) :=
    λ b, id_ (inr b).
  Definition pure {A B} (f : A → B) : t A B :=
    λ a, id_ (f a).

End KDelay.
Import KDelay.

Infix "≈^" := KDelay.eq (at level 70, no associativity) : delay_scope.

Infix ">>>" := KDelay.cat (at level 50, left associativity) : delay_scope.

Local Instance kdelay_eq_Reflexive {A B} :
  Reflexive (@KDelay.eq A B).
Proof. now intros ? ?. Qed.

Local Instance kdelay_eq_Symmetric {A B} :
  Symmetric (@KDelay.eq A B).
Proof. intros h k H a. symmetry. eauto. Qed.

Local Instance kdelay_eq_Transitive {A B} :
  Transitive (@KDelay.eq A B).
Proof.
  intros h1 h2 h3 H12 H23 a.
  transitivity (h2 a); eauto.
Qed.

Program Instance kdelay_Equivalence {A B} :
  Equivalence (@KDelay.eq A B).

Theorem kdelay_cat_id_l {A B} (f : KDelay.t A B) :
  (id_ >>> f) ≈^ f.
Proof.
  intros a. unfold cat, id_.
  now rewrite delay_bind_l.
Qed.

Theorem kdelay_cat_id_r {A B} (f : KDelay.t A B) :
  (f >>> id_) ≈^ f.
Proof.
  intros a. unfold cat, id_.
  now rewrite delay_bind_r.
Qed.

Theorem kdelay_cat_assoc {A B C D}
    (f : KDelay.t A B) (g : KDelay.t B C) (h : KDelay.t C D) :
  f >>> g >>> h ≈^ f >>> (g >>> h).
Proof.
  intros a. unfold cat.
  now rewrite delay_bind_assoc.
Qed.

Theorem kdelay_pure_cat_compose {A B C} (f : A → B) (g : B → C) :
  pure f >>> pure g ≈^ pure (g ∘ f).
Proof.
  intros a. pfold. constructor.
Qed.

Theorem kdelay_inl_beta {A B C} (h : KDelay.t A C) (k : KDelay.t B C) :
  inl_ >>> case_ h k ≈^ h.
Proof.
  intros a. unfold cat, inl_, id_.
  now rewrite delay_bind_l.
Qed.

Theorem kdelay_inr_beta {A B C} (h : KDelay.t A C) (k : KDelay.t B C) :
  inr_ >>> case_ h k ≈^ k.
Proof.
  intros a. unfold cat, inr_, id_.
  now rewrite delay_bind_l.
Qed.

Instance kdelay_case_Proper {A B C} :
  Proper (KDelay.eq ==> KDelay.eq ==> KDelay.eq) (@case_ A B C).
Proof.
  intros h1 h2 Hh k1 k2 Hk [a|b]; cbn.
  - apply Hh.
  - apply Hk.
Qed.

Theorem kdelay_eta {A B C} (f : KDelay.t (A + B) C) :
  f ≈^ case_ (inl_ >>> f) (inr_ >>> f).
Proof.
  intros [a|b]; cbn; unfold cat, inl_, inr_, id_.
  all: now rewrite delay_bind_l.
Qed.

Theorem kdelay_case_unique {A B C}
    (f : KDelay.t (A + B) C) (h : KDelay.t A C) (k : KDelay.t B C) :
  (inl_ >>> f ≈^ h) ∧ (inr_ >>> f ≈^ k) → f ≈^ case_ h k.
Proof.
  intros [Hl Hr]. rewrite <- Hl, <- Hr.
  apply kdelay_eta.
Qed.

Theorem iter_unfold {A B} {f : A → Delay.t (A + B)} {a : A} :
  iter f a
  =
  (f a) >>= (λ fa, match fa with
  | inl a => tau (iter f a)
  | inr b => ret b
  end).
Proof. apply delay_observe_inj. reflexivity. Qed.

Theorem delay_iter_fixedpoint {A B} (f : KDelay.t A (A + B)) :
  iter f ≈^ f >>> case_ (iter f) id_.
Proof. Admitted.

Theorem delay_iter_natural {A B C} (f : KDelay.t A (A + B)) (g : KDelay.t B C) :
  iter f >>> g ≈^ iter (f >>> case_ inl_ (g >>> inr_)).
Proof. Admitted.

Theorem delay_iter_dinatural {A B C} (f : KDelay.t A (B + C)) (g : KDelay.t B (A + C)) :
  iter (f >>> case_ g inr_) ≈^ f >>> case_ (iter (g >>> case_ f inr_)) id_.
Proof. Admitted.

Theorem delay_iter_codiagonal {A B} (f : KDelay.t A (A + (A + B))) :
  iter (iter f) ≈^ iter (f >>> case_ inl_ id_).
Proof. Admitted.

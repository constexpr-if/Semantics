From Stdlib Require Import
  Utf8 Equivalence Morphisms.
From Paco Require Import
  paco.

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

Infix "≅" := eq (at level 70, no associativity).
Infix "≈" := eutt (at level 70, no associativity).

Theorem delay_eq_gen__mon {A} :
  monotone2 (@eq_gen_ A).
Proof.
  intros d1 d2 r r' Heq Hr; cbv in r. destruct d1, d2.
  unfold eq_gen_; inversion Heq; cbn in *; subst; clear Heq;
  constructor; auto.
Qed.
Hint Resolve delay_eq_gen__mon : paco.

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

#[local]
Instance delay_eutt_Reflexive {A} :
  Reflexive (@eutt A).
Proof.
  pcofix CIH. intros [[a|d]]; pfold; cbn.
  - constructor.
  - constructor. now right.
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

Instance delay_eutt_delay_eq_subrelation {A} :
  subrelation (@eq A) (@eutt A).
Proof.
  pcofix CIH.
  intros [o1] [o2] Hd.
  punfold Hd; unfold eq_gen_ in Hd; cbn in Hd. destruct Hd.
  - pfold. constructor.
  - pclearbot. pfold. constructor. right. apply CIH, H.
Qed.

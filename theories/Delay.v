From Stdlib Require Import
  Utf8 Equivalence Morphisms.
From Paco Require Import
  paco.

Variant delayF (X : Type → Type) (A : Type) : Type :=
| dNowF (a : A)
| dLaterF (d : X A).
Arguments dNowF {X A}.
Arguments dLaterF {X A}.

CoInductive delay (A : Type) : Type := go { observe : delayF delay A }.
Arguments go {A}.
Arguments observe {A}.

Notation dNow := (λ x, go (dNowF x)).
Notation dLater := (λ d, go (dLaterF d)).

Section StrongDelayEquivalenceDefinition.
  Context {A : Type}
    (r : delay A → delay A → Prop).

  Variant sdeq_gen : delayF delay A → delayF delay A → Prop :=
  | sdeq_now a : sdeq_gen (dNowF a) (dNowF a)
  | sdeq_later d1 d2 : r d1 d2 → sdeq_gen (dLaterF d1) (dLaterF d2).
  Definition sdeq_gen_ := λ d1 d2, sdeq_gen (observe d1) (observe d2).
End StrongDelayEquivalenceDefinition.

Definition sdeq {A} : delay A → delay A → Prop :=
  paco2 sdeq_gen_ bot2.
Hint Unfold sdeq : core.
Infix "≅" := sdeq (at level 70, no associativity).

Theorem sdeq_gen_mon {A} :
  monotone2 (@sdeq_gen_ A).
Proof.
  intros d1 d2 r r' Hsdeq Hr; cbv in r. destruct d1, d2.
  unfold sdeq_gen_; inversion Hsdeq; cbn in *; subst; clear Hsdeq;
  constructor; auto.
Qed.
Hint Resolve sdeq_gen_mon : paco.

Program Instance sdeq_Equivalence {A} :
  Equivalence (@sdeq A).
Next Obligation.
  pcofix CIH. intros [[a|d]]; pfold; unfold sdeq_gen_; cbn.
  - apply sdeq_now.
  - apply sdeq_later. now right.
Qed. Next Obligation.
  pcofix CIH. intros d1 d2 Hd. pfold. punfold Hd. unfold sdeq_gen_ in *.
  destruct d1 as [[a1|d1]], d2 as [[a2|d2]]; cbn in *.
  - inversion_clear Hd. constructor.
  - inversion_clear Hd.
  - inversion_clear Hd.
  - inversion_clear Hd. pclearbot. constructor. right. apply CIH, H.
Qed. Next Obligation.
  pcofix CIH. intros [o1] [o2] [o3] H12 H23.
  pfold; punfold H12; punfold H23; unfold sdeq_gen_ in *; cbn in *.
  destruct o1 as [a1|d1], o2 as [a2|d2]; inversion_clear H12;
  destruct o3 as [d3|d3]; inversion_clear H23; constructor.
  right. pclearbot. now apply CIH with d2.
Qed.

CoFixpoint delay_fmap {A B} (f : A → B) (d : delay A) : delay B :=
  match observe d with
  | dNowF a => dNow (f a)
  | dLaterF d' => dLater (delay_fmap f d')
  end.

Theorem delay_fmap_Proper {A B} {f : A → B} :
  Proper (sdeq ==> sdeq) (delay_fmap f).
Proof.
  pcofix CIH; intros [[a1|d1]] [[a2|d2]] Hd;
  pfold; punfold Hd; inversion_clear Hd.
  - apply sdeq_now.
  - pclearbot. apply sdeq_later. right. apply CIH, H.
Qed.

Theorem delay_fmap_id {A} :
  ∀ d : delay A, delay_fmap id d ≅ d.
Proof. pcofix CIH.
  intros [[a|d]]; pfold; cbn.
  - apply sdeq_now.
  - apply sdeq_later. now right.
Qed.

Theorem delay_fmap_compose {A B C} (g : B → C) (f : A → B):
  ∀ d : delay A, delay_fmap (g ∘ f) d ≅ delay_fmap g (delay_fmap f d).
Proof.
  pcofix CIH; pfold; intros [[a|d]]; cbn.
  - apply sdeq_now.
  - apply sdeq_later; now right.
Qed.

Definition delay_bind {A B} (f : A → delay B) : delay A → delay B :=
  cofix bind (d : delay A) : delay B :=
  match observe d with
  | dNowF a => f a
  | dLaterF d' => dLater (bind d')
  end.

Theorem delay_bind_Proper {A B} {f : A → delay B} :
  Proper (sdeq ==> sdeq) (delay_bind f).
Proof.
  pcofix CIH. intros [[a1|d1]] [[a2|d2]] Hd; pinversion Hd; subst.
  - apply (paco2_mon (r := bot2)).
    assert (delay_bind f (dNow a2) ≅ delay_bind f (dNow a2)) by reflexivity.
    apply H. intros ? ? [].
  - pfold. apply sdeq_later. right. apply CIH, H1.
Qed.

Theorem delay_bind_l {A B} (f : A → delay B) (a : A) :
  delay_bind f (dNow a) ≅ f a.
Proof.
  assert (f a ≅ f a) by reflexivity. punfold H.
Qed.

Theorem delay_bind_r {A} (d : delay A) :
  delay_bind dNow d ≅ d.
Proof. revert d; pcofix CIH; pfold.
  destruct d as [[a|d]]; cbn.
  - apply sdeq_now.
  - apply sdeq_later. now right.
Qed.

Theorem delay_bind_assoc {A B C}
    (g : B → delay C) (f : A → delay B) (d : delay A) :
  delay_bind g (delay_bind f d) ≅ delay_bind (λ x, delay_bind g (f x)) d.
Proof. revert g f d; pcofix CIH; intros g f [[a|d]].
  - apply (paco2_mon _ (r := bot2)); [| intros ? ? []].
    assert (delay_bind g (f a) ≅ delay_bind g (f a)) by reflexivity.
    punfold H.
  - pfold. apply sdeq_later. right. apply CIH.
Qed.

Section WeakDelayEquivalenceDefinition.
  Context {A : Type}
    (r : delay A → delay A → Prop).

  Inductive wdeq_gen : delayF delay A → delayF delay A → Prop :=
  | wdeq_now a : wdeq_gen (dNowF a) (dNowF a)
  | wdeq_l d1 o2 : wdeq_gen (observe d1) o2 → wdeq_gen (dLaterF d1) o2
  | wdeq_r o1 d2 : wdeq_gen o1 (observe d2) → wdeq_gen o1 (dLaterF d2)
  | wdeq_later d1 d2 : r d1 d2 → wdeq_gen (dLaterF d1) (dLaterF d2).
  Definition wdeq_gen_ := λ d1 d2, wdeq_gen (observe d1) (observe d2).
End WeakDelayEquivalenceDefinition.

Definition wdeq {A} : delay A → delay A → Prop :=
  paco2 wdeq_gen_ bot2.
Hint Unfold wdeq : core.
Infix "≈" := wdeq (at level 70, no associativity).

Theorem wdeq_gen_mon {A} :
  monotone2 (@wdeq_gen_ A).
Proof.
  intros [o1] [o2] r r' Hr H. unfold wdeq_gen_ in *; cbn in *.
  induction Hr.
  - apply wdeq_now.
  - apply wdeq_l, IHHr.
  - apply wdeq_r, IHHr.
  - apply wdeq_later, H, H0.
Qed.
Hint Resolve wdeq_gen_mon : paco.

Theorem wdeq_gen_inv_l {A} (d : delay A) o :
  wdeq_gen (upaco2 wdeq_gen_ bot2) (dLaterF d) o →
  wdeq_gen (upaco2 wdeq_gen_ bot2) (observe d) o.
Proof.
  intros H. remember (dLaterF d) as o' eqn:E. revert d E.
  induction H; intros d E; inversion E; subst.
  - exact H.
  - apply wdeq_r, IHwdeq_gen; reflexivity.
  - apply wdeq_r. pclearbot. punfold H.
Qed.

Theorem wdeq_gen_inv_r {A} (d : delay A) o :
  wdeq_gen (upaco2 wdeq_gen_ bot2) o (dLaterF d) →
  wdeq_gen (upaco2 wdeq_gen_ bot2) o (observe d).
Proof.
  intros H. remember (dLaterF d) as o' eqn:E. revert d E.
  induction H; intros d E; inversion E; subst.
  - apply wdeq_l, IHwdeq_gen; reflexivity.
  - exact H.
  - apply wdeq_l. pclearbot. punfold H.
Qed.

#[local]
Instance wdeq_Reflexive {A} :
  Reflexive (@wdeq A).
Proof.
  pcofix CIH. intros [[a|d]]; pfold; cbn.
  - apply wdeq_now.
  - apply wdeq_later. now right.
Qed.

#[local]
Instance wdeq_Symmetric {A} :
  Symmetric (@wdeq A).
Proof.
  pcofix CIH; pfold; unfold wdeq_gen_.
  intros d1 d2 Hd. punfold Hd; induction Hd; subst; cbn.
  - apply wdeq_now.
  - apply wdeq_r, IHHd.
  - apply wdeq_l, IHHd.
  - apply wdeq_later. pclearbot. right. apply CIH, H.
Qed.

Theorem wdeq_gen_trans_now {A} (o1 o2 : delayF delay A) a :
  wdeq_gen (upaco2 wdeq_gen_ bot2) o2 (dNowF a) →
  wdeq_gen (upaco2 wdeq_gen_ bot2) o1 o2 →
  wdeq_gen (upaco2 wdeq_gen_ bot2) o1 (dNowF a).
Proof.
  intros H23. remember (dNowF a) as o3 eqn:Heq3. revert o1.
  induction H23; intros; inversion Heq3; subst.
  - apply H.
  - apply IHwdeq_gen.
    + reflexivity.
    + apply wdeq_gen_inv_r, H.
Qed.

#[local]
Instance wdeq_Transitive {A} :
  Transitive (@wdeq A).
Proof.
  pcofix CIH. intros [o1] [o2] [o3] H12 H23.
  punfold H12; unfold wdeq_gen_ in H12; cbn in H12; induction H12.
  - pfold. apply (wdeq_gen_mon _ _ (upaco2 wdeq_gen_ bot2)); punfold H23.
    intros d1 d2 H. pclearbot. right. apply CIH with d1; [reflexivity|].
    apply H.
  - pfold. specialize (IHwdeq_gen H23). punfold IHwdeq_gen.
    apply wdeq_l, IHwdeq_gen.
  - punfold H23. apply wdeq_gen_inv_l in H23. apply IHwdeq_gen. pfold.
    apply H23.
  - pclearbot. destruct o3 as [a3|d3].
    + pfold. apply wdeq_l. eapply wdeq_gen_mon.
      unfold wdeq_gen_. cbn. apply wdeq_gen_trans_now with (observe d2).
      * punfold H23. apply wdeq_gen_inv_l in H23. cbn in H23. apply H23.
      * punfold H.
      * clear CIH a3 d1 d2 H H23.
        intros d1 d2 H. pclearbot. left. eapply paco2_mon. apply H.
        intros ? ? [].
    + pfold. apply wdeq_later. right. apply (CIH _ _ _ H).
      punfold H23. apply wdeq_gen_inv_l, wdeq_gen_inv_r in H23.
      pfold. apply H23.
Qed.

Program Instance wdeq_Equivalence {A} :
  Equivalence (@wdeq A).

Instance wdeq_sdeq_subrelation {A} :
  subrelation (@sdeq A) (@wdeq A).
Proof.
  pcofix CIH.
  intros [o1] [o2] Hd.
  punfold Hd; unfold sdeq_gen_ in Hd; cbn in Hd. destruct Hd.
  - pfold. apply wdeq_now.
  - pclearbot. pfold. apply wdeq_later. right. apply CIH, H.
Qed.

CoFixpoint delay_iter {A B} (f : A → delay (A + B)) (a : A) : delay B :=
  delay_bind (λ fa : A + B, match fa with
  | inl a => dLater (delay_iter f a)
  | inr b => dNow b
  end) (f a).

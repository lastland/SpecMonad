(** * The eight readings of the base computation monad

    Each predicate-transformer reading is defined once, at the base:

      WP   a monad morphism [divndNE ~> WPure]: [dwpPure], [dwlpPure],
           [awpPure], [awlpPure];

      SP   an arrow morphism out of the Kleisli arrow of [divndNE]
           ([aspArr], [dslpArr], [dspArr], [aslpArr]) applied to the
           computation read as an arrow from [unit]: [aspPure], [dslpPure],
           [dspPure], [aslpPure].  An arrow morphism is a monad morphism at
           each fixed input ([arrow_morphism_monad]).

    Each has an [IsMonadMorphism] instance, and so does each reading of
    programs, the reading after [denote] ([dwpPure ∘ₘₘ denote] &c.).  Their
    lifts are in
    [DivNonDetSt/Morphisms.v] and [DivNonDetStExc/Morphisms.v].  At the input
    [unit] DSP coincides with ASP and ASLP with DSLP ([DSPMonad.v],
    [ASLPMonad.v]); what tells the four apart is the base arrow at an
    arbitrary input. *)

From Coq Require Import Morphisms RelationClasses Classical_Prop.
From ExtLib Require Import Monad MonadState StateMonad OptionMonad.
From ITree Require Import Basics.Monad Core.ITreeDefinition Core.ITreeMonad.
From ITree Require Basics.CategoryKleisli.
From Incorrectness.Lib.Arrow Require Import
  Arrow ArrowMonad ArrowMorphism ArrowLawReflection KleisliArrow.
From Incorrectness.Lib.Monad Require Import
  OrderedMonad.

From Incorrectness.WP Require Import
  WPure WPVariants.
From Incorrectness.SP Require Import
  SPostArr DSPASLPArr ASPMonad DSLPMonad DSPMonad ASLPMonad.
From Incorrectness.Relational Require PredMonad.
From Incorrectness.Verification.DivNonDet Require Import Computation.

Local Notation Pred := PredMonad.PredM.Pred.
Local Notation Monad_Pred := PredMonad.PredM.Monad_Pred.
Local Notation Eq1_Pred := PredMonad.PredM.Eq1_Pred.
Local Notation Eq1Equivalence_Pred := PredMonad.PredMFacts.Eq1Equivalence_Pred.
Local Notation MonadLawsE_Pred := PredMonad.PredMFacts.MonadLawsE_Pred.

(* ================================================================= *)
(** * WP: four base monad morphisms, lifted by the monad transformers *)
(* ================================================================= *)

(** A demonic reading asks every outcome to be good, an angelic one asks
    some outcome to be.  A total reading counts divergence as bad, a liberal
    one as good. *)

Section BaseWP.

  Definition demonic (div : Prop) {A} (d : divndNE A) (post : A -> Prop) : Prop :=
    forall oa, unOptionT (getNE d) oa ->
      match oa with Some a => post a | None => div end.

  Definition angelic (div : Prop) {A} (d : divndNE A) (post : A -> Prop) : Prop :=
    exists oa, unOptionT (getNE d) oa /\
      match oa with Some a => post a | None => div end.

  Lemma demonic_mono (div : Prop) {A} (d : divndNE A) : wpure_mono (demonic div d).
  Proof.
    intros p q Hpq H oa Ho. specialize (H oa Ho).
    destruct oa as [a|]; [ exact (Hpq a H) | exact H ].
  Qed.

  Lemma demonic_conjunctive {A} (div : Prop) (d : divndNE A) :
    wpure_conjunctive (demonic div d).
  Proof.
    intros I [i0] q. split.
    - intros H i [a|] Ho; [ exact (H (Some a) Ho i) | exact (H None Ho) ].
    - intros H [a|] Ho; [ intro i; exact (H i (Some a) Ho) | exact (H i0 None Ho) ].
  Qed.

  Lemma angelic_mono (div : Prop) {A} (d : divndNE A) : wpure_mono (angelic div d).
  Proof.
    intros p q Hpq [oa [Ho H]]. exists oa. split; [ exact Ho |].
    destruct oa as [a|]; [ exact (Hpq a H) | exact H ].
  Qed.

  Lemma angelic_disjunctive {A} (div : Prop) (d : divndNE A) :
    wpure_disjunctive (angelic div d).
  Proof.
    intros I [i0] q. split.
    - intros [[a|] [Ho H]].
      + destruct H as [i Hi]. exists i, (Some a). exact (conj Ho Hi).
      + exists i0, None. exact (conj Ho H).
    - intros [i [[a|] [Ho H]]].
      + exists (Some a). split; [ exact Ho | exists i; exact H ].
      + exists None. exact (conj Ho H).
  Qed.

  Definition demonicWP (div : Prop) : forall A, divndNE A -> WPure A :=
    fun A d => mkWPure (demonic div d) (demonic_mono div d).

  Definition angelicWP (div : Prop) : forall A, divndNE A -> WPure A :=
    fun A d => mkWPure (angelic div d) (angelic_mono div d).

  Theorem demonicWP_morphism (div : Prop) :
    @MonadMorphism divndNE WPure Monad__divndNE Monad_WPure
      Eq1__divndNE Eq1_WPure (demonicWP div).
  Proof.
    constructor.
    - intros A x y Hxy p. split; intros H oa Ho.
      + exact (H oa (proj2 (eq1_outcomes x y Hxy oa) Ho)).
      + exact (H oa (proj1 (eq1_outcomes x y Hxy oa) Ho)).
    - intros A a p. split.
      + intro H. exact (H (Some a) eq_refl).
      + intros H oa Ho. cbn in Ho. subst oa. exact H.
    - intros A B x k p. split.
      + intros H oa Ho. destruct oa as [a|].
        * intros ob Hob. apply H.
          apply (proj2 (Computation.outcomes_bind (getNE x) (fun a => getNE (k a)) ob)).
          exists (Some a). exact (conj Ho Hob).
        * refine (H None _).
          apply (proj2 (Computation.outcomes_bind (getNE x) (fun a => getNE (k a)) None)).
          exists None. exact (conj Ho eq_refl).
      + intros H ob Hob.
        apply (proj1 (Computation.outcomes_bind (getNE x)
                        (fun a => getNE (k a)) ob)) in Hob.
        destruct Hob as [[a|] [Ho Hk]].
        * exact (H (Some a) Ho ob Hk).
        * subst ob. exact (H None Ho).
  Qed.

  Theorem angelicWP_morphism (div : Prop) :
    @MonadMorphism divndNE WPure Monad__divndNE Monad_WPure
      Eq1__divndNE Eq1_WPure (angelicWP div).
  Proof.
    constructor.
    - intros A x y Hxy p. split; intros [oa [Ho H]]; exists oa; split; try exact H.
      + exact (proj1 (eq1_outcomes x y Hxy oa) Ho).
      + exact (proj2 (eq1_outcomes x y Hxy oa) Ho).
    - intros A a p. split.
      + intros [oa [Ho H]]. cbn in Ho. subst oa. exact H.
      + intro H. exists (Some a). exact (conj eq_refl H).
    - intros A B x k p. split.
      + intros [ob [Hob H]].
        apply (proj1 (Computation.outcomes_bind (getNE x)
                        (fun a => getNE (k a)) ob)) in Hob.
        destruct Hob as [[a|] [Ho Hk]].
        * exists (Some a). split; [ exact Ho |]. exists ob. exact (conj Hk H).
        * subst ob. exists None. exact (conj Ho H).
      + intros [[a|] [Ho H]].
        * destruct H as [ob [Hob H]]. exists ob. split; [| exact H ].
          apply (proj2 (Computation.outcomes_bind (getNE x) (fun a => getNE (k a)) ob)).
          exists (Some a). exact (conj Ho Hob).
        * exists None. split; [| exact H ].
          apply (proj2 (Computation.outcomes_bind (getNE x) (fun a => getNE (k a)) None)).
          exists None. exact (conj Ho eq_refl).
  Qed.
End BaseWP.

(** The four readings. *)
Definition dwpPure  {A} (d : divndNE A) : WPure A := demonicWP False A d.
Definition dwlpPure {A} (d : divndNE A) : WPure A := demonicWP True A d.
Definition awpPure  {A} (d : divndNE A) : WPure A := angelicWP False A d.
Definition awlpPure {A} (d : divndNE A) : WPure A := angelicWP True A d.

(** Proofs that they map into the corresponding WP monad **)
Lemma dwpPure_into_dwp {A} (d : divndNE A) :
  dwp_health A (getWPure (dwpPure d)).
Proof.
  split.
  - exact (demonic_mono False d).
  - split.
    + intro H. destruct (getNE_nonEmpty d) as [[a|] Ho]; exact (H _ Ho).
    + exact (demonic_conjunctive False d).
Qed.

Lemma dwlpPure_into_dwlp {A} (d : divndNE A) :
  dwlp_health A (getWPure (dwlpPure d)).
Proof.
  split; [ exact (demonic_mono True d) |]. split; [| exact (demonic_conjunctive True d) ].
  intros [a|] _; exact I.
Qed.

Lemma awpPure_into_awp {A} (d : divndNE A) :
  awp_health A (getWPure (awpPure d)).
Proof.
  split; [ exact (angelic_mono False d) |]. split; [| exact (angelic_disjunctive False d) ].
  intros [[a|] [_ H]]; exact H.
Qed.

Lemma awlpPure_into_awlp {A} (d : divndNE A) :
  awlp_health A (getWPure (awlpPure d)).
Proof.
  split; [ exact (angelic_mono True d) |]. split; [| exact (angelic_disjunctive True d) ].
  destruct (getNE_nonEmpty d) as [oa Ho].
  exists oa. split; [ exact Ho | destruct oa; exact I ].
Qed.

Definition dwpPure_DWP   {A} : divndNE A -> DWP   A := corestrict dwp_health  (@dwpPure)  (@dwpPure_into_dwp).
Definition dwlpPure_DWLP {A} : divndNE A -> DWLP  A := corestrict dwlp_health (@dwlpPure) (@dwlpPure_into_dwlp).
Definition awpPure_AWP   {A} : divndNE A -> AWP   A := corestrict awp_health  (@awpPure)  (@awpPure_into_awp).
Definition awlpPure_AWLP {A} : divndNE A -> AWLP  A := corestrict awlp_health (@awlpPure) (@awlpPure_into_awlp).

(** The four readings at the three levels, each a monad morphism. *)

Lemma dwpPure_morphism :
  @MonadMorphism divndNE WPure Monad__divndNE Monad_WPure
    Eq1__divndNE Eq1_WPure (@dwpPure).
Proof. exact (demonicWP_morphism False). Qed.

#[global] Instance IsMonadMorphism_dwpPure : IsMonadMorphism (@dwpPure) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ dwpPure_morphism.

Lemma dwlpPure_morphism :
  @MonadMorphism divndNE WPure Monad__divndNE Monad_WPure
    Eq1__divndNE Eq1_WPure (@dwlpPure).
Proof. exact (demonicWP_morphism True). Qed.

#[global] Instance IsMonadMorphism_dwlpPure : IsMonadMorphism (@dwlpPure) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ dwlpPure_morphism.

Lemma awpPure_morphism :
  @MonadMorphism divndNE WPure Monad__divndNE Monad_WPure
    Eq1__divndNE Eq1_WPure (@awpPure).
Proof. exact (angelicWP_morphism False). Qed.

#[global] Instance IsMonadMorphism_awpPure : IsMonadMorphism (@awpPure) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ awpPure_morphism.

Lemma awlpPure_morphism :
  @MonadMorphism divndNE WPure Monad__divndNE Monad_WPure
    Eq1__divndNE Eq1_WPure (@awlpPure).
Proof. exact (angelicWP_morphism True). Qed.

#[global] Instance IsMonadMorphism_awlpPure : IsMonadMorphism (@awlpPure) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ awlpPure_morphism.

Lemma dwpPure_DWP_morphism :
  @MonadMorphism divndNE DWP Monad__divndNE Monad_DWP Eq1__divndNE Eq1_DWP (@dwpPure_DWP).
Proof. exact (corestrict_morphism _ _ _ dwpPure_morphism). Qed.

Lemma dwlpPure_DWLP_morphism :
  @MonadMorphism divndNE DWLP Monad__divndNE Monad_DWLP Eq1__divndNE Eq1_DWLP (@dwlpPure_DWLP).
Proof. exact (corestrict_morphism _ _ _ dwlpPure_morphism). Qed.

Lemma awpPure_AWP_morphism :
  @MonadMorphism divndNE AWP Monad__divndNE Monad_AWP Eq1__divndNE Eq1_AWP (@awpPure_AWP).
Proof. exact (corestrict_morphism _ _ _ awpPure_morphism). Qed.

Lemma awlpPure_AWLP_morphism :
  @MonadMorphism divndNE AWLP Monad__divndNE Monad_AWLP Eq1__divndNE Eq1_AWLP (@awlpPure_AWLP).
Proof. exact (corestrict_morphism _ _ _ awlpPure_morphism). Qed.

(** ** Completeness: every element of a refined monad is a reading

    Conversely, classically, each element of a refined monad is the reading
    of a computation, up to [eq1].  The computation returns the results [a]
    the transformer cannot exclude ([~ w (<> a)], demonic) or can force
    ([w (= a)], angelic), and its divergence is read off [w] at [True]
    (demonic total) or [False] (angelic liberal).  With the soundness half
    above, the four refined monads therefore contain exactly the wps of
    computations under their interpretation. *)

(** The outcomes a transformer prescribes, with [div] for divergence. *)
Definition demonicOutcomes {A} (div : Prop) (f : WPureT A) : divnd A :=
  @mkOptionT SetM _ (fun oa => match oa with
                               | Some a => ~ f (fun x => x <> a)
                               | None => div
                               end).

Definition angelicOutcomes {A} (div : Prop) (f : WPureT A) : divnd A :=
  @mkOptionT SetM _ (fun oa => match oa with
                               | Some a => f (fun x => x = a)
                               | None => div
                               end).

(** *** DWP: divergence iff [w] fails at [True] *)

#[program] Definition dwpProgram {A} (w : DWP A) : divndNE A :=
  demonicOutcomes (~ w (fun _ => True)) w.
Next Obligation.
  destruct (proj2_sig w) as [Hm [Hs Hc]].
  destruct (classic (w (fun _ => True))) as [Htop | Hntop];
    [| exists None; exact Hntop ].
  apply NNPP. intro Hne. apply Hs.
  apply (proj2 (conjunctive_repr _ Hm Hc _)). split; [ exact Htop |].
  intros a Ha. exact (Hne (ex_intro _ (Some a) Ha)).
Qed.

Theorem dwpPure_DWP_complete {A} (w : DWP A) : eq1 (dwpPure_DWP (dwpProgram w)) w.
Proof.
  destruct (proj2_sig w) as [Hm [_ Hc]]. intro Q.
  change (demonic False (dwpProgram w) Q <-> getWPSub w Q).
  rewrite (conjunctive_repr _ Hm Hc Q). split.
  - intro H. split.
    + apply NNPP. intro Hntop. exact (H None Hntop).
    + intros a Ha. exact (H (Some a) Ha).
  - intros [Htop H] [a|] Ho; [ exact (H a Ho) | exact (Ho Htop) ].
Qed.

(** *** DWLP: divergence is invisible; every [w] may diverge *)

#[program] Definition dwlpProgram {A} (w : DWLP A) : divndNE A :=
  demonicOutcomes True w.
Next Obligation. exists None. exact I. Qed.

Theorem dwlpPure_DWLP_complete {A} (w : DWLP A) : eq1 (dwlpPure_DWLP (dwlpProgram w)) w.
Proof.
  destruct (proj2_sig w) as [Hm [Ht Hc]]. intro Q.
  change (demonic True (dwlpProgram w) Q <-> getWPSub w Q).
  rewrite (conjunctive_repr _ Hm Hc Q). split.
  - intro H. split; [ exact Ht |]. intros a Ha. exact (H (Some a) Ha).
  - intros [_ H] [a|] Ho; [ exact (H a Ho) | exact I ].
Qed.

(** *** AWP: strict, so a forced result always exists *)

#[program] Definition awpProgram {A} (w : AWP A) : divndNE A :=
  angelicOutcomes True w.
Next Obligation. exists None. exact I. Qed.

Theorem awpPure_AWP_complete {A} (w : AWP A) : eq1 (awpPure_AWP (awpProgram w)) w.
Proof.
  destruct (proj2_sig w) as [Hm [Hs Hd]]. intro Q.
  change (angelic False (awpProgram w) Q <-> getWPSub w Q).
  rewrite (disjunctive_repr _ Hm Hd Q). split.
  - intros [[a|] [Ho H]]; [ right; exists a; exact (conj Ho H) | destruct H ].
  - intros [H | [a [Ho H]]]; [ destruct (Hs H) |].
    exists (Some a). exact (conj Ho H).
Qed.

(** *** AWLP: divergence iff [w] holds at [False] *)

#[program] Definition awlpProgram {A} (w : AWLP A) : divndNE A :=
  angelicOutcomes (w (fun _ => False)) w.
Next Obligation.
  destruct (proj2_sig w) as [Hm [Ht Hd]].
  destruct (proj1 (disjunctive_repr _ Hm Hd _) Ht) as [Hbot | [a [Ha _]]].
  - exists None. exact Hbot.
  - exists (Some a). exact Ha.
Qed.

Theorem awlpPure_AWLP_complete {A} (w : AWLP A) : eq1 (awlpPure_AWLP (awlpProgram w)) w.
Proof.
  destruct (proj2_sig w) as [Hm [_ Hd]]. intro Q.
  change (angelic True (awlpProgram w) Q <-> getWPSub w Q).
  rewrite (disjunctive_repr _ Hm Hd Q). split.
  - intros [[a|] [Ho H]]; [ right; exists a; exact (conj Ho H) | left; exact Ho ].
  - intros [H | [a [Ho H]]].
    + exists None. exact (conj H I).
    + exists (Some a). exact (conj Ho H).
Qed.

(* ================================================================= *)
(** * SP: four base arrow morphisms out of the Kleisli arrow          *)
(* ================================================================= *)

(** An arrow of the Kleisli arrow of [divndNE] ([KleisliArrow.v]) maps an
    input to a computation.  [aspArr f] accepts the output [a] at [pre]
    when an input satisfying [pre] has the outcome [a]; [dslpArr f] when
    every input with the outcome [a] satisfies [pre].  [dspArr f] is their
    meet and [aslpArr f] their join. *)

Local Obligation Tactic := idtac.

Local Notation Kl := (CategoryKleisli.Kleisli divndNE).
Local Notation Arrow_Kl := (@Arrow_Kleisli divndNE Monad__divndNE).
Local Notation ArrowChoice_Kl := (@ArrowChoice_Kleisli divndNE Monad__divndNE).
Local Notation ArrowApply_Kl := (@ArrowApply_Kleisli divndNE Monad__divndNE).
Local Notation ArrowEq_Kl :=
  (@ArrowEq_Kleisli divndNE Monad__divndNE Eq1__divndNE Eq1Equivalence__divndNE).

#[program] Definition aspArr {B A} (f : Kl B A) : ASPArr B A :=
  fun pre a => exists b o, unOptionT (getNE (f b)) o /\ pre b /\ o = Some a.
Next Obligation.
  intros B A f. split; [| split ].
  - intros P Q HPQ a [b [o [Ho [Hp Ha]]]]. exists b, o. exact (conj Ho (conj (HPQ b Hp) Ha)).
  - intros a [b [o [_ [[] _]]]].
  - intros I _ p a. split.
    + intros [b [o [Ho [[i Hi] Ha]]]]. exists i, b, o. exact (conj Ho (conj Hi Ha)).
    + intros [i [b [o [Ho [Hi Ha]]]]]. exists b, o.
      split; [ exact Ho | split; [ exists i; exact Hi | exact Ha ] ].
Qed.

#[program] Definition dslpArr {B A} (f : Kl B A) : DSLPArr B A :=
  fun pre a => forall b o, unOptionT (getNE (f b)) o -> o = Some a -> pre b.
Next Obligation.
  intros B A f. split; [| split ].
  - intros P Q HPQ a H b o Ho Ha. exact (HPQ b (H b o Ho Ha)).
  - intros a b o _ _. exact I.
  - intros I _ p a. split.
    + intros H i b o Ho Ha. exact (H b o Ho Ha i).
    + intros H b o Ho Ha i. exact (H i b o Ho Ha).
Qed.

(** The two are dual.  Classical. *)
Lemma aspArr_dslpArr_dual {B A} (f : Kl B A) : DualArr (aspArr f) (dslpArr f).
Proof.
  intros P a. split.
  - intros H [b [o [Ho [Hn Ha]]]]. exact (Hn (H b o Ho Ha)).
  - intros H b o Ho Ha. apply NNPP. intro Hn.
    exact (H (ex_intro _ b (ex_intro _ o (conj Ho (conj Hn Ha))))).
Qed.

#[program] Definition dspArr {B A} (f : Kl B A) : DSPArr B A :=
  fun pre a => aspArr f pre a /\ dslpArr f pre a.
Next Obligation. intros B A f. exact (dsp_meet_healthy _ _ (aspArr_dslpArr_dual f)). Qed.

#[program] Definition aslpArr {B A} (f : Kl B A) : ASLPArr B A :=
  fun pre a => aspArr f pre a \/ dslpArr f pre a.
Next Obligation. intros B A f. exact (aslp_join_healthy _ _ (aspArr_dslpArr_dual f)). Qed.

(** ** Arrow morphisms *)

(** Each reading depends on the outcomes alone. *)

Lemma aspArr_outcomes {B A} (f g : Kl B A) :
  (forall b o, unOptionT (getNE (f b)) o <-> unOptionT (getNE (g b)) o) ->
  ASPArr_eq (aspArr f) (aspArr g).
Proof.
  intros H P a.
  split; intros [b [o [Ho Hr]]]; exists b, o; split; try exact Hr; apply (H b o); exact Ho.
Qed.

Lemma dslpArr_outcomes {B A} (f g : Kl B A) :
  (forall b o, unOptionT (getNE (f b)) o <-> unOptionT (getNE (g b)) o) ->
  DSLPArr_eq (dslpArr f) (dslpArr g).
Proof.
  intros H P a. split; intros Hd b o Ho; apply (Hd b o); apply (H b o); exact Ho.
Qed.

Lemma dspArr_outcomes {B A} (f g : Kl B A) :
  (forall b o, unOptionT (getNE (f b)) o <-> unOptionT (getNE (g b)) o) ->
  DSPArr_eq (dspArr f) (dspArr g).
Proof.
  intros H P a. change (aspArr f P a /\ dslpArr f P a <-> aspArr g P a /\ dslpArr g P a).
  rewrite (aspArr_outcomes f g H P a), (dslpArr_outcomes f g H P a). reflexivity.
Qed.

Lemma aslpArr_outcomes {B A} (f g : Kl B A) :
  (forall b o, unOptionT (getNE (f b)) o <-> unOptionT (getNE (g b)) o) ->
  ASLPArr_eq (aslpArr f) (aslpArr g).
Proof.
  intros H P a. change (aspArr f P a \/ dslpArr f P a <-> aspArr g P a \/ dslpArr g P a).
  rewrite (aspArr_outcomes f g H P a), (dslpArr_outcomes f g H P a). reflexivity.
Qed.

Theorem aspArr_morphism :
  ArrowMorphism Arrow_Kl ArrowChoice_Kl ArrowApply_Kl ArrowEq_Kl
    Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr ArrowEq_ASPArr (@aspArr).
Proof.
  constructor.
  - intros B A f g H. apply aspArr_outcomes. intro b. exact (eq1_outcomes (f b) (g b) (H b)).
  - intros B A h P a. split.
    + intros [b [o [Ho [Hp Ha]]]]. subst o. cbn in Ho. injection Ho as Ho.
      exists b. exact (conj Hp (eq_sym Ho)).
    + intros [b [Hp Ha]]. exists b, (Some (h b)).
      split; [ reflexivity | split; [ exact Hp | rewrite Ha; reflexivity ] ].
  - intros B C A f g P a. split.
    + intros [b [o [Ho [Hp Ha]]]].
      destruct (proj1 (outcomes_bind (getNE (f b)) (fun c => getNE (g c)) o) Ho)
        as [[c|] [Hoc Hk]].
      * exists c, o. split; [ exact Hk | split; [| exact Ha ] ].
        exists b, (Some c). exact (conj Hoc (conj Hp eq_refl)).
      * congruence.
    + intros [c [o [Ho [[b [oc [Hoc [Hp Hc]]]] Ha]]]]. subst oc. exists b, o.
      split; [| exact (conj Hp Ha) ].
      apply (proj2 (outcomes_bind (getNE (f b)) (fun c => getNE (g c)) o)).
      exists (Some c). exact (conj Hoc Ho).
  - intros B A C f P [a c]. split.
    + intros [[b c'] [o [Ho [Hp Ha]]]].
      destruct (proj1 (outcomes_bind (getNE (f b)) (fun a => retD (a, c')) o) Ho)
        as [[a'|] [Hoa Hk]].
      * subst o. cbn in Hk. injection Hk as Ha' Hc'. subst a' c'.
        exists b, (Some a). exact (conj Hoa (conj Hp eq_refl)).
      * congruence.
    + intros [b [o [Ho [Hp Ha]]]]. subst o. exists (b, c), (Some (a, c)).
      split; [| exact (conj Hp eq_refl) ].
      apply (proj2 (outcomes_bind (getNE (f b)) (fun a => retD (a, c)) (Some (a, c)))).
      exists (Some a). split; [ exact Ho | reflexivity ].
  - intros B A C f P [a | c]; split.
    + intros [[b | c] [o [Ho [Hp Ha]]]].
      * destruct (proj1 (outcomes_bind (getNE (f b)) (fun a => retD (inl a)) o) Ho)
          as [[a'|] [Hoa Hk]].
        -- subst o. cbn in Hk. injection Hk as Ha'. subst a'.
           exists b, (Some a). exact (conj Hoa (conj Hp eq_refl)).
        -- congruence.
      * cbn in Ho. congruence.
    + intros [b [o [Ho [Hp Ha]]]]. subst o. exists (inl b), (Some (inl a)).
      split; [| exact (conj Hp eq_refl) ].
      apply (proj2 (outcomes_bind (getNE (f b)) (fun a => retD (inl a)) (Some (inl a)))).
      exists (Some a). split; [ exact Ho | reflexivity ].
    + intros [[b | c'] [o [Ho [Hp Ha]]]].
      * destruct (proj1 (outcomes_bind (getNE (f b)) (fun a => retD (inl a)) o) Ho)
          as [[a'|] [Hoa Hk]].
        -- cbn in Hk. congruence.
        -- congruence.
      * subst o. cbn in Ho. injection Ho as Ho. subst c'. exact Hp.
    + intro Hp. exists (inr c), (Some (inr c)). exact (conj eq_refl (conj Hp eq_refl)).
  - intros B A P a. split.
    + intros [[f b] [o [Ho [Hp Ha]]]]. exists (aspArr f), b. split.
      * exists (f, b). exact (conj Hp eq_refl).
      * exists b, o. exact (conj Ho (conj eq_refl Ha)).
    + intros [g [b [[[f b'] [Hp Hfb]] Hg]]].
      injection Hfb as Hfg Hb'. subst g b'.
      destruct Hg as [b' [o [Ho [Hb Ha]]]]. subst b'.
      exists (f, b), o. exact (conj Ho (conj Hp Ha)).
Qed.

Theorem dslpArr_morphism :
  ArrowMorphism Arrow_Kl ArrowChoice_Kl ArrowApply_Kl ArrowEq_Kl
    Arrow_DSLPArr ArrowChoice_DSLPArr ArrowApply_DSLPArr ArrowEq_DSLPArr (@dslpArr).
Proof.
  constructor.
  - intros B A f g H. apply dslpArr_outcomes. intro b. exact (eq1_outcomes (f b) (g b) (H b)).
  - intros B A h P a. split.
    + intros H b Hb. exact (H b (Some (h b)) eq_refl (f_equal Some Hb)).
    + intros H b o Ho Ha. subst o. cbn in Ho. injection Ho as Ho. exact (H b (eq_sym Ho)).
  - intros B C A f g P a. split.
    + intros H c oc Hoc Ha b o Ho Hc. subst o oc. apply (H b (Some a)); [| reflexivity ].
      apply (proj2 (outcomes_bind (getNE (f b)) (fun c => getNE (g c)) (Some a))).
      exists (Some c). exact (conj Ho Hoc).
    + intros H b o Ho Ha.
      destruct (proj1 (outcomes_bind (getNE (f b)) (fun c => getNE (g c)) o) Ho)
        as [[c|] [Hoc Hk]].
      * exact (H c o Hk Ha b (Some c) Hoc eq_refl).
      * congruence.
  - intros B A C f P [a c]. split.
    + intros H b o Ho Ha. subst o. apply (H (b, c) (Some (a, c))); [| reflexivity ].
      apply (proj2 (outcomes_bind (getNE (f b)) (fun a => retD (a, c)) (Some (a, c)))).
      exists (Some a). split; [ exact Ho | reflexivity ].
    + intros H [b c'] o Ho Ha.
      destruct (proj1 (outcomes_bind (getNE (f b)) (fun a => retD (a, c')) o) Ho)
        as [[a'|] [Hoa Hk]].
      * subst o. cbn in Hk. injection Hk as Ha' Hc'. subst a' c'.
        exact (H b (Some a) Hoa eq_refl).
      * congruence.
  - intros B A C f P [a | c]; split.
    + intros H b o Ho Ha. subst o. apply (H (inl b) (Some (inl a))); [| reflexivity ].
      apply (proj2 (outcomes_bind (getNE (f b)) (fun a => retD (inl a)) (Some (inl a)))).
      exists (Some a). split; [ exact Ho | reflexivity ].
    + intros H [b | c] o Ho Ha.
      * destruct (proj1 (outcomes_bind (getNE (f b)) (fun a => retD (inl a)) o) Ho)
          as [[a'|] [Hoa Hk]].
        -- subst o. cbn in Hk. injection Hk as Ha'. subst a'.
           exact (H b (Some a) Hoa eq_refl).
        -- congruence.
      * cbn in Ho. congruence.
    + intro H. exact (H (inr c) (Some (inr c)) eq_refl eq_refl).
    + intros H [b | c'] o Ho Ha.
      * destruct (proj1 (outcomes_bind (getNE (f b)) (fun a => retD (inl a)) o) Ho)
          as [[a'|] [Hoa Hk]].
        -- cbn in Hk. congruence.
        -- congruence.
      * subst o. cbn in Ho. injection Ho as Ho. subst c'. exact H.
  - intros B A P a. split.
    + intros H g b Hg [f b'] Hfb. injection Hfb as Hf Hb. subst g b'.
      apply (H (f, b) (Some a)); [| reflexivity ].
      apply (Hg (fun x => unOptionT (getNE (f x)) (Some a))).
      intros x o Ho Ha. subst o. exact Ho.
    + intros H [f b] o Ho Ha. apply (H (dslpArr f) b); [| reflexivity ].
      intros Q HQ. exact (HQ b o Ho Ha).
Qed.

(** The ASP component of [dspArr f], and of [aslpArr f], is [aspArr f], and
    the ASP component determines the arrow ([aspOfDSP_faithful],
    [aspOfASLP_faithful]).  Classical. *)

Theorem dspArr_morphism :
  ArrowMorphism Arrow_Kl ArrowChoice_Kl ArrowApply_Kl ArrowEq_Kl
    Arrow_DSPArr ArrowChoice_DSPArr ArrowApply_DSPArr ArrowEq_DSPArr (@dspArr).
Proof.
  refine (@factor_ArrowMorphism Kl DSPArr ASPArr _ _ _ _ _ _ _ _ _ _ _ _
            (@dspArr) (fun B A => @aspOfDSP B A) aspOfDSP_morphism aspOfDSP_faithful
            _ ArrowLaws_ASPArr).
  exact (@ArrowMorphism_ext Kl ASPArr _ _ _ _ _ _ _ _
           (fun B A f => aspOfDSP (dspArr f)) (@aspArr)
           (fun B A f => proj1 (dsp_components_unique (dspArr f) (aspArr f) (dslpArr f)
                                  (aspArr_dslpArr_dual f) (fun P a => iff_refl _)))
           aspArr_morphism ArrowLaws_ASPArr ArrowChoiceLaws_ASPArr ArrowApplyLaws_ASPArr).
Qed.

Theorem aslpArr_morphism :
  ArrowMorphism Arrow_Kl ArrowChoice_Kl ArrowApply_Kl ArrowEq_Kl
    Arrow_ASLPArr ArrowChoice_ASLPArr ArrowApply_ASLPArr ArrowEq_ASLPArr (@aslpArr).
Proof.
  refine (@factor_ArrowMorphism Kl ASLPArr ASPArr _ _ _ _ _ _ _ _ _ _ _ _
            (@aslpArr) (fun B A => @aspOfASLP B A) aspOfASLP_morphism aspOfASLP_faithful
            _ ArrowLaws_ASPArr).
  exact (@ArrowMorphism_ext Kl ASPArr _ _ _ _ _ _ _ _
           (fun B A f => aspOfASLP (aslpArr f)) (@aspArr)
           (fun B A f => proj1 (aslp_components_unique (aslpArr f) (aspArr f) (dslpArr f)
                                  (aspArr_dslpArr_dual f) (fun P a => iff_refl _)))
           aspArr_morphism ArrowLaws_ASPArr ArrowChoiceLaws_ASPArr ArrowApplyLaws_ASPArr).
Qed.

(** ** At the input [unit]

    A computation [d] is the arrow [fun _ : unit => d], and at the input
    [unit] an arrow morphism is a monad morphism ([arrow_morphism_monad]).
    The [bind] of [divndNE] and the [bind] of the arrow give computations
    with the same outcomes ([outcomes_bind_arrow]), so a reading that
    depends on the outcomes alone is a monad morphism out of [divndNE]. *)

Lemma outcomes_bind_arrow {A B} (m : divndNE A) (k : A -> divndNE B) o :
  unOptionT (getNE (@bind_arrow Kl Arrow_Kl ArrowApply_Kl unit A B
                      (fun _ => m) (fun a _ => k a) tt)) o
  <-> unOptionT (getNE (bind m k)) o.
Proof.
  cbn. split.
  - intros [p [[q [-> [r [[oa [Ha Hr]] Hp]]]] Ho]].
    destruct oa as [a|]; cbn in Hr; subst r; cbn in Hp.
    + destruct Hp as [s [-> [t [[u [-> Ht]] Hp]]]]. cbn in Ht. subst t. cbn in Hp. subst p.
      cbn in Ho. destruct Ho as [v [-> Ho]]. exists (Some a). exact (conj Ha Ho).
    + subst p. exists None. exact (conj Ha Ho).
  - intros [[a|] [Ha Ho]].
    + exists (Some (a, tt)). split.
      * exists (Some (tt, tt)). split; [ reflexivity |].
        exists (Some (a, tt)). split; [ exists (Some a); exact (conj Ha eq_refl) |].
        exists (Some (tt, a)). split; [ reflexivity |].
        exists (Some (tt, a)). split; [ exists (Some tt); exact (conj eq_refl eq_refl) | reflexivity ].
      * exists (Some (fun _ : unit => k a, tt)). exact (conj eq_refl Ho).
    + exists None. split; [| exact Ho ].
      exists (Some (tt, tt)). split; [ reflexivity |].
      exists None. split; [ exists None; exact (conj Ha eq_refl) | reflexivity ].
Qed.

Section UnitInput.
  Context {arr : Type -> Type -> Type}
    {HA : Arrow arr} {HC : @ArrowChoice arr HA} {HX : @ArrowApply arr HA}
    {HE : ArrowEq arr}.
  Variable F : forall B A, Kl B A -> arr B A.
  Hypothesis HF : ArrowMorphism Arrow_Kl ArrowChoice_Kl ArrowApply_Kl ArrowEq_Kl HA HC HX HE F.
  Hypothesis HO : forall B A (f g : Kl B A),
    (forall b o, unOptionT (getNE (f b)) o <-> unOptionT (getNE (g b)) o) ->
    @arrow_eq arr HE B A (F B A f) (F B A g).
  Hypothesis HL : @ArrowLaws arr HA HE.
  Hypothesis HXL : @ArrowApplyLaws arr HA HX HE.

  Theorem unit_input_morphism :
    @MonadMorphism divndNE (arr unit) Monad__divndNE (@Monad_Arrow arr HA HX unit)
      Eq1__divndNE (@Eq1_Arrow arr HE unit) (fun A d => F unit A (fun _ => d)).
  Proof.
    pose proof (@arrow_morphism_monad Kl arr _ _ _ _ _ _ _ _ F HF HL unit HXL) as HM.
    constructor.
    - intros A x y H. exact (mm_proper HM (fun _ => x) (fun _ => y) (fun _ => H)).
    - intros A a. exact (mm_ret HM a).
    - intros A B m k.
      refine (@Equivalence_Transitive _ _ (@arrow_eq_equiv arr HE unit B) _ _ _ _
                (mm_bind HM (fun _ => m) (fun a _ => k a))).
      apply HO. intros [] o. symmetry. exact (outcomes_bind_arrow m k o).
  Qed.
End UnitInput.

(** ** Equality of outcomes

    [Eq1__divndNE] is Leibniz equality of the outcome sets, so its monad
    laws use functional and propositional extensionality.  Two computations
    with the same outcomes are equal as sets of outcomes ([sameOutcomes]);
    under this equality the monad laws hold without them
    ([MonadLawsE_sameOutcomes]), and so do the laws of the Kleisli arrow
    and of its state and exception transformers ([KleisliArrow.v]).  A base
    reading that depends on the outcomes alone is an arrow morphism out of
    the Kleisli arrow with this equality ([sameOutcomes_morphism]); the
    readings with state are monad morphisms through it
    ([DivNonDetSt/Morphisms.v], [DivNonDetStExc/Morphisms.v]). *)

Definition sameOutcomes : Eq1 divndNE :=
  fun A x y => forall o, unOptionT (getNE x) o <-> unOptionT (getNE y) o.

Lemma Eq1Equivalence_sameOutcomes :
  @Eq1Equivalence divndNE Monad__divndNE sameOutcomes.
Proof.
  intro A. constructor.
  - intros x o. reflexivity.
  - intros x y H o. symmetry. exact (H o).
  - intros x y z H1 H2 o. etransitivity; [ exact (H1 o) | exact (H2 o) ].
Qed.

Lemma MonadLawsE_sameOutcomes :
  @MonadLawsE divndNE sameOutcomes Monad__divndNE.
Proof.
  constructor.
  - intros A B f a o. cbn. split.
    + intros [oa [Ha Ho]]. subst oa. exact Ho.
    + intro Ho. exists (Some a). split; [ reflexivity | exact Ho ].
  - intros A x o. cbn. split.
    + intros [[a|] [Hx Ho]]; subst o; exact Hx.
    + intro Hx. exists o. split; [ exact Hx | destruct o; reflexivity ].
  - intros A B C x f g o. cbn. split.
    + intros [ob [[oa [Hx Hf]] Hg]]. exists oa. split; [ exact Hx |].
      destruct oa as [a|].
      * exists ob. exact (conj Hf Hg).
      * subst ob. exact Hg.
    + intros [oa [Hx Hfg]]. destruct oa as [a|].
      * destruct Hfg as [ob [Hf Hg]]. exists ob.
        split; [ exists (Some a); exact (conj Hx Hf) | exact Hg ].
      * exists None. split; [ exists None; exact (conj Hx eq_refl) | exact Hfg ].
  - intros A B x y Hxy f g Hfg o. cbn. split.
    + intros [oa [Hx Hk]]. exists oa. split; [ exact (proj1 (Hxy oa) Hx) |].
      destruct oa as [a|]; [ exact (proj1 (Hfg a o) Hk) | exact Hk ].
    + intros [oa [Hy Hk]]. exists oa. split; [ exact (proj2 (Hxy oa) Hy) |].
      destruct oa as [a|]; [ exact (proj2 (Hfg a o) Hk) | exact Hk ].
Qed.

Section SameOutcomes.
  Context {arr : Type -> Type -> Type}
    {HA : Arrow arr} {HC : @ArrowChoice arr HA} {HX : @ArrowApply arr HA}
    {HE : ArrowEq arr}.
  Variable F : forall B A, Kl B A -> arr B A.

  Lemma sameOutcomes_morphism :
    ArrowMorphism Arrow_Kl ArrowChoice_Kl ArrowApply_Kl ArrowEq_Kl HA HC HX HE F ->
    (forall B A (f g : Kl B A),
       (forall b o, unOptionT (getNE (f b)) o <-> unOptionT (getNE (g b)) o) ->
       @arrow_eq arr HE B A (F B A f) (F B A g)) ->
    ArrowMorphism Arrow_Kl ArrowChoice_Kl ArrowApply_Kl
      (@ArrowEq_Kleisli divndNE Monad__divndNE sameOutcomes Eq1Equivalence_sameOutcomes)
      HA HC HX HE F.
  Proof.
    intros [_ Hpure Hcomp Hfirst Hleft Happ] HO.
    constructor; [ exact HO | exact Hpure | exact Hcomp | exact Hfirst | exact Hleft
                 | exact Happ ].
  Qed.
End SameOutcomes.

(** ** The terminating outcomes of a computation *)

(** At the base they are a set of results; divergence is dropped. *)
Definition sliceNE {A} (d : divndNE A) : Pred A :=
  fun a => unOptionT (getNE d) (Some a).

(* ================================================================= *)
(** * The four SP readings                                            *)
(* ================================================================= *)

(** ** ASP *)

Definition aspPure {A} (d : divndNE A) : ASP A := aspArr (fun _ : unit => d).

Lemma aspPure_morphism :
  @MonadMorphism divndNE ASP Monad__divndNE Monad_ASP
    Eq1__divndNE Eq1_ASP (@aspPure).
Proof.
  exact (unit_input_morphism (@aspArr) aspArr_morphism (@aspArr_outcomes)
           ArrowLaws_ASPArr ArrowApplyLaws_ASPArr).
Qed.

#[global] Instance IsMonadMorphism_aspPure : IsMonadMorphism (@aspPure) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ aspPure_morphism.

(** ** DSLP *)

Definition dslpPure {A} (d : divndNE A) : DSLP A := dslpArr (fun _ : unit => d).

Lemma dslpPure_morphism :
  @MonadMorphism divndNE DSLP Monad__divndNE Monad_DSLP
    Eq1__divndNE Eq1_DSLP (@dslpPure).
Proof.
  exact (unit_input_morphism (@dslpArr) dslpArr_morphism (@dslpArr_outcomes)
           ArrowLaws_DSLPArr ArrowApplyLaws_DSLPArr).
Qed.

#[global] Instance IsMonadMorphism_dslpPure : IsMonadMorphism (@dslpPure) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ dslpPure_morphism.

(** ** DSP *)

Definition dspPure {A} (d : divndNE A) : DSP A := dspArr (fun _ : unit => d).

Lemma dspPure_morphism :
  @MonadMorphism divndNE DSP Monad__divndNE Monad_DSP
    Eq1__divndNE Eq1_DSP (@dspPure).
Proof.
  exact (unit_input_morphism (@dspArr) dspArr_morphism (@dspArr_outcomes)
           ArrowLaws_DSPArr ArrowApplyLaws_DSPArr).
Qed.

#[global] Instance IsMonadMorphism_dspPure : IsMonadMorphism (@dspPure) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ dspPure_morphism.

(** ** ASLP *)

Definition aslpPure {A} (d : divndNE A) : ASLP A := aslpArr (fun _ : unit => d).

Lemma aslpPure_morphism :
  @MonadMorphism divndNE ASLP Monad__divndNE Monad_ASLP
    Eq1__divndNE Eq1_ASLP (@aslpPure).
Proof.
  exact (unit_input_morphism (@aslpArr) aslpArr_morphism (@aslpArr_outcomes)
           ArrowLaws_ASLPArr ArrowApplyLaws_ASLPArr).
Qed.

#[global] Instance IsMonadMorphism_aslpPure : IsMonadMorphism (@aslpPure) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ aslpPure_morphism.

(* ================================================================= *)
(** * The readings of programs                                        *)
(* ================================================================= *)

(** A reading of a program is the reading of its denotation, [θ ∘ₘₘ denote]:
    a monad morphism by composition, for any events [E] with answers.  The
    triple of a reading [θ] of a program [t] is
    [triple (θ ∘ₘₘ @denote _ _) t k P Q]. *)

Section ProgramReadings.
  Context {E : Type -> Type} `{HE : HasAnswers E}.

  #[global] Instance IsMonadMorphism_dwpPure_denote :
    IsMonadMorphism (@dwpPure ∘ₘₘ @denote E HE) :=
    IsMonadMorphism_comp denote_morphism dwpPure_morphism.

  #[global] Instance IsMonadMorphism_dwlpPure_denote :
    IsMonadMorphism (@dwlpPure ∘ₘₘ @denote E HE) :=
    IsMonadMorphism_comp denote_morphism dwlpPure_morphism.

  #[global] Instance IsMonadMorphism_awpPure_denote :
    IsMonadMorphism (@awpPure ∘ₘₘ @denote E HE) :=
    IsMonadMorphism_comp denote_morphism awpPure_morphism.

  #[global] Instance IsMonadMorphism_awlpPure_denote :
    IsMonadMorphism (@awlpPure ∘ₘₘ @denote E HE) :=
    IsMonadMorphism_comp denote_morphism awlpPure_morphism.

  #[global] Instance IsMonadMorphism_aspPure_denote :
    IsMonadMorphism (@aspPure ∘ₘₘ @denote E HE) :=
    IsMonadMorphism_comp denote_morphism aspPure_morphism.

  #[global] Instance IsMonadMorphism_dslpPure_denote :
    IsMonadMorphism (@dslpPure ∘ₘₘ @denote E HE) :=
    IsMonadMorphism_comp denote_morphism dslpPure_morphism.

  #[global] Instance IsMonadMorphism_dspPure_denote :
    IsMonadMorphism (@dspPure ∘ₘₘ @denote E HE) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence_DSP) denote_morphism dspPure_morphism.

  #[global] Instance IsMonadMorphism_aslpPure_denote :
    IsMonadMorphism (@aslpPure ∘ₘₘ @denote E HE) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence_ASLP) denote_morphism aslpPure_morphism.
End ProgramReadings.

(** * The eight readings with state and exceptions, as lifts of the base ones

    WP   a base morphism [σ] lifts to
         [stateT_map S (optionT_map σ) : stdivexcndNE S ~> WStExc S]
         ([wpStExc_morphism]); [dwpStExc] &c. are the lifts of [dwpPure] &c.

    SP   a base arrow morphism [F] out of the Kleisli arrow of [divndNE]
         lifts through [state_option_arrow_morphism] and reads a
         computation [m] as the arrow [toStateExcKleisli S m] from
         [unit * S] ([spStExc F], [spStExc_morphism]); [aspStExc] &c. are
         the lifts of [aspArr] &c.

    Each has an [IsMonadMorphism] instance. *)

From Coq Require Import Morphisms RelationClasses.
From ExtLib Require Import Monad MonadState StateMonad OptionMonad.
From ITree Require Import Basics.Monad.
From ITree Require Basics.CategoryKleisli.
From Incorrectness.Lib.Arrow Require Import
  Arrow ArrowMonad ArrowMorphism KleisliArrow OptionArrowT StateArrowT.
From Incorrectness.Lib.Monad Require Import
  OrderedMonad.
From Incorrectness.Lib.Monad Require Import
  TransformerLaws.
From Incorrectness.WP Require Import
  WPure WPVariants.
From Incorrectness.SP Require Import
  SPostArr DSPASLPArr ASPMonad DSLPMonad DSPMonad ASLPMonad.

From Incorrectness.Verification.DivNonDet Require Import Computation.
From Incorrectness.Verification.DivNonDet Require Import Morphisms.
From Incorrectness.Verification.DivNonDetStExc Require Import Computation.

(** A base morphism into [WPure], under [stateT], and under [stateT] over
    [optionT]. *)
Section LiftedWP.
  Variable σ : forall A, divndNE A -> WPure A.
  Hypothesis Hσ :
    @MonadMorphism divndNE WPure Monad__divndNE Monad_WPure
      Eq1__divndNE Eq1_WPure σ.
  Variable S : Type.

  Theorem wpStExc_morphism :
    @MonadMorphism (stdivexcndNE S) (WStExc S) (Monad__stdivexcndNE S) (Monad__WStExc S)
      (Eq1__stdivexcndNE S) (Eq1__WStExc S) (stateT_map S (optionT_map σ)).
  Proof.
    exact (@MonadMorphism_stateT (optionT divndNE) (optionT WPure)
             (@Monad_optionT divndNE Monad__divndNE)
             (@Monad_optionT WPure Monad_WPure)
             (@Eq1_optionT divndNE Eq1__divndNE) (@Eq1_optionT WPure Eq1_WPure)
             (@Eq1Equivalence_optionT WPure Monad_WPure Eq1_WPure
                Eq1Equivalence_WPure)
             (@MonadLawsE_optionT WPure Monad_WPure Eq1_WPure
                Eq1Equivalence_WPure MonadLawsE_WPure)
             S (optionT_map σ)
             (@MonadMorphism_optionT divndNE WPure Monad__divndNE Monad_WPure
                Eq1__divndNE Eq1_WPure Eq1Equivalence_WPure MonadLawsE_WPure
                σ Hσ)).
  Qed.

End LiftedWP.

(** The same lift with a refined target: a morphism into [WPSub h]
    corestricted at the base ([DivNonDet/Morphisms.v]) lifts through
    [optionT] and then [stateT] to one into [WPSubStExc h S], by the same
    generic transformer theorems. *)

Section LiftedWPSub.
  Variable h : WPHealth.
  Variable σ : forall A, divndNE A -> WPSub h A.
  Hypothesis Hσ :
    @MonadMorphism divndNE (WPSub h) Monad__divndNE (Monad_WPSub h)
      Eq1__divndNE (Eq1_WPSub h) σ.
  Variable S : Type.

  Theorem wpSubStExc_morphism :
    @MonadMorphism (stdivexcndNE S) (WPSubStExc h S) (Monad__stdivexcndNE S)
      (Monad_WPSubStExc h S) (Eq1__stdivexcndNE S) (Eq1_WPSubStExc h S)
      (stateT_map S (optionT_map σ)).
  Proof.
    exact (@MonadMorphism_stateT (optionT divndNE) (optionT (WPSub h))
             (@Monad_optionT divndNE Monad__divndNE)
             (@Monad_optionT (WPSub h) (Monad_WPSub h))
             (@Eq1_optionT divndNE Eq1__divndNE)
             (@Eq1_optionT (WPSub h) (Eq1_WPSub h))
             (@Eq1Equivalence_optionT (WPSub h) (Monad_WPSub h) (Eq1_WPSub h)
                (Eq1Equivalence_WPSub h))
             (@MonadLawsE_optionT (WPSub h) (Monad_WPSub h) (Eq1_WPSub h)
                (Eq1Equivalence_WPSub h) (MonadLawsE_WPSub h))
             S (optionT_map σ)
             (@MonadMorphism_optionT divndNE (WPSub h) Monad__divndNE (Monad_WPSub h)
                Eq1__divndNE (Eq1_WPSub h) (Eq1Equivalence_WPSub h) (MonadLawsE_WPSub h)
                σ Hσ)).
  Qed.

End LiftedWPSub.
Definition dwpStExc {S A} (m : stdivexcndNE S A) : WStExc S A :=
  stateT_map S (optionT_map (@dwpPure)) A m.

Lemma dwpStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (WStExc S) (Monad__stdivexcndNE S) (Monad__WStExc S)
    (Eq1__stdivexcndNE S) (Eq1__WStExc S) (@dwpStExc S).
Proof. exact (wpStExc_morphism (@dwpPure) dwpPure_morphism S). Qed.
#[global] Instance IsMonadMorphism_dwpStExc (S : Type)
  : IsMonadMorphism (@dwpStExc S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (dwpStExc_morphism S).

Definition dwpStExc_DWPStExc {S A} (m : stdivexcndNE S A) : DWPStExc S A :=
  stateT_map S (optionT_map (@dwpPure_DWP)) A m.

Lemma dwpStExc_DWPStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (DWPStExc S) (Monad__stdivexcndNE S)
    (Monad_DWPStExc S) (Eq1__stdivexcndNE S) (Eq1_DWPStExc S) (@dwpStExc_DWPStExc S).
Proof. exact (wpSubStExc_morphism dwp_health (@dwpPure_DWP) dwpPure_DWP_morphism S). Qed.
Definition dwlpStExc {S A} (m : stdivexcndNE S A) : WStExc S A :=
  stateT_map S (optionT_map (@dwlpPure)) A m.

Lemma dwlpStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (WStExc S) (Monad__stdivexcndNE S) (Monad__WStExc S)
    (Eq1__stdivexcndNE S) (Eq1__WStExc S) (@dwlpStExc S).
Proof. exact (wpStExc_morphism (@dwlpPure) dwlpPure_morphism S). Qed.
#[global] Instance IsMonadMorphism_dwlpStExc (S : Type)
  : IsMonadMorphism (@dwlpStExc S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (dwlpStExc_morphism S).

Definition dwlpStExc_DWLPStExc {S A} (m : stdivexcndNE S A) : DWLPStExc S A :=
  stateT_map S (optionT_map (@dwlpPure_DWLP)) A m.

Lemma dwlpStExc_DWLPStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (DWLPStExc S) (Monad__stdivexcndNE S)
    (Monad_DWLPStExc S) (Eq1__stdivexcndNE S) (Eq1_DWLPStExc S) (@dwlpStExc_DWLPStExc S).
Proof. exact (wpSubStExc_morphism dwlp_health (@dwlpPure_DWLP) dwlpPure_DWLP_morphism S). Qed.
Definition awpStExc {S A} (m : stdivexcndNE S A) : WStExc S A :=
  stateT_map S (optionT_map (@awpPure)) A m.

Lemma awpStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (WStExc S) (Monad__stdivexcndNE S) (Monad__WStExc S)
    (Eq1__stdivexcndNE S) (Eq1__WStExc S) (@awpStExc S).
Proof. exact (wpStExc_morphism (@awpPure) awpPure_morphism S). Qed.
#[global] Instance IsMonadMorphism_awpStExc (S : Type)
  : IsMonadMorphism (@awpStExc S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (awpStExc_morphism S).

Definition awpStExc_AWPStExc {S A} (m : stdivexcndNE S A) : AWPStExc S A :=
  stateT_map S (optionT_map (@awpPure_AWP)) A m.

Lemma awpStExc_AWPStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (AWPStExc S) (Monad__stdivexcndNE S)
    (Monad_AWPStExc S) (Eq1__stdivexcndNE S) (Eq1_AWPStExc S) (@awpStExc_AWPStExc S).
Proof. exact (wpSubStExc_morphism awp_health (@awpPure_AWP) awpPure_AWP_morphism S). Qed.
Definition awlpStExc {S A} (m : stdivexcndNE S A) : WStExc S A :=
  stateT_map S (optionT_map (@awlpPure)) A m.

Lemma awlpStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (WStExc S) (Monad__stdivexcndNE S) (Monad__WStExc S)
    (Eq1__stdivexcndNE S) (Eq1__WStExc S) (@awlpStExc S).
Proof. exact (wpStExc_morphism (@awlpPure) awlpPure_morphism S). Qed.
#[global] Instance IsMonadMorphism_awlpStExc (S : Type)
  : IsMonadMorphism (@awlpStExc S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (awlpStExc_morphism S).

Definition awlpStExc_AWLPStExc {S A} (m : stdivexcndNE S A) : AWLPStExc S A :=
  stateT_map S (optionT_map (@awlpPure_AWLP)) A m.

Lemma awlpStExc_AWLPStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (AWLPStExc S) (Monad__stdivexcndNE S)
    (Monad_AWLPStExc S) (Eq1__stdivexcndNE S) (Eq1_AWLPStExc S) (@awlpStExc_AWLPStExc S).
Proof. exact (wpSubStExc_morphism awlp_health (@awlpPure_AWLP) awlpPure_AWLP_morphism S). Qed.

(** Completeness lifts here too, by the same pointwise argument: [optionT]
    only wraps, so the base construction applies at [option (A * S)]. *)

Definition dwpProgramStExc {S A} (w : DWPStExc S A) : stdivexcndNE S A :=
  mkStateT (fun s => mkOptionT (dwpProgram (unOptionT (runStateT w s)))).

Theorem dwpStExc_DWPStExc_complete {S A} (w : DWPStExc S A) :
  eq1 (dwpStExc_DWPStExc (dwpProgramStExc w)) w.
Proof. intro s. exact (dwpPure_DWP_complete (unOptionT (runStateT w s))). Qed.

Definition dwlpProgramStExc {S A} (w : DWLPStExc S A) : stdivexcndNE S A :=
  mkStateT (fun s => mkOptionT (dwlpProgram (unOptionT (runStateT w s)))).

Theorem dwlpStExc_DWLPStExc_complete {S A} (w : DWLPStExc S A) :
  eq1 (dwlpStExc_DWLPStExc (dwlpProgramStExc w)) w.
Proof. intro s. exact (dwlpPure_DWLP_complete (unOptionT (runStateT w s))). Qed.

Definition awpProgramStExc {S A} (w : AWPStExc S A) : stdivexcndNE S A :=
  mkStateT (fun s => mkOptionT (awpProgram (unOptionT (runStateT w s)))).

Theorem awpStExc_AWPStExc_complete {S A} (w : AWPStExc S A) :
  eq1 (awpStExc_AWPStExc (awpProgramStExc w)) w.
Proof. intro s. exact (awpPure_AWP_complete (unOptionT (runStateT w s))). Qed.

Definition awlpProgramStExc {S A} (w : AWLPStExc S A) : stdivexcndNE S A :=
  mkStateT (fun s => mkOptionT (awlpProgram (unOptionT (runStateT w s)))).

Theorem awlpStExc_AWLPStExc_complete {S A} (w : AWLPStExc S A) :
  eq1 (awlpStExc_AWLPStExc (awlpProgramStExc w)) w.
Proof. intro s. exact (awlpPure_AWLP_complete (unOptionT (runStateT w s))). Qed.
(* ================================================================= *)
(** * SP: the base arrow morphisms, lifted by the arrow transformers    *)
(* ================================================================= *)

(** A computation with state and exceptions is the arrow
    [toStateExcKleisli S m] from [unit * S] to [option (A * S)],
    [fun p => unOptionT (runStateT m (snd p))] ([KleisliArrow.v]).  The
    lift of a base arrow morphism [F] through [state_option_arrow_morphism]
    is [F] at the input paired with the state and the output
    [option (A * S)], and [spStExc F m] applies it to that arrow.  At the
    input [unit] the lift is a monad morphism ([arrow_morphism_monad]), and
    [toStateExcKleisli] is one up to equality of outcomes
    ([toStateExcKleisli_morphism] at [sameOutcomes]), so when [F] depends on
    the outcomes alone [spStExc F] is a monad morphism. *)

Local Notation Kl := (CategoryKleisli.Kleisli divndNE).
Local Notation Arrow_Kl := (@Arrow_Kleisli divndNE Monad__divndNE).
Local Notation ArrowChoice_Kl := (@ArrowChoice_Kleisli divndNE Monad__divndNE).
Local Notation ArrowApply_Kl := (@ArrowApply_Kleisli divndNE Monad__divndNE).
Local Notation ArrowEq_Kl :=
  (@ArrowEq_Kleisli divndNE Monad__divndNE Eq1__divndNE Eq1Equivalence__divndNE).

Section SPMorphisms.
  Context {arr : Type -> Type -> Type}
    {HA : Arrow arr} {HC : @ArrowChoice arr HA} {HX : @ArrowApply arr HA}
    {HE : ArrowEq arr}.
  Variable F : forall B A, Kl B A -> arr B A.

  Local Notation OA := (optionArrT arr).
  Local Notation Arrow_OA := (@Arrow_optionArrT arr HA HC).
  Local Notation Apply_OA := (@ArrowApply_optionArrT arr HA HC HX).
  Local Notation Eq_OA := (@ArrowEq_optionArrT arr HE).

  Definition spStExc {S A} (m : stdivexcndNE S A) : stateArrT S OA unit A :=
    state_arrow_map S (option_arrow_map F) unit A (toStateExcKleisli S m).

  Hypothesis HF :
    ArrowMorphism Arrow_Kl ArrowChoice_Kl ArrowApply_Kl ArrowEq_Kl HA HC HX HE F.
  Hypothesis HO : forall B A (f g : Kl B A),
    (forall b o, unOptionT (getNE (f b)) o <-> unOptionT (getNE (g b)) o) ->
    @arrow_eq arr HE B A (F B A f) (F B A g).
  Hypothesis HL : @ArrowLaws arr HA HE.
  Hypothesis HCL : @ArrowChoiceLaws arr HA HC HE.
  Hypothesis HXL : @ArrowApplyLaws arr HA HX HE.

  Theorem spStExc_morphism (S : Type) :
    @MonadMorphism (stdivexcndNE S) (stateArrT S OA unit) (Monad__stdivexcndNE S)
      (@Monad_Arrow (stateArrT S OA) (@Arrow_stateArrT S OA Arrow_OA)
         (@ArrowApply_stateArrT S OA Arrow_OA Apply_OA) unit)
      (Eq1__stdivexcndNE S)
      (@Eq1_Arrow (stateArrT S OA) (@ArrowEq_stateArrT S OA Eq_OA) unit)
      (fun A => @spStExc S A).
  Proof.
    pose proof (@MonadMorphism_comp (stateT S (optionT divndNE))
      (stateArrT S (optionArrT Kl) unit) (stateArrT S OA unit) _ _ _ _ _ _
      (@Eq1Equivalence_Arrow (stateArrT S OA) (@Arrow_stateArrT S OA Arrow_OA)
         (@ArrowApply_stateArrT S OA Arrow_OA Apply_OA)
         (@ArrowEq_stateArrT S OA Eq_OA) unit)
      (@toStateExcKleisli divndNE S)
      (fun A => state_arrow_map S (option_arrow_map F) unit A)
      (@toStateExcKleisli_morphism divndNE Monad__divndNE sameOutcomes
         Eq1Equivalence_sameOutcomes MonadLawsE_sameOutcomes S)
      (arrow_morphism_monad (state_arrow_map S (option_arrow_map F))
         (state_option_arrow_morphism F (sameOutcomes_morphism F HF HO) HL S HCL HXL)
         (@ArrowLaws_stateArrT S OA Arrow_OA Eq_OA
            (@ArrowLaws_optionArrT arr HA HC HE HL HCL))
         unit
         (@ArrowApplyLaws_stateArrT S OA Arrow_OA Apply_OA Eq_OA
            (@ArrowLaws_optionArrT arr HA HC HE HL HCL)
            (@ArrowApplyLaws_optionArrT arr HA HC HX HE HL HCL HXL)))) as HM.
    constructor.
    - intros A x y H. apply (mm_proper HM). intros s o.
      exact (eq1_outcomes _ _ (H s) o).
    - intros A a. exact (mm_ret HM a).
    - intros A B m k. exact (mm_bind HM m k).
  Qed.
End SPMorphisms.

(** ** The four SP readings with state and exceptions

    [aspStExc m] is [aspArr (toStateExcKleisli S m)], and likewise for the
    other three. *)

Definition aspStExc {S A} (m : stdivexcndNE S A) : ASPStExc S A :=
  spStExc (@aspArr) m.

Lemma aspStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (ASPStExc S) (Monad__stdivexcndNE S) (Monad_ASPStExc S)
    (Eq1__stdivexcndNE S) (Eq1_ASPStExc S) (@aspStExc S).
Proof.
  exact (spStExc_morphism (@aspArr) aspArr_morphism (@aspArr_outcomes)
           ArrowLaws_ASPArr ArrowChoiceLaws_ASPArr ArrowApplyLaws_ASPArr S).
Qed.
#[global] Instance IsMonadMorphism_aspStExc (S : Type)
  : IsMonadMorphism (@aspStExc S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (aspStExc_morphism S).

Definition dslpStExc {S A} (m : stdivexcndNE S A) : DSLPStExc S A :=
  spStExc (@dslpArr) m.

Lemma dslpStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (DSLPStExc S) (Monad__stdivexcndNE S) (Monad_DSLPStExc S)
    (Eq1__stdivexcndNE S) (Eq1_DSLPStExc S) (@dslpStExc S).
Proof.
  exact (spStExc_morphism (@dslpArr) dslpArr_morphism (@dslpArr_outcomes)
           ArrowLaws_DSLPArr ArrowChoiceLaws_DSLPArr ArrowApplyLaws_DSLPArr S).
Qed.
#[global] Instance IsMonadMorphism_dslpStExc (S : Type)
  : IsMonadMorphism (@dslpStExc S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (dslpStExc_morphism S).

Definition dspStExc {S A} (m : stdivexcndNE S A) : DSPStExc S A :=
  spStExc (@dspArr) m.

Lemma dspStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (DSPStExc S) (Monad__stdivexcndNE S) (Monad_DSPStExc S)
    (Eq1__stdivexcndNE S) (Eq1_DSPStExc S) (@dspStExc S).
Proof.
  exact (spStExc_morphism (@dspArr) dspArr_morphism (@dspArr_outcomes)
           ArrowLaws_DSPArr ArrowChoiceLaws_DSPArr ArrowApplyLaws_DSPArr S).
Qed.
#[global] Instance IsMonadMorphism_dspStExc (S : Type)
  : IsMonadMorphism (@dspStExc S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (dspStExc_morphism S).

Definition aslpStExc {S A} (m : stdivexcndNE S A) : ASLPStExc S A :=
  spStExc (@aslpArr) m.

Lemma aslpStExc_morphism (S : Type) :
  @MonadMorphism (stdivexcndNE S) (ASLPStExc S) (Monad__stdivexcndNE S) (Monad_ASLPStExc S)
    (Eq1__stdivexcndNE S) (Eq1_ASLPStExc S) (@aslpStExc S).
Proof.
  exact (spStExc_morphism (@aslpArr) aslpArr_morphism (@aslpArr_outcomes)
           ArrowLaws_ASLPArr ArrowChoiceLaws_ASLPArr ArrowApplyLaws_ASLPArr S).
Qed.
#[global] Instance IsMonadMorphism_aslpStExc (S : Type)
  : IsMonadMorphism (@aslpStExc S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (aslpStExc_morphism S).

(* ================================================================= *)
(** * The readings of programs                                        *)
(* ================================================================= *)

(** A reading of a program is the reading of its denotation,
    [θ ∘ₘₘ denoteStExc]: a monad morphism by composition, for any events [E]
    with answers. *)

Section ProgramReadings.
  Context {E : Type -> Type} `{HE : HasAnswers E} (S : Type).

  #[global] Instance IsMonadMorphism_dwpStExc_denoteStExc :
    IsMonadMorphism (@dwpStExc S ∘ₘₘ @denoteStExc E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence_stateT S (optionT WPure))
      (@denoteStExc_morphism E HE S) (dwpStExc_morphism S).

  #[global] Instance IsMonadMorphism_dwlpStExc_denoteStExc :
    IsMonadMorphism (@dwlpStExc S ∘ₘₘ @denoteStExc E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence_stateT S (optionT WPure))
      (@denoteStExc_morphism E HE S) (dwlpStExc_morphism S).

  #[global] Instance IsMonadMorphism_awpStExc_denoteStExc :
    IsMonadMorphism (@awpStExc S ∘ₘₘ @denoteStExc E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence_stateT S (optionT WPure))
      (@denoteStExc_morphism E HE S) (awpStExc_morphism S).

  #[global] Instance IsMonadMorphism_awlpStExc_denoteStExc :
    IsMonadMorphism (@awlpStExc S ∘ₘₘ @denoteStExc E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence_stateT S (optionT WPure))
      (@denoteStExc_morphism E HE S) (awlpStExc_morphism S).

  #[global] Instance IsMonadMorphism_aspStExc_denoteStExc :
    IsMonadMorphism (@aspStExc S ∘ₘₘ @denoteStExc E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence_ASPStExc S)
      (@denoteStExc_morphism E HE S) (aspStExc_morphism S).

  #[global] Instance IsMonadMorphism_dslpStExc_denoteStExc :
    IsMonadMorphism (@dslpStExc S ∘ₘₘ @denoteStExc E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence_DSLPStExc S)
      (@denoteStExc_morphism E HE S) (dslpStExc_morphism S).

  #[global] Instance IsMonadMorphism_dspStExc_denoteStExc :
    IsMonadMorphism (@dspStExc S ∘ₘₘ @denoteStExc E HE S) :=
    IsMonadMorphism_comp (EqW := @Eq1Equivalence_Arrow (DSPStExcArr S) _ _ (ArrowEq_DSPStExcArr S) unit)
      (@denoteStExc_morphism E HE S) (dspStExc_morphism S).

  #[global] Instance IsMonadMorphism_aslpStExc_denoteStExc :
    IsMonadMorphism (@aslpStExc S ∘ₘₘ @denoteStExc E HE S) :=
    IsMonadMorphism_comp (EqW := @Eq1Equivalence_Arrow (ASLPStExcArr S) _ _ (ArrowEq_ASLPStExcArr S) unit)
      (@denoteStExc_morphism E HE S) (aslpStExc_morphism S).
End ProgramReadings.

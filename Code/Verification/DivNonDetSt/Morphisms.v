(** * The eight readings with state, as lifts of the base ones

    WP   a base morphism [σ : divndNE ~> WPure] lifts to
         [stateT_map S σ : stdivndNE S ~> WSt S] ([wpSt_morphism], by
         [MonadMorphism_stateT]); [dwpSt] &c. are the lifts of [dwpPure] &c.

    SP   a base arrow morphism [F] out of the Kleisli arrow of [divndNE]
         lifts through [state_arrow_morphism] and reads a computation [m]
         as the arrow [toStateKleisli S m] from [unit * S] ([spSt F],
         [spSt_morphism]); [aspSt] &c. are the lifts of [aspArr] &c.

    Each has an [IsMonadMorphism] instance. *)

From Coq Require Import Morphisms RelationClasses.
From ExtLib Require Import Monad MonadState StateMonad OptionMonad.
From ITree Require Import Basics.Monad.
From ITree Require Basics.CategoryKleisli.
From Incorrectness.Lib.Arrow Require Import
  Arrow ArrowMonad ArrowMorphism KleisliArrow StateArrowT.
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
From Incorrectness.Verification.DivNonDetSt Require Import Computation.

(** A base morphism into [WPure], under [stateT], and under [stateT] over
    [optionT]. *)
Section LiftedWP.
  Variable σ : forall A, divndNE A -> WPure A.
  Hypothesis Hσ :
    @MonadMorphism divndNE WPure Monad__divndNE Monad_WPure
      Eq1__divndNE Eq1_WPure σ.
  Variable S : Type.

  Theorem wpSt_morphism :
    @MonadMorphism (stdivndNE S) (WSt S) (Monad__stdivndNE S) (Monad__WSt S)
      (Eq1__stdivndNE S) (Eq1__WSt S) (stateT_map S σ).
  Proof.
    exact (@MonadMorphism_stateT divndNE WPure Monad__divndNE Monad_WPure
             Eq1__divndNE Eq1_WPure Eq1Equivalence_WPure MonadLawsE_WPure
             S σ Hσ).
  Qed.

End LiftedWP.

Definition dwpSt {S A} (m : stdivndNE S A) : WSt S A :=
  stateT_map S (@dwpPure) A m.

Lemma dwpSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (WSt S) (Monad__stdivndNE S) (Monad__WSt S)
    (Eq1__stdivndNE S) (Eq1__WSt S) (@dwpSt S).
Proof. exact (wpSt_morphism (@dwpPure) dwpPure_morphism S). Qed.
#[global] Instance IsMonadMorphism_dwpSt (S : Type) :
  IsMonadMorphism (@dwpSt S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (dwpSt_morphism S).

Definition dwpSt_DWPSt {S A} (m : stdivndNE S A) : DWPSt S A := stateT_map S (@dwpPure_DWP) A m.

Lemma dwpSt_DWPSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (DWPSt S) (Monad__stdivndNE S) (Monad_DWPSt S)
    (Eq1__stdivndNE S) (Eq1_DWPSt S) (@dwpSt_DWPSt S).
Proof.
  exact (@MonadMorphism_stateT divndNE DWP Monad__divndNE Monad_DWP
           Eq1__divndNE Eq1_DWP Eq1Equivalence_DWP MonadLawsE_DWP
           S (@dwpPure_DWP) dwpPure_DWP_morphism).
Qed.

Definition dwlpSt {S A} (m : stdivndNE S A) : WSt S A :=
  stateT_map S (@dwlpPure) A m.

Lemma dwlpSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (WSt S) (Monad__stdivndNE S) (Monad__WSt S)
    (Eq1__stdivndNE S) (Eq1__WSt S) (@dwlpSt S).
Proof. exact (wpSt_morphism (@dwlpPure) dwlpPure_morphism S). Qed.
#[global] Instance IsMonadMorphism_dwlpSt (S : Type) :
  IsMonadMorphism (@dwlpSt S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (dwlpSt_morphism S).

Definition dwlpSt_DWLPSt {S A} (m : stdivndNE S A) : DWLPSt S A := stateT_map S (@dwlpPure_DWLP) A m.

Lemma dwlpSt_DWLPSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (DWLPSt S) (Monad__stdivndNE S) (Monad_DWLPSt S)
    (Eq1__stdivndNE S) (Eq1_DWLPSt S) (@dwlpSt_DWLPSt S).
Proof.
  exact (@MonadMorphism_stateT divndNE DWLP Monad__divndNE Monad_DWLP
           Eq1__divndNE Eq1_DWLP Eq1Equivalence_DWLP MonadLawsE_DWLP
           S (@dwlpPure_DWLP) dwlpPure_DWLP_morphism).
Qed.

Definition awpSt {S A} (m : stdivndNE S A) : WSt S A :=
  stateT_map S (@awpPure) A m.

Lemma awpSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (WSt S) (Monad__stdivndNE S) (Monad__WSt S)
    (Eq1__stdivndNE S) (Eq1__WSt S) (@awpSt S).
Proof. exact (wpSt_morphism (@awpPure) awpPure_morphism S). Qed.
#[global] Instance IsMonadMorphism_awpSt (S : Type) :
  IsMonadMorphism (@awpSt S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (awpSt_morphism S).

Definition awpSt_AWPSt {S A} (m : stdivndNE S A) : AWPSt S A := stateT_map S (@awpPure_AWP) A m.

Lemma awpSt_AWPSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (AWPSt S) (Monad__stdivndNE S) (Monad_AWPSt S)
    (Eq1__stdivndNE S) (Eq1_AWPSt S) (@awpSt_AWPSt S).
Proof.
  exact (@MonadMorphism_stateT divndNE AWP Monad__divndNE Monad_AWP
           Eq1__divndNE Eq1_AWP Eq1Equivalence_AWP MonadLawsE_AWP
           S (@awpPure_AWP) awpPure_AWP_morphism).
Qed.

Definition awlpSt {S A} (m : stdivndNE S A) : WSt S A :=
  stateT_map S (@awlpPure) A m.

Lemma awlpSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (WSt S) (Monad__stdivndNE S) (Monad__WSt S)
    (Eq1__stdivndNE S) (Eq1__WSt S) (@awlpSt S).
Proof. exact (wpSt_morphism (@awlpPure) awlpPure_morphism S). Qed.

#[global] Instance IsMonadMorphism_awlpSt (S : Type) :
  IsMonadMorphism (@awlpSt S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (awlpSt_morphism S).

Definition awlpSt_AWLPSt {S A} (m : stdivndNE S A) : AWLPSt S A := stateT_map S (@awlpPure_AWLP) A m.

Lemma awlpSt_AWLPSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (AWLPSt S) (Monad__stdivndNE S) (Monad_AWLPSt S)
    (Eq1__stdivndNE S) (Eq1_AWLPSt S) (@awlpSt_AWLPSt S).
Proof.
  exact (@MonadMorphism_stateT divndNE AWLP Monad__divndNE Monad_AWLP
           Eq1__divndNE Eq1_AWLP Eq1Equivalence_AWLP MonadLawsE_AWLP
           S (@awlpPure_AWLP) awlpPure_AWLP_morphism).
Qed.

(** Completeness lifts pointwise: [stateT] is a function space and its
    [eq1] is pointwise, so applying the base construction at each start
    state suffices.  Every element of a refined stateful monad is therefore
    the reading of a stateful computation. *)

Definition dwpProgramSt {S A} (w : DWPSt S A) : stdivndNE S A :=
  mkStateT (fun s => dwpProgram (runStateT w s)).

Theorem dwpSt_DWPSt_complete {S A} (w : DWPSt S A) :
  eq1 (dwpSt_DWPSt (dwpProgramSt w)) w.
Proof. intro s. exact (dwpPure_DWP_complete (runStateT w s)). Qed.

Definition dwlpProgramSt {S A} (w : DWLPSt S A) : stdivndNE S A :=
  mkStateT (fun s => dwlpProgram (runStateT w s)).

Theorem dwlpSt_DWLPSt_complete {S A} (w : DWLPSt S A) :
  eq1 (dwlpSt_DWLPSt (dwlpProgramSt w)) w.
Proof. intro s. exact (dwlpPure_DWLP_complete (runStateT w s)). Qed.

Definition awpProgramSt {S A} (w : AWPSt S A) : stdivndNE S A :=
  mkStateT (fun s => awpProgram (runStateT w s)).

Theorem awpSt_AWPSt_complete {S A} (w : AWPSt S A) :
  eq1 (awpSt_AWPSt (awpProgramSt w)) w.
Proof. intro s. exact (awpPure_AWP_complete (runStateT w s)). Qed.

Definition awlpProgramSt {S A} (w : AWLPSt S A) : stdivndNE S A :=
  mkStateT (fun s => awlpProgram (runStateT w s)).

Theorem awlpSt_AWLPSt_complete {S A} (w : AWLPSt S A) :
  eq1 (awlpSt_AWLPSt (awlpProgramSt w)) w.
Proof. intro s. exact (awlpPure_AWLP_complete (runStateT w s)). Qed.

(* ================================================================= *)
(** * SP: the base arrow morphisms, lifted by the state arrow transformer *)
(* ================================================================= *)

(** A computation with state is the arrow [toStateKleisli S m] from
    [unit * S], [fun p => runStateT m (snd p)] ([KleisliArrow.v]).  The
    lift of a base arrow morphism [F] through [state_arrow_morphism] is [F]
    at the input and output paired with the state, and [spSt F m] applies it
    to that arrow.  At the input [unit] the lift is a monad morphism
    ([arrow_morphism_monad]), and [toStateKleisli] is one up to equality of
    outcomes ([toStateKleisli_morphism] at [sameOutcomes]), so when [F]
    depends on the outcomes alone [spSt F] is a monad morphism. *)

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

  Definition spSt {S A} (m : stdivndNE S A) : stateArrT S arr unit A :=
    state_arrow_map S F unit A (toStateKleisli S m).

  Hypothesis HF :
    ArrowMorphism Arrow_Kl ArrowChoice_Kl ArrowApply_Kl ArrowEq_Kl HA HC HX HE F.
  Hypothesis HO : forall B A (f g : Kl B A),
    (forall b o, unOptionT (getNE (f b)) o <-> unOptionT (getNE (g b)) o) ->
    @arrow_eq arr HE B A (F B A f) (F B A g).
  Hypothesis HL : @ArrowLaws arr HA HE.
  Hypothesis HXL : @ArrowApplyLaws arr HA HX HE.

  Theorem spSt_morphism (S : Type) :
    @MonadMorphism (stdivndNE S) (stateArrT S arr unit) (Monad__stdivndNE S)
      (@Monad_Arrow (stateArrT S arr) (@Arrow_stateArrT S arr HA)
         (@ArrowApply_stateArrT S arr HA HX) unit)
      (Eq1__stdivndNE S)
      (@Eq1_Arrow (stateArrT S arr) (@ArrowEq_stateArrT S arr HE) unit)
      (fun A => @spSt S A).
  Proof.
    pose proof (@MonadMorphism_comp (stateT S divndNE) (stateArrT S Kl unit)
      (stateArrT S arr unit) _ _ _ _ _ _
      (@Eq1Equivalence_Arrow (stateArrT S arr) (@Arrow_stateArrT S arr HA)
         (@ArrowApply_stateArrT S arr HA HX) (@ArrowEq_stateArrT S arr HE) unit)
      (@toStateKleisli divndNE S) (fun A => state_arrow_map S F unit A)
      (@toStateKleisli_morphism divndNE Monad__divndNE sameOutcomes
         Eq1Equivalence_sameOutcomes MonadLawsE_sameOutcomes S)
      (arrow_morphism_monad (state_arrow_map S F)
         (state_arrow_morphism F (sameOutcomes_morphism F HF HO) HL S HXL)
         (@ArrowLaws_stateArrT S arr HA HE HL) unit
         (@ArrowApplyLaws_stateArrT S arr HA HX HE HL HXL))) as HM.
    constructor.
    - intros A x y H. apply (mm_proper HM). intros s o.
      exact (eq1_outcomes _ _ (H s) o).
    - intros A a. exact (mm_ret HM a).
    - intros A B m k. exact (mm_bind HM m k).
  Qed.
End SPMorphisms.

(** ** The four SP readings with state

    [aspSt m] is [aspArr (toStateKleisli S m)], and likewise for the other
    three. *)

Definition aspSt {S A} (m : stdivndNE S A) : ASPSt S A := spSt (@aspArr) m.

Lemma aspSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (ASPSt S) (Monad__stdivndNE S) (Monad_ASPSt S)
    (Eq1__stdivndNE S) (Eq1_ASPSt S) (@aspSt S).
Proof.
  exact (spSt_morphism (@aspArr) aspArr_morphism (@aspArr_outcomes)
           ArrowLaws_ASPArr ArrowApplyLaws_ASPArr S).
Qed.
#[global] Instance IsMonadMorphism_aspSt (S : Type) :
  IsMonadMorphism (@aspSt S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (aspSt_morphism S).

Definition dslpSt {S A} (m : stdivndNE S A) : DSLPSt S A := spSt (@dslpArr) m.

Lemma dslpSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (DSLPSt S) (Monad__stdivndNE S) (Monad_DSLPSt S)
    (Eq1__stdivndNE S) (Eq1_DSLPSt S) (@dslpSt S).
Proof.
  exact (spSt_morphism (@dslpArr) dslpArr_morphism (@dslpArr_outcomes)
           ArrowLaws_DSLPArr ArrowApplyLaws_DSLPArr S).
Qed.
#[global] Instance IsMonadMorphism_dslpSt (S : Type) :
  IsMonadMorphism (@dslpSt S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (dslpSt_morphism S).

Definition dspSt {S A} (m : stdivndNE S A) : DSPSt S A := spSt (@dspArr) m.

Lemma dspSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (DSPSt S) (Monad__stdivndNE S) (Monad_DSPSt S)
    (Eq1__stdivndNE S) (Eq1_DSPSt S) (@dspSt S).
Proof.
  exact (spSt_morphism (@dspArr) dspArr_morphism (@dspArr_outcomes)
           ArrowLaws_DSPArr ArrowApplyLaws_DSPArr S).
Qed.
#[global] Instance IsMonadMorphism_dspSt (S : Type) :
  IsMonadMorphism (@dspSt S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (dspSt_morphism S).

Definition aslpSt {S A} (m : stdivndNE S A) : ASLPSt S A := spSt (@aslpArr) m.

Lemma aslpSt_morphism (S : Type) :
  @MonadMorphism (stdivndNE S) (ASLPSt S) (Monad__stdivndNE S) (Monad_ASLPSt S)
    (Eq1__stdivndNE S) (Eq1_ASLPSt S) (@aslpSt S).
Proof.
  exact (spSt_morphism (@aslpArr) aslpArr_morphism (@aslpArr_outcomes)
           ArrowLaws_ASLPArr ArrowApplyLaws_ASLPArr S).
Qed.
#[global] Instance IsMonadMorphism_aslpSt (S : Type) :
  IsMonadMorphism (@aslpSt S) :=
  @Build_IsMonadMorphism _ _ _ _ _ _ _ (aslpSt_morphism S).

(* ================================================================= *)
(** * The readings of programs                                        *)
(* ================================================================= *)

(** A reading of a program is the reading of its denotation,
    [θ ∘ₘₘ denoteSt]: a monad morphism by composition, for any events [E]
    with answers. *)

Section ProgramReadings.
  Context {E : Type -> Type} `{HE : HasAnswers E} (S : Type).

  #[global] Instance IsMonadMorphism_dwpSt_denoteSt :
    IsMonadMorphism (@dwpSt S ∘ₘₘ @denoteSt E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence__WSt S)
      (@denoteSt_morphism E HE S) (dwpSt_morphism S).

  #[global] Instance IsMonadMorphism_dwlpSt_denoteSt :
    IsMonadMorphism (@dwlpSt S ∘ₘₘ @denoteSt E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence__WSt S)
      (@denoteSt_morphism E HE S) (dwlpSt_morphism S).

  #[global] Instance IsMonadMorphism_awpSt_denoteSt :
    IsMonadMorphism (@awpSt S ∘ₘₘ @denoteSt E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence__WSt S)
      (@denoteSt_morphism E HE S) (awpSt_morphism S).

  #[global] Instance IsMonadMorphism_awlpSt_denoteSt :
    IsMonadMorphism (@awlpSt S ∘ₘₘ @denoteSt E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence__WSt S)
      (@denoteSt_morphism E HE S) (awlpSt_morphism S).

  #[global] Instance IsMonadMorphism_aspSt_denoteSt :
    IsMonadMorphism (@aspSt S ∘ₘₘ @denoteSt E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence_ASPSt S)
      (@denoteSt_morphism E HE S) (aspSt_morphism S).

  #[global] Instance IsMonadMorphism_dslpSt_denoteSt :
    IsMonadMorphism (@dslpSt S ∘ₘₘ @denoteSt E HE S) :=
    IsMonadMorphism_comp (EqW := Eq1Equivalence_DSLPSt S)
      (@denoteSt_morphism E HE S) (dslpSt_morphism S).

  #[global] Instance IsMonadMorphism_dspSt_denoteSt :
    IsMonadMorphism (@dspSt S ∘ₘₘ @denoteSt E HE S) :=
    IsMonadMorphism_comp (EqW := @Eq1Equivalence_Arrow (DSPStArr S) _ _ (ArrowEq_DSPStArr S) unit)
      (@denoteSt_morphism E HE S) (dspSt_morphism S).

  #[global] Instance IsMonadMorphism_aslpSt_denoteSt :
    IsMonadMorphism (@aslpSt S ∘ₘₘ @denoteSt E HE S) :=
    IsMonadMorphism_comp (EqW := @Eq1Equivalence_Arrow (ASLPStArr S) _ _ (ArrowEq_ASLPStArr S) unit)
      (@denoteSt_morphism E HE S) (aslpSt_morphism S).
End ProgramReadings.

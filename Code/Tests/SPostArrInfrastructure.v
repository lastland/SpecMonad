(** * Infrastructure regression for the fundamental SP arrow interface.

    Standalone checks that [SPostArr.v] alone supports downstream
    clients, with no import of the SP monad files: the four canonical law
    packages resolve; the moved DSP/ASLP binary stacks and explicit
    dictionaries are available; and split DSP composition is
    distinguished from naive transformer composition on a concrete
    reachability example. *)

From Incorrectness.Lib.Arrow Require
  Import Arrow ArrowMonad OptionArrowT StateArrowT.
From Incorrectness.SP Require Import SPostArr DSPASLPArr.

Local Obligation Tactic := idtac.

(** ** Canonical law packages resolve through the fundamental interface *)

Definition asp_laws_resolved : ArrowLaws ASPArr := _.
Definition asp_choice_laws_resolved : ArrowChoiceLaws ASPArr := _.
Definition asp_apply_laws_resolved : ArrowApplyLaws ASPArr := _.

Definition dslp_laws_resolved : ArrowLaws DSLPArr := _.
Definition dslp_choice_laws_resolved : ArrowChoiceLaws DSLPArr := _.
Definition dslp_apply_laws_resolved : ArrowApplyLaws DSLPArr := _.

Definition dsp_laws_resolved : ArrowLaws DSPArr := _.
Definition dsp_choice_laws_resolved : ArrowChoiceLaws DSPArr := _.
Definition dsp_apply_laws_resolved : ArrowApplyLaws DSPArr := _.

Definition aslp_laws_resolved : ArrowLaws ASLPArr := _.
Definition aslp_choice_laws_resolved : ArrowChoiceLaws ASLPArr := _.
Definition aslp_apply_laws_resolved : ArrowApplyLaws ASLPArr := _.

(** The compatibility law packages remain transparent copies of the
    canonical ones, so both spellings denote one dictionary. *)
Example asp_compat_laws_identity :
  ArrowLaws_PureASPostArr = ArrowLaws_ASPArr.
Proof. reflexivity. Qed.

Example dslp_compat_apply_laws_identity :
  ArrowApplyLaws_PureDSLPostArr = ArrowApplyLaws_DSLPArr.
Proof. reflexivity. Qed.

(** ** Moved DSP/ASLP binary stacks and constructors are available *)

Definition dsp_stexc_apply_laws_resolved : ArrowApplyLaws (DSPStExcArr bool) :=
  ArrowApplyLaws_DSPStExcArr bool.
Definition aslp_st_laws_resolved : ArrowLaws (ASLPStArr bool) :=
  ArrowLaws_ASLPStArr bool.
Definition aslp_opt_apply_resolved : ArrowApply optASLP := ArrowApply_optASLP.

(** The moved state-option DSP application dictionary is exactly the
    generic state-over-option application at the canonical DSP
    dictionaries. *)
Example dsp_stexc_apply_dictionary_shape :
  ArrowApply_DSPStExcArr bool =
  @ArrowApply_stateArrT bool (optionArrT DSPArr)
    (@Arrow_optionArrT DSPArr Arrow_DSPArr ArrowChoice_DSPArr)
    (@ArrowApply_optionArrT DSPArr Arrow_DSPArr ArrowChoice_DSPArr
       ArrowApply_DSPArr).
Proof. reflexivity. Qed.

(** ** Split DSP composition is not transformer composition

    [f_ex] produces [true] from [true] and nothing from [false], and
    [g_ex] produces [tt] from both inputs.  The composed arrow accepts
    [tt] at the singleton [eq true]: [tt] is reached only from [true].
    Feeding the transformer of [f_ex] to [g_ex] directly instead forces
    [g_ex]'s demonic conjunct to demand the predicate at [false] too --
    an intermediate [f_ex] never produces. *)

#[program] Definition f_ex : DSPArr bool bool := fun P y => y = true /\ P true.
Next Obligation.
  split; [| split ].
  - intros P Q HPQ y [Hy Hp]. exact (conj Hy (HPQ true Hp)).
  - intros y [_ Hf]. exact Hf.
  - intros J [j0] p y. split.
    + intros [Hy H] j. exact (conj Hy (H j)).
    + intro H. split; [ exact (proj1 (H j0)) | intro j; exact (proj2 (H j)) ].
Qed.

#[program] Definition g_ex : DSPArr bool unit := fun P _ => forall x, P x.
Next Obligation.
  split; [| split ].
  - intros P Q HPQ y H x. exact (HPQ x (H x)).
  - intros y H. exact (H true).
  - intros J _ p y. split.
    + intros H j x. exact (H x j).
    + intros H x j. exact (H j x).
Qed.

(** The composed arrow accepts the singleton precondition: only [true]
    reaches [tt] through the composite. *)
Example dsp_split_compose_accepts : getDSP (arr_comp f_ex g_ex) (eq true) tt.
Proof.
  split.
  - split; [ intros _; exact I |].
    intro H. exact (H true (conj (conj eq_refl I) (fun Hc => proj2 Hc eq_refl))).
  - left. intros [|].
    + left. exact (conj eq_refl eq_refl).
    + right. intros [Hf _]. discriminate Hf.
Qed.

(** Naive transformer composition rejects it: [g_ex]'s demonic conjunct
    quantifies over the unreachable intermediate [false]. *)
Example dsp_naive_transformer_comp_rejects :
  ~ getDSP g_ex (getDSP f_ex (eq true)) tt.
Proof.
  intro H. destruct (H false) as [Hf _]. discriminate Hf.
Qed.

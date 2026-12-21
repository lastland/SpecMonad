(** * The arrow-derived DSP monads

    [DSP], [DSPSt S] and [DSPStExc S] are the monads of the arrows [DSPArr],
    [DSPStArr S] and [DSPStExcArr S] at input [unit], ordered pointwise on
    their readings.  Taking the ASP or the DSLP component is a monad
    morphism into the ASP or DSLP monad of the same stack
    ([aspOfDSP_monad_morphism], [dslpOfDSP_St_morphism], ...).  A DSP element
    is the meet of its components ([dsp_split]), so [ret] and [bind] are the
    meets of the ASP and DSLP [ret] and [bind] on the components: the
    paper's formulas ([getDSPPure_ret], [getDSPPure_bind], [getDSPSt_ret],
    [getDSPSt_bind], [getDSPStExc_ret], [getDSPStExc_bind]).

    Without state [DSP] is a specification monad, because it is [ASP]
    ([OrderedMonad_DSP]).  [DSPSt S] and [DSPStExc S] are not once [S] has
    two distinct states ([not_OrderedMonad_DSPSt_two_states],
    [not_OrderedMonad_DSPStExc_two_states]), and on [DSPSt bool] no bind at
    all is left-unital and monotone ([dsp_arbitrary_bind_impossible]).

    The last part of the file defines the stateless monad directly, with no
    arrow, as [DSPSP], and shows that it is [DSP].  The identifications
    [ASPSP ≅ DSPSP ≅ DSP ≅ ASP] are ordered isomorphisms, also under
    [stateT S] ([OrderedMonadIso_StASPSP_StDSPSP],
    [OrderedMonadIso_StDSPSP_StDSP], [OrderedMonadIso_StDSP_StASP]).  With
    two distinct states no ordered isomorphism relates [DSPSt S] to
    [stateT S DSPSP] ([no_OrderedMonadIso_DSPSt]). *)
From Coq Require Import Morphisms RelationClasses Setoid Classical_Prop.
From ExtLib Require Import Monad StateMonad.
From ITree Require Import Basics.Monad.
From Incorrectness.Lib.Arrow Require Import Arrow OptionArrowT StateArrowT.
From Incorrectness.Lib.Monad Require Import OrderedMonad TransformerLaws.
From Incorrectness.Lib.Arrow Require Import ArrowMonad ArrowMorphism.
From Incorrectness.SP Require Export SPostArr DSPASLPArr.
From Incorrectness.SP Require Import ASPMonad DSLPMonad.

Definition DSP (A : Type) : Type := DSPArr unit A.
#[global] Instance Monad_DSP : Monad DSP := Monad_Arrow DSPArr unit.
#[global] Instance Eq1_DSP : Eq1 DSP := @Eq1_Arrow DSPArr ArrowEq_DSPArr unit.
Definition Eq1Equivalence_DSP : @Eq1Equivalence DSP _ Eq1_DSP :=
  @Eq1Equivalence_Arrow DSPArr _ _ ArrowEq_DSPArr unit.
Definition MonadLawsE_DSP : @MonadLawsE DSP Eq1_DSP Monad_DSP :=
  @MonadLawsE_Arrow DSPArr _ _ ArrowEq_DSPArr _ _ unit.

Definition DSPSt (S A : Type) : Type := DSPStArr S unit A.
Definition DSPStExc (S A : Type) : Type := DSPStExcArr S unit A.
#[global] Instance Monad_DSPSt S : Monad (DSPSt S) := Monad_Arrow _ unit.
#[global] Instance Monad_DSPStExc S : Monad (DSPStExc S) := Monad_Arrow _ unit.
#[global] Instance Eq1_DSPSt S : Eq1 (DSPSt S) :=
  @Eq1_Arrow (DSPStArr S) (ArrowEq_DSPStArr S) unit.
#[global] Instance Eq1_DSPStExc S : Eq1 (DSPStExc S) :=
  @Eq1_Arrow (DSPStExcArr S) (ArrowEq_DSPStExcArr S) unit.
Definition MonadLawsE_DSPSt S : @MonadLawsE (DSPSt S) (Eq1_DSPSt S) (Monad_DSPSt S) :=
  @MonadLawsE_Arrow (DSPStArr S) _ (ArrowApply_DSPStArr S) (ArrowEq_DSPStArr S)
    (ArrowLaws_DSPStArr S) (ArrowApplyLaws_DSPStArr S) unit.
Definition MonadLawsE_DSPStExc S : @MonadLawsE (DSPStExc S) (Eq1_DSPStExc S) (Monad_DSPStExc S) :=
  @MonadLawsE_Arrow (DSPStExcArr S) _ (ArrowApply_DSPStExcArr S)
    (ArrowEq_DSPStExcArr S) (ArrowLaws_DSPStExcArr S) (ArrowApplyLaws_DSPStExcArr S) unit.

Definition ordDSP {A} (m n : DSP A) : Prop := forall P b, getDSP m P b -> getDSP n P b.
Definition ordDSPSt {S A} (m n : DSPSt S A) : Prop := forall P b, getDSP m P b -> getDSP n P b.
Definition ordDSPStExc {S A} (m n : DSPStExc S A) : Prop := forall P b, getDSP m P b -> getDSP n P b.

Definition getDSPPure {A} (w : DSP A) (p : Prop) (a : A) : Prop := getDSP w (fun _ => p) a.
Definition getDSPSt {S A} (w : DSPSt S A) (pre : S -> Prop) (r : A * S) : Prop :=
  getDSP w (fun p => pre (snd p)) r.
Lemma ordDSPSt_get {S A} (m n : DSPSt S A) :
  ordDSPSt m n <-> (forall pre r, getDSPSt m pre r -> getDSPSt n pre r).
Proof.
  split.
  - intros H pre r. apply H.
  - intros H P r HP.
    refine (proj1 (getDSP_cong n (fun p => P (tt, snd p)) P r _) _);
      [ intros [[] s]; reflexivity |].
    apply (H (fun s => P (tt, s)) r).
    refine (proj1 (getDSP_cong m P (fun p => P (tt, snd p)) r _) HP).
    intros [[] s]; reflexivity.
Qed.
Definition getDSPStExc {S A} (w : DSPStExc S A) (pre : S -> Prop) (r : option (A * S)) : Prop :=
  getDSP w (fun p => pre (snd p)) r.
Lemma ordDSPStExc_get {S A} (m n : DSPStExc S A) :
  ordDSPStExc m n <-> (forall pre r, getDSPStExc m pre r -> getDSPStExc n pre r).
Proof.
  split.
  - intros H pre r. apply H.
  - intros H P r HP.
    refine (proj1 (getDSP_cong n (fun p => P (tt, snd p)) P r _) _);
      [ intros [[] s]; reflexivity |].
    apply (H (fun s => P (tt, s)) r).
    refine (proj1 (getDSP_cong m P (fun p => P (tt, snd p)) r _) HP).
    intros [[] s]; reflexivity.
Qed.

(** ** The components are monad morphisms

    At input [unit], the arrow morphisms [aspOfDSP_morphism] and
    [dslpOfDSP_morphism], and their lifts through the state and option
    transformers, are monad morphisms. *)

Lemma aspOfDSP_monad_morphism :
  @MonadMorphism DSP ASP Monad_DSP Monad_ASP Eq1_DSP Eq1_ASP (fun A => @aspOfDSP unit A).
Proof.
  exact (@arrow_morphism_monad DSPArr ASPArr _ _ _ _ _ _ _ _ (fun A B => @aspOfDSP A B)
           aspOfDSP_morphism ArrowLaws_ASPArr unit ArrowApplyLaws_ASPArr).
Qed.

Lemma dslpOfDSP_monad_morphism :
  @MonadMorphism DSP DSLP Monad_DSP Monad_DSLP Eq1_DSP Eq1_DSLP (fun A => @dslpOfDSP unit A).
Proof.
  exact (@arrow_morphism_monad DSPArr DSLPArr _ _ _ _ _ _ _ _ (fun A B => @dslpOfDSP A B)
           dslpOfDSP_morphism ArrowLaws_DSLPArr unit ArrowApplyLaws_DSLPArr).
Qed.

Lemma aspOfDSP_St_morphism S :
  @MonadMorphism (DSPSt S) (ASPSt S) (Monad_DSPSt S) (Monad_ASPSt S) (Eq1_DSPSt S) (Eq1_ASPSt S)
    (fun A => @aspOfDSP (unit * S) (A * S)).
Proof.
  exact (@arrow_morphism_monad (stateArrT S DSPArr) (stateArrT S ASPArr) _ _ _ _ _ _ _ _
           (state_arrow_map S (fun A B => @aspOfDSP A B))
           (@state_arrow_morphism DSPArr ASPArr _ _ _ _ _ _ _ _ (fun A B => @aspOfDSP A B)
              aspOfDSP_morphism ArrowLaws_ASPArr S ArrowApplyLaws_ASPArr)
           (@ArrowLaws_stateArrT S ASPArr Arrow_ASPArr ArrowEq_ASPArr ArrowLaws_ASPArr) unit
           (@ArrowApplyLaws_stateArrT S ASPArr Arrow_ASPArr ArrowApply_ASPArr ArrowEq_ASPArr
              ArrowLaws_ASPArr ArrowApplyLaws_ASPArr)).
Qed.

Lemma dslpOfDSP_St_morphism S :
  @MonadMorphism (DSPSt S) (DSLPSt S) (Monad_DSPSt S) (Monad_DSLPSt S) (Eq1_DSPSt S)
    (Eq1_DSLPSt S) (fun A => @dslpOfDSP (unit * S) (A * S)).
Proof.
  exact (@arrow_morphism_monad (stateArrT S DSPArr) (stateArrT S DSLPArr) _ _ _ _ _ _ _ _
           (state_arrow_map S (fun A B => @dslpOfDSP A B))
           (@state_arrow_morphism DSPArr DSLPArr _ _ _ _ _ _ _ _ (fun A B => @dslpOfDSP A B)
              dslpOfDSP_morphism ArrowLaws_DSLPArr S ArrowApplyLaws_DSLPArr)
           (@ArrowLaws_stateArrT S DSLPArr Arrow_DSLPArr ArrowEq_DSLPArr ArrowLaws_DSLPArr) unit
           (@ArrowApplyLaws_stateArrT S DSLPArr Arrow_DSLPArr ArrowApply_DSLPArr ArrowEq_DSLPArr
              ArrowLaws_DSLPArr ArrowApplyLaws_DSLPArr)).
Qed.

Lemma aspOfDSP_StExc_morphism S :
  @MonadMorphism (DSPStExc S) (ASPStExc S) (Monad_DSPStExc S) (Monad_ASPStExc S)
    (Eq1_DSPStExc S) (Eq1_ASPStExc S) (fun A => @aspOfDSP (unit * S) (option (A * S))).
Proof.
  exact (@arrow_morphism_monad (stateArrT S (optionArrT DSPArr)) (stateArrT S (optionArrT ASPArr))
           _ _ _ _ _ _ _ _
           (state_arrow_map S (option_arrow_map (fun A B => @aspOfDSP A B)))
           (@state_option_arrow_morphism DSPArr ASPArr _ _ _ _ _ _ _ _ (fun A B => @aspOfDSP A B)
              aspOfDSP_morphism ArrowLaws_ASPArr S ArrowChoiceLaws_ASPArr ArrowApplyLaws_ASPArr)
           (@ArrowLaws_stateArrT S (optionArrT ASPArr)
              (@Arrow_optionArrT ASPArr Arrow_ASPArr ArrowChoice_ASPArr)
              (@ArrowEq_optionArrT ASPArr ArrowEq_ASPArr)
              (@ArrowLaws_optionArrT ASPArr Arrow_ASPArr ArrowChoice_ASPArr ArrowEq_ASPArr
                 ArrowLaws_ASPArr ArrowChoiceLaws_ASPArr))
           unit
           (@ArrowApplyLaws_stateArrT S (optionArrT ASPArr)
              (@Arrow_optionArrT ASPArr Arrow_ASPArr ArrowChoice_ASPArr)
              (@ArrowApply_optionArrT ASPArr Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr)
              (@ArrowEq_optionArrT ASPArr ArrowEq_ASPArr)
              (@ArrowLaws_optionArrT ASPArr Arrow_ASPArr ArrowChoice_ASPArr ArrowEq_ASPArr
                 ArrowLaws_ASPArr ArrowChoiceLaws_ASPArr)
              (@ArrowApplyLaws_optionArrT ASPArr Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr
                 ArrowEq_ASPArr ArrowLaws_ASPArr ArrowChoiceLaws_ASPArr ArrowApplyLaws_ASPArr))).
Qed.

Lemma dslpOfDSP_StExc_morphism S :
  @MonadMorphism (DSPStExc S) (DSLPStExc S) (Monad_DSPStExc S) (Monad_DSLPStExc S)
    (Eq1_DSPStExc S) (Eq1_DSLPStExc S) (fun A => @dslpOfDSP (unit * S) (option (A * S))).
Proof.
  exact (@arrow_morphism_monad (stateArrT S (optionArrT DSPArr))
           (stateArrT S (optionArrT DSLPArr)) _ _ _ _ _ _ _ _
           (state_arrow_map S (option_arrow_map (fun A B => @dslpOfDSP A B)))
           (@state_option_arrow_morphism DSPArr DSLPArr _ _ _ _ _ _ _ _
              (fun A B => @dslpOfDSP A B) dslpOfDSP_morphism ArrowLaws_DSLPArr S
              ArrowChoiceLaws_DSLPArr ArrowApplyLaws_DSLPArr)
           (@ArrowLaws_stateArrT S (optionArrT DSLPArr)
              (@Arrow_optionArrT DSLPArr Arrow_DSLPArr ArrowChoice_DSLPArr)
              (@ArrowEq_optionArrT DSLPArr ArrowEq_DSLPArr)
              (@ArrowLaws_optionArrT DSLPArr Arrow_DSLPArr ArrowChoice_DSLPArr ArrowEq_DSLPArr
                 ArrowLaws_DSLPArr ArrowChoiceLaws_DSLPArr))
           unit
           (@ArrowApplyLaws_stateArrT S (optionArrT DSLPArr)
              (@Arrow_optionArrT DSLPArr Arrow_DSLPArr ArrowChoice_DSLPArr)
              (@ArrowApply_optionArrT DSLPArr Arrow_DSLPArr ArrowChoice_DSLPArr ArrowApply_DSLPArr)
              (@ArrowEq_optionArrT DSLPArr ArrowEq_DSLPArr)
              (@ArrowLaws_optionArrT DSLPArr Arrow_DSLPArr ArrowChoice_DSLPArr ArrowEq_DSLPArr
                 ArrowLaws_DSLPArr ArrowChoiceLaws_DSLPArr)
              (@ArrowApplyLaws_optionArrT DSLPArr Arrow_DSLPArr ArrowChoice_DSLPArr
                 ArrowApply_DSLPArr ArrowEq_DSLPArr ArrowLaws_DSLPArr ArrowChoiceLaws_DSLPArr
                 ArrowApplyLaws_DSLPArr))).
Qed.

(** ** [ret] and [bind] through the components *)

Lemma getDSPPure_ret {A} (x : A) p a :
  getDSPPure (ret x) p a
  <-> ASPMonad.getASP (retASP x) p a /\ DSLPMonad.getDSLP (retDSLP x) p a.
Proof.
  pose proof (mm_ret aspOfDSP_monad_morphism x (fun _ => p) a) as Ha.
  pose proof (mm_ret dslpOfDSP_monad_morphism x (fun _ => p) a) as Hd.
  etransitivity; [ exact (dsp_split _ (fun _ => p) a) |].
  split; intros [H1 H2]; split.
  - exact (proj1 Ha H1).
  - exact (proj1 Hd H2).
  - exact (proj2 Ha H1).
  - exact (proj2 Hd H2).
Qed.

Lemma getDSPPure_bind {A B} (m : DSP A) (k : A -> DSP B) p b :
  getDSPPure (bind m k) p b
  <-> ASPMonad.getASP (bindASP (aspOfDSP m) (fun a => aspOfDSP (k a))) p b
      /\ DSLPMonad.getDSLP (bindDSLP (dslpOfDSP m) (fun a => dslpOfDSP (k a))) p b.
Proof.
  pose proof (mm_bind aspOfDSP_monad_morphism m k (fun _ => p) b) as Ha.
  pose proof (mm_bind dslpOfDSP_monad_morphism m k (fun _ => p) b) as Hd.
  etransitivity; [ exact (dsp_split _ (fun _ => p) b) |].
  split; intros [H1 H2]; split.
  - exact (proj1 Ha H1).
  - exact (proj1 Hd H2).
  - exact (proj2 Ha H1).
  - exact (proj2 Hd H2).
Qed.

Lemma getDSPSt_ret {S A} (x : A) pre r :
  getDSPSt (@ret (DSPSt S) (Monad_DSPSt S) A x) pre r
  <-> @getASPSt S A (@retASPSt S A x) pre r /\ @getDSLPSt S A (@retDSLPSt S A x) pre r.
Proof.
  pose proof (mm_ret (aspOfDSP_St_morphism S) x (fun p => pre (snd p)) r) as Ha.
  pose proof (mm_ret (dslpOfDSP_St_morphism S) x (fun p => pre (snd p)) r) as Hd.
  etransitivity; [ exact (dsp_split _ (fun p => pre (snd p)) r) |].
  split; intros [H1 H2]; split.
  - exact (proj1 Ha H1).
  - exact (proj1 Hd H2).
  - exact (proj2 Ha H1).
  - exact (proj2 Hd H2).
Qed.

Lemma getDSPSt_bind {S A B} (m : DSPSt S A) (k : A -> DSPSt S B) pre r :
  getDSPSt (@bind (DSPSt S) (Monad_DSPSt S) A B m k) pre r
  <-> @getASPSt S B (@bindASPSt S A B (aspOfDSP m) (fun a => aspOfDSP (k a))) pre r
      /\ @getDSLPSt S B (@bindDSLPSt S A B (dslpOfDSP m) (fun a => dslpOfDSP (k a))) pre r.
Proof.
  pose proof (mm_bind (aspOfDSP_St_morphism S) m k (fun p => pre (snd p)) r) as Ha.
  pose proof (mm_bind (dslpOfDSP_St_morphism S) m k (fun p => pre (snd p)) r) as Hd.
  etransitivity; [ exact (dsp_split _ (fun p => pre (snd p)) r) |].
  split; intros [H1 H2]; split.
  - exact (proj1 Ha H1).
  - exact (proj1 Hd H2).
  - exact (proj2 Ha H1).
  - exact (proj2 Hd H2).
Qed.

Lemma getDSPStExc_ret {S A} (x : A) pre r :
  getDSPStExc (@ret (DSPStExc S) (Monad_DSPStExc S) A x) pre r
  <-> @getASPStExc S A (@retASPStExc S A x) pre r
      /\ @getDSLPStExc S A (@retDSLPStExc S A x) pre r.
Proof.
  pose proof (mm_ret (aspOfDSP_StExc_morphism S) x (fun p => pre (snd p)) r) as Ha.
  pose proof (mm_ret (dslpOfDSP_StExc_morphism S) x (fun p => pre (snd p)) r) as Hd.
  etransitivity; [ exact (dsp_split _ (fun p => pre (snd p)) r) |].
  split; intros [H1 H2]; split.
  - exact (proj1 Ha H1).
  - exact (proj1 Hd H2).
  - exact (proj2 Ha H1).
  - exact (proj2 Hd H2).
Qed.

Lemma getDSPStExc_bind {S A B} (m : DSPStExc S A) (k : A -> DSPStExc S B) pre r :
  getDSPStExc (@bind (DSPStExc S) (Monad_DSPStExc S) A B m k) pre r
  <-> @getASPStExc S B (@bindASPStExc S A B (aspOfDSP m) (fun a => aspOfDSP (k a))) pre r
      /\ @getDSLPStExc S B (@bindDSLPStExc S A B (dslpOfDSP m) (fun a => dslpOfDSP (k a))) pre r.
Proof.
  pose proof (mm_bind (aspOfDSP_StExc_morphism S) m k (fun p => pre (snd p)) r) as Ha.
  pose proof (mm_bind (dslpOfDSP_StExc_morphism S) m k (fun p => pre (snd p)) r) as Hd.
  etransitivity; [ exact (dsp_split _ (fun p => pre (snd p)) r) |].
  split; intros [H1 H2]; split.
  - exact (proj1 Ha H1).
  - exact (proj1 Hd H2).
  - exact (proj2 Ha H1).
  - exact (proj2 Hd H2).
Qed.

(** ** No ordered monad on stateful DSP

    [dspFrom t y0] accepts only [y0], at the preconditions holding at [t].
    [dspEverywhere HS y0] accepts only [y0], at the preconditions holding at
    every state.  Once [S] has two distinct states [s0] and [s1],
    [dspFrom s0 (tt, s0)] is below [ret tt].  Followed by [dspEverywhere],
    the first accepts [(tt, s0)] at the precondition [s = s0], but [ret tt]
    followed by it does not, since that precondition fails at [s1]. *)

#[program] Definition dspFrom {S Y} (t : S) (y0 : Y) : DSPArr (unit * S) Y :=
  fun (P : unit * S -> Prop) (y : Y) => y = y0 /\ P (tt, t).
Next Obligation.
  split; [| split ].
  - intros P Q HPQ y [Ey HP]. exact (conj Ey (HPQ _ HP)).
  - intros y [_ []].
  - intros J [j0] p y. split.
    + intros [Ey Hp] j. exact (conj Ey (Hp j)).
    + intro H. exact (conj (proj1 (H j0)) (fun j => proj2 (H j))).
Qed.

#[program] Definition dspEverywhere {S Y} (HS : inhabited S) (y0 : Y) : DSPArr (unit * S) Y :=
  fun (P : unit * S -> Prop) (y : Y) => y = y0 /\ forall s, P (tt, s).
Next Obligation.
  split; [| split ].
  - intros P Q HPQ y [Ey HP]. exact (conj Ey (fun s => HPQ _ (HP s))).
  - intros y [_ H]. destruct HS as [s]. exact (H s).
  - intros J [j0] p y. split.
    + intros [Ey Hp] j. exact (conj Ey (fun s => Hp s j)).
    + intro H. exact (conj (proj1 (H j0)) (fun s j => proj2 (H j) s)).
Qed.

Lemma aspOfDSP_dspFrom {S Y} (t : S) (y0 : Y) (Q : unit * S -> Prop) y :
  aspOfDSP (dspFrom t y0) Q y <-> y = y0 /\ Q (tt, t).
Proof.
  change ((y = y0 /\ True) /\ ~ (y = y0 /\ ~ Q (tt, t)) <-> y = y0 /\ Q (tt, t)).
  split.
  - intros [[Ey _] Hn]. split; [ exact Ey |]. apply NNPP. intro HQ. exact (Hn (conj Ey HQ)).
  - intros [Ey HQ]. split; [ exact (conj Ey I) |]. intros [_ Hn]. exact (Hn HQ).
Qed.

Lemma dslpOfDSP_dspFrom {S Y} (t : S) (y0 : Y) (Q : unit * S -> Prop) y :
  dslpOfDSP (dspFrom t y0) Q y <-> (y = y0 -> Q (tt, t)).
Proof.
  change ((y = y0 /\ Q (tt, t)) \/ ~ (y = y0 /\ True) <-> (y = y0 -> Q (tt, t))).
  split.
  - intros [[_ HQ] | Hn] Ey; [ exact HQ | exfalso; exact (Hn (conj Ey I)) ].
  - intro H. destruct (classic (y = y0)) as [Ey | Hn].
    + left. exact (conj Ey (H Ey)).
    + right. intros [Ey _]. exact (Hn Ey).
Qed.

Lemma aspOfDSP_dspEverywhere {S Y} (HS : inhabited S) (y0 : Y) (Q : unit * S -> Prop) y :
  aspOfDSP (dspEverywhere HS y0) Q y <-> y = y0 /\ exists s, Q (tt, s).
Proof.
  change ((y = y0 /\ forall s : S, True) /\ ~ (y = y0 /\ forall s, ~ Q (tt, s))
          <-> y = y0 /\ exists s, Q (tt, s)).
  split.
  - intros [[Ey _] Hn]. split; [ exact Ey |]. apply NNPP. intro Hno.
    apply Hn. split; [ exact Ey |]. intros s HQ. apply Hno. exists s. exact HQ.
  - intros [Ey [s HQ]]. split; [ exact (conj Ey (fun _ => I)) |]. intros [_ Hn]. exact (Hn s HQ).
Qed.

Lemma dslpOfDSP_dspEverywhere {S Y} (HS : inhabited S) (y0 : Y) (Q : unit * S -> Prop) y :
  dslpOfDSP (dspEverywhere HS y0) Q y <-> (y = y0 -> forall s, Q (tt, s)).
Proof.
  change ((y = y0 /\ forall s, Q (tt, s)) \/ ~ (y = y0 /\ forall s : S, True)
          <-> (y = y0 -> forall s, Q (tt, s))).
  split.
  - intros [[_ HQ] | Hn] Ey; [ exact HQ | exfalso; exact (Hn (conj Ey (fun _ => I))) ].
  - intro H. destruct (classic (y = y0)) as [Ey | Hn].
    + left. exact (conj Ey (H Ey)).
    + right. intros [Ey _]. exact (Hn Ey).
Qed.

Theorem not_OrderedMonad_DSPSt_two_states {S} (s0 s1 : S) :
  s0 <> s1 -> ~ @OrderedMonad (DSPSt S) (Monad_DSPSt S) (Eq1_DSPSt S) (@ordDSPSt S).
Proof.
  intro Hne.
  refine (@not_OrderedMonad (DSPSt S) (Monad_DSPSt S) (Eq1_DSPSt S) (@ordDSPSt S) unit unit
            (dspFrom s0 (tt, s0)) (@ret (DSPSt S) (Monad_DSPSt S) unit tt)
            (fun _ => dspEverywhere (inhabits s0) (tt, s0)) _ _ _).
  - intros a P r H. exact H.
  - apply (proj2 (ordDSPSt_get _ _)). intros pre r [Er Hp]. subst r.
    apply (proj2 (getDSPSt_ret tt pre (tt, s0))). split.
    + apply (proj2 (getASPSt_ret S tt pre (tt, s0))). exists s0. exact (conj Hp eq_refl).
    + apply (proj2 (getDSLPSt_ret S tt pre (tt, s0))).
      intros s E. injection E as Es. subst s. exact Hp.
  - intro H.
    assert (Hb : getDSPSt (@bind (DSPSt S) (Monad_DSPSt S) unit unit (dspFrom s0 (tt, s0))
                             (fun _ => dspEverywhere (inhabits s0) (tt, s0)))
                   (fun s => s = s0) (tt, s0)).
    { apply (proj2 (getDSPSt_bind _ _ _ _)). split.
      - apply (proj2 (getASPSt_bind S _ _ _ _)). exists tt.
        apply (proj2 (aspOfDSP_dspEverywhere _ _ _ _)). split; [ exact eq_refl |].
        exists s0. apply (proj2 (aspOfDSP_dspFrom _ _ _ _)). exact (conj eq_refl eq_refl).
      - apply (proj2 (getDSLPSt_bind S _ _ _ _)). intros [].
        apply (proj2 (dslpOfDSP_dspEverywhere _ _ _ _)). intros _ s.
        apply (proj2 (dslpOfDSP_dspFrom _ _ _ _)). intros _. exact eq_refl. }
    pose proof (proj1 (ordDSPSt_get _ _) H _ _ Hb) as Hr.
    apply (proj1 (@bind_ret_l (DSPSt S) (Eq1_DSPSt S) (Monad_DSPSt S) (MonadLawsE_DSPSt S)
                    unit unit (fun _ => dspEverywhere (inhabits s0) (tt, s0)) tt
                    (fun p => snd p = s0) (tt, s0))) in Hr.
    destruct (proj1 (dsp_split _ _ _) Hr) as [_ Hd].
    apply Hne. symmetry. exact (proj1 (dslpOfDSP_dspEverywhere _ _ _ _) Hd eq_refl s1).
Qed.

Theorem not_OrderedMonad_DSPSt :
  ~ @OrderedMonad (DSPSt bool) (Monad_DSPSt bool) (Eq1_DSPSt bool) (@ordDSPSt bool).
Proof. apply (not_OrderedMonad_DSPSt_two_states false true). discriminate. Qed.

(** With exceptions, the same witnesses with the terminating outcome
    [(tt, s0)] read as [Some (tt, s0)]. *)

Theorem not_OrderedMonad_DSPStExc_two_states {S} (s0 s1 : S) :
  s0 <> s1 ->
  ~ @OrderedMonad (DSPStExc S) (Monad_DSPStExc S) (Eq1_DSPStExc S) (@ordDSPStExc S).
Proof.
  intro Hne.
  refine (@not_OrderedMonad (DSPStExc S) (Monad_DSPStExc S) (Eq1_DSPStExc S) (@ordDSPStExc S)
            unit unit (dspFrom s0 (Some (tt, s0))) (@ret (DSPStExc S) (Monad_DSPStExc S) unit tt)
            (fun _ => dspEverywhere (inhabits s0) (Some (tt, s0))) _ _ _).
  - intros a P r H. exact H.
  - apply (proj2 (ordDSPStExc_get _ _)). intros pre r [Er Hp]. subst r.
    apply (proj2 (getDSPStExc_ret tt pre (Some (tt, s0)))). split.
    + apply (proj2 (getASPStExc_ret S tt pre (Some (tt, s0)))). exists s0.
      exact (conj Hp eq_refl).
    + apply (proj2 (getDSLPStExc_ret S tt pre (Some (tt, s0)))).
      intros s E. injection E as Es. subst s. exact Hp.
  - intro H.
    assert (Hb : getDSPStExc (@bind (DSPStExc S) (Monad_DSPStExc S) unit unit
                                (dspFrom s0 (Some (tt, s0)))
                                (fun _ => dspEverywhere (inhabits s0) (Some (tt, s0))))
                   (fun s => s = s0) (Some (tt, s0))).
    { apply (proj2 (getDSPStExc_bind _ _ _ _)). split.
      - apply (proj2 (getASPStExc_bind S _ _ _ _)). left. exists tt.
        apply (proj2 (aspOfDSP_dspEverywhere _ _ _ _)). split; [ exact eq_refl |].
        exists s0. apply (proj2 (aspOfDSP_dspFrom _ _ _ _)). exact (conj eq_refl eq_refl).
      - apply (proj2 (getDSLPStExc_bind S _ _ _ _)). split.
        + intros []. apply (proj2 (dslpOfDSP_dspEverywhere _ _ _ _)). intros _ s.
          apply (proj2 (dslpOfDSP_dspFrom _ _ _ _)). intros _. exact eq_refl.
        + intro E. discriminate E. }
    pose proof (proj1 (ordDSPStExc_get _ _) H _ _ Hb) as Hr.
    apply (proj1 (@bind_ret_l (DSPStExc S) (Eq1_DSPStExc S) (Monad_DSPStExc S)
                    (MonadLawsE_DSPStExc S) unit unit
                    (fun _ => dspEverywhere (inhabits s0) (Some (tt, s0))) tt
                    (fun p => snd p = s0) (Some (tt, s0)))) in Hr.
    destruct (proj1 (dsp_split _ _ _) Hr) as [_ Hd].
    apply Hne. symmetry. exact (proj1 (dslpOfDSP_dspEverywhere _ _ _ _) Hd eq_refl s1).
Qed.

Theorem not_OrderedMonad_DSPStExc :
  ~ @OrderedMonad (DSPStExc bool) (Monad_DSPStExc bool) (Eq1_DSPStExc bool) (@ordDSPStExc bool).
Proof. apply (not_OrderedMonad_DSPStExc_two_states false true). discriminate. Qed.

(** ** No bind on [DSPSt bool] is left-unital and monotone

    [not_OrderedMonad_DSPSt] refutes the bind of the monad.  No replacement
    helps: for an ARBITRARY [beta], the left-identity law for the monad's
    return and monotonicity in the first argument are jointly
    unsatisfiable.  The proof uses only that the result of [beta] is in the
    carrier, so monotone, strict and conjunctive.

    Two probes, both plain evaluations of the precondition: [dspAtFinal]
    at the final state of the outcome, and [dspAt b] at the fixed state [b].  Every return is
    below [dspAtFinal], so by monotonicity and left identity every [dspAt b]
    is below [beta dspAtFinal dspAt].  That element therefore accepts each
    singleton precondition, hence by conjunctivity their meet, which is
    empty: this contradicts strictness. *)

#[program] Definition dspAtFinal : DSPSt bool bool :=
  fun (P : unit * bool -> Prop) (r : bool * bool) => P (tt, snd r).
Next Obligation.
  split; [| split ].
  - intros P Q H r. apply H.
  - intros r H. exact H.
  - intros I _ p r. reflexivity.
Qed.

#[program] Definition dspAt (b : bool) : DSPSt bool unit :=
  fun (P : unit * bool -> Prop) (_ : unit * bool) => P (tt, b).
Next Obligation.
  split; [| split ].
  - intros P Q H r. apply H.
  - intros r H. exact H.
  - intros I _ p r. reflexivity.
Qed.

Theorem dsp_arbitrary_bind_impossible :
  forall beta : DSPSt bool bool -> (bool -> DSPSt bool unit) -> DSPSt bool unit,
    (forall (b : bool) (k : bool -> DSPSt bool unit),
       @eq1 (DSPSt bool) (Eq1_DSPSt bool) unit (beta (ret b) k) (k b)) ->
    (forall (m0 m1 : DSPSt bool bool) (k : bool -> DSPSt bool unit),
       ordDSPSt m0 m1 -> ordDSPSt (beta m0 k) (beta m1 k)) ->
    False.
Proof.
  intros beta Hlid Hmono.
  assert (Hret : forall b : bool, ordDSPSt (ret b) dspAtFinal).
  { intros b P r H. cbn in H. destruct H as [[[[] s] [Hp Hr]] _].
    subst r. exact Hp. }
  assert (Hsing : forall b : bool,
            getDSP (beta dspAtFinal dspAt) (fun p => snd p = b) (tt, false)).
  { intro b. apply (Hmono (ret b) dspAtFinal dspAt (Hret b)).
    apply (proj2 (Hlid b dspAt _ _)). exact eq_refl. }
  destruct (proj2_sig (beta dspAtFinal dspAt)) as [Hm [Hs Hc]].
  apply (Hs (tt, false)).
  refine (Hm (fun p => forall b : bool, snd p = b) _ _ (tt, false) _).
  - intros p Hp. pose proof (Hp true) as Ht. rewrite (Hp false) in Ht. discriminate Ht.
  - exact (proj2 (Hc bool (inhabits true) (fun b p => snd p = b) (tt, false)) Hsing).
Qed.

(** ** Without state, DSP is ASP

    At input [unit] a precondition is a single proposition: a transformer
    of either carrier accepts [a] at [P] exactly when [P tt] holds and it
    accepts [a] at the true predicate.  For ASP this is [getASP_singleton];
    for DSP it holds of every monotone, strict transformer
    ([sp_unit_strict]).  So the two healthiness conditions cut the same
    transformers out of [SPArrT unit A] ([asp_dsp_unit_hom],
    [dsp_asp_unit_hom]), a DSP element is its ASP component
    ([dsp_to_asp_aspOfDSP]), and the identity on transformers is an
    isomorphism between the monads [DSP] and [ASP]: [dsp_to_asp] and
    [asp_to_dsp] are mutually inverse, preserve [ret] and [bind], and carry
    the pointwise orders to each other.

    The two monads are given independently, each by its own arrow, so
    preservation of [ret] and [bind] is a theorem, and with it the ordered
    monad structure of [DSP] ([OrderedMonad_DSP]).  [asp_dsp_unit_hom] and
    [asp_to_dsp] are constructive; [sp_unit_strict], and with it the
    converse inclusion of carriers and everything stated with
    [dsp_to_asp], is classical. *)

Lemma sp_unit_strict {A} (w : SPArrT unit A) :
  sp_monotone w -> sp_strict w -> forall P a, w P a <-> P tt /\ w (fun _ => True) a.
Proof.
  intros Hm Hs P a. split.
  - intro H. split.
    + apply NNPP. intro Hn. apply (Hs a). refine (Hm P (fun _ => False) _ a H).
      intros [] Hp. exact (Hn Hp).
    + exact (Hm P (fun _ => True) (fun _ _ => I) a H).
  - intros [HP Ht]. refine (Hm (fun _ => True) P _ a Ht). intros [] _. exact HP.
Qed.

Lemma asp_dsp_unit_hom {A} (w : SPArrT unit A) :
  sp_monotone w /\ sp_strict w /\ sp_disjunctive w ->
  sp_monotone w /\ sp_strict w /\ sp_conjunctive w.
Proof.
  intro H.
  assert (Hunit : forall P a, w P a <-> P tt /\ w (fun _ => True) a).
  { intros P a.
    pose proof (ASPMonad.getASP_singleton (exist _ w H : ASP A) (P tt) a) as E.
    split.
    - intro Hw. apply (proj1 E). refine (proj1 H P (fun _ => P tt) _ a Hw).
      intros [] Hp. exact Hp.
    - intro Hc. refine (proj1 H (fun _ => P tt) P _ a (proj2 E Hc)).
      intros [] Hp. exact Hp. }
  destruct H as [Hm [Hs _]]. split; [ exact Hm | split; [ exact Hs |] ].
  intros J [j0] p b. split.
  - intros Hw j. exact (Hm (fun u => forall i, p i u) (p j) (fun u Hu => Hu j) b Hw).
  - intro Hw. apply (proj2 (Hunit _ b)). split.
    + intro i. exact (proj1 (proj1 (Hunit (p i) b) (Hw i))).
    + exact (proj2 (proj1 (Hunit (p j0) b) (Hw j0))).
Qed.

Lemma dsp_asp_unit_hom {A} (w : SPArrT unit A) :
  sp_monotone w /\ sp_strict w /\ sp_conjunctive w ->
  sp_monotone w /\ sp_strict w /\ sp_disjunctive w.
Proof.
  intros [Hm [Hs _]]. split; [ exact Hm | split; [ exact Hs |] ].
  intros J _ p b. split.
  - intro H. destruct (proj1 (sp_unit_strict w Hm Hs _ b) H) as [[i Hi] Ht].
    exists i. exact (proj2 (sp_unit_strict w Hm Hs (p i) b) (conj Hi Ht)).
  - intros [i H].
    exact (Hm (p i) (fun u => exists i, p i u) (fun u Hu => ex_intro _ i Hu) b H).
Qed.

Definition dsp_to_asp {A} (d : DSP A) : ASP A :=
  exist _ (getDSP d) (dsp_asp_unit_hom _ (proj2_sig d)).

Definition asp_to_dsp {A} (m : ASP A) : DSP A :=
  exist _ (getASPArr m) (asp_dsp_unit_hom _ (proj2_sig m)).

Lemma get_dsp_to_asp {A} (d : DSP A) P a :
  getASPArr (dsp_to_asp d) P a <-> getDSP d P a.
Proof. reflexivity. Qed.

Lemma get_asp_to_dsp {A} (m : ASP A) P a :
  getDSP (asp_to_dsp m) P a <-> getASPArr m P a.
Proof. reflexivity. Qed.

Lemma asp_to_dsp_to_asp {A} (m : ASP A) :
  @eq1 ASP Eq1_ASP A (dsp_to_asp (asp_to_dsp m)) m.
Proof. intros P a. reflexivity. Qed.

Lemma dsp_to_asp_to_dsp {A} (d : DSP A) :
  @eq1 DSP Eq1_DSP A (asp_to_dsp (dsp_to_asp d)) d.
Proof. intros P a. reflexivity. Qed.

Lemma ordDSP_dsp_to_asp {A} (d d' : DSP A) :
  ordDSP d d' <-> ordASP (dsp_to_asp d) (dsp_to_asp d').
Proof. split; intro H; exact H. Qed.

Lemma ordASP_asp_to_dsp {A} (m m' : ASP A) :
  ordASP m m' <-> ordDSP (asp_to_dsp m) (asp_to_dsp m').
Proof. split; intro H; exact H. Qed.

Lemma dsp_to_asp_aspOfDSP {A} (d : DSP A) : @eq1 ASP Eq1_ASP A (dsp_to_asp d) (aspOfDSP d).
Proof.
  destruct (proj2_sig d) as [Hm [Hs _]].
  intros P a. split.
  - intro H. exact (proj1 (proj1 (dsp_split d P a) H)).
  - intros [Ht Hn]. apply (proj2 (sp_unit_strict (getDSP d) Hm Hs P a)). split; [| exact Ht ].
    apply NNPP. intro HnP. apply Hn.
    exact (proj2 (sp_unit_strict (getDSP d) Hm Hs (fun x => ~ P x) a) (conj HnP Ht)).
Qed.

(** So without state DSP is a specification monad under its own order: the
    order and its laws are ASP's, pulled back along [dsp_to_asp]. *)

Lemma dsp_to_asp_morphism :
  @MonadMorphism DSP ASP Monad_DSP Monad_ASP Eq1_DSP Eq1_ASP (fun A => @dsp_to_asp A).
Proof.
  exact (@MonadMorphism_ext DSP ASP Monad_DSP Monad_ASP Eq1_DSP Eq1_ASP Eq1Equivalence_ASP
           MonadLawsE_ASP (fun A => @dsp_to_asp A) (fun A => @aspOfDSP unit A)
           (fun A d => dsp_to_asp_aspOfDSP d) aspOfDSP_monad_morphism).
Qed.

Lemma asp_to_dsp_morphism :
  @MonadMorphism ASP DSP Monad_ASP Monad_DSP Eq1_ASP Eq1_DSP (fun A => @asp_to_dsp A).
Proof.
  constructor.
  - intros A x y H P a. exact (H P a).
  - intros A x P a. exact (iff_sym (mm_ret dsp_to_asp_morphism x P a)).
  - intros A B m k P b.
    etransitivity;
      [| exact (iff_sym (mm_bind dsp_to_asp_morphism (asp_to_dsp m)
                           (fun a => asp_to_dsp (k a)) P b)) ].
    exact (@Proper_bind ASP Eq1_ASP Monad_ASP MonadLawsE_ASP A B
             m (dsp_to_asp (asp_to_dsp m)) (fun P a => iff_refl _)
             k (fun a => dsp_to_asp (asp_to_dsp (k a))) (fun a P b => iff_refl _) P b).
Qed.

Theorem OrderedMonad_DSP : @OrderedMonad DSP Monad_DSP Eq1_DSP (@ordDSP).
Proof.
  exact (OrderedMonad_pullback (fun A => @dsp_to_asp A) (@ordASP)
           dsp_to_asp_morphism OrderedMonad_ASP).
Qed.

(* ================================================================= *)
(** * The directly defined monad [DSPSP]                              *)
(* ================================================================= *)

(** [DSP] above comes from the arrow [DSPArr] at input [unit].  Written
    down directly on [SPPure A = Prop -> A -> Prop], the DSP carrier
    condition is strict and conjunctive, and at a [Prop] precondition that
    is EQUIVALENT to the ASP one, [Singleton]
    ([strict_conj_iff_singleton]): strictness alone already forces
    [Singleton] ([strict_to_singleton]), and [Singleton] gives both
    connectives back ([singleton_to_join], [singleton_to_conjunctive]).

    So [DSPSP] is [ASPSP] under a different presentation of the same subset
    of [SPPure], and its monad structure is transported along that
    equivalence rather than rebuilt.  The reason DSP differs from ASP with
    state, a precondition that is a SET of states, is exactly what
    disappears when the state is dropped.

    [DSPSP] and [DSP] are the same monad: [dspsp_to_dsp] and [dsp_to_dspsp]
    are mutually inverse, preserve [ret] and [bind], and carry the orders to
    each other. *)

From Coq Require Import PropExtensionality.
From Incorrectness.SP Require Import RawSP.

Section PureDSPMonad.

  Definition StrictConjunctive {A} (w : SPPure A) : Prop :=
    Strict w /\ Conjunctive w.

  Definition DSPSP (A : Type) : Type := { w : SPPure A | StrictConjunctive w }.

  Definition getDSPSP {A} (w : DSPSP A) : SPPure A := proj1_sig w.

  Theorem strict_conj_iff_singleton {A} (w : SPPure A) :
    StrictConjunctive w <-> Singleton w.
  Proof.
    split.
    - intros [HS _]. exact (strict_to_singleton w HS).
    - intro H. split;
        [ exact (proj1 (singleton_to_join w H))
        | exact (singleton_to_conjunctive w H) ].
  Qed.

  (** The transports.  Both are the identity on the underlying transformer, so
      every law below is the corresponding [ASPSP] law read through them. *)

  Definition aspsp_to_dspsp {A} (w : ASPSP A) : DSPSP A :=
    exist _ (getASPSP w) (proj2 (strict_conj_iff_singleton (getASPSP w)) (proj2_sig w)).

  Definition dspsp_to_aspsp {A} (w : DSPSP A) : ASPSP A :=
    exist _ (getDSPSP w) (proj1 (strict_conj_iff_singleton (getDSPSP w)) (proj2_sig w)).

  Lemma getDSPSP_aspsp_to_dspsp {A} (w : ASPSP A) p a :
    getDSPSP (aspsp_to_dspsp w) p a <-> getASPSP w p a.
  Proof. split; intro H; exact H. Qed.

  Lemma getASPSP_dspsp_to_aspsp {A} (w : DSPSP A) p a :
    getASPSP (dspsp_to_aspsp w) p a <-> getDSPSP w p a.
  Proof. split; intro H; exact H. Qed.

  Definition retDSPSP {A} (v : A) : DSPSP A := aspsp_to_dspsp (retASPSP v).

  Definition bindDSPSP {A B} (m : DSPSP A) (k : A -> DSPSP B) : DSPSP B :=
    aspsp_to_dspsp (bindASPSP (dspsp_to_aspsp m) (fun a => dspsp_to_aspsp (k a))).

  #[global] Instance Monad_DSPSP : Monad DSPSP :=
    {| ret := fun _ => retDSPSP ;
      bind := fun _ _ => bindDSPSP |}.

  #[global] Instance Eq1_DSPSP : Eq1 DSPSP :=
    fun A m n => forall p a, getDSPSP m p a <-> getDSPSP n p a.

  #[global] Instance Eq1Equivalence_DSPSP
    : @Eq1Equivalence DSPSP _ Eq1_DSPSP.
  Proof.
    intro A. constructor.
    - intros x p a. tauto.
    - intros x y H p a. specialize (H p a). tauto.
    - intros x y z H1 H2 p a. specialize (H1 p a); specialize (H2 p a). tauto.
  Qed.

  #[global] Instance MonadLawsE_DSPSP : @MonadLawsE DSPSP Eq1_DSPSP _.
  Proof.
    destruct (@MonadLawsE_ASPSP) as [Lbrl Lbrr Lbb Lpb].
    constructor.
    - intros A B f x. exact (Lbrl A B (fun a => dspsp_to_aspsp (f a)) x).
    - intros A x. exact (Lbrr A (dspsp_to_aspsp x)).
    - intros A B C x f g.
      exact (Lbb A B C (dspsp_to_aspsp x) (fun a => dspsp_to_aspsp (f a))
               (fun b => dspsp_to_aspsp (g b))).
    - intros A B x y Hxy f g Hfg.
      exact (Lpb A B (dspsp_to_aspsp x) (dspsp_to_aspsp y) Hxy
               (fun a => dspsp_to_aspsp (f a)) (fun a => dspsp_to_aspsp (g a)) Hfg).
  Qed.

  Definition ordDSPSP {A} (m1 m2 : DSPSP A) : Prop :=
    forall p a, getDSPSP m1 p a -> getDSPSP m2 p a.
  Definition ordDSPSPAt {A} (pre : Prop) (m1 m2 : DSPSP A) : Prop :=
    forall a, getDSPSP m1 pre a -> getDSPSP m2 pre a.

  Lemma getDSPSP_mono {A} (w : DSPSP A) (p q : Prop) (a : A) :
    (p -> q) -> getDSPSP w p a -> getDSPSP w q a.
  Proof.
    intros Hpq Hw.
    pose proof (proj1 (strict_conj_iff_singleton (getDSPSP w)) (proj2_sig w) p a) as Hsp.
    pose proof (proj1 (strict_conj_iff_singleton (getDSPSP w)) (proj2_sig w) q a) as Hsq.
    apply (proj2 Hsq). split.
    - exact (Hpq (proj1 (proj1 Hsp Hw))).
    - exact (proj2 (proj1 Hsp Hw)).
  Qed.
  Lemma ordDSPSP_refl A (m : DSPSP A) : ordDSPSP m m.
  Proof. intros p a H. exact H. Qed.
  Lemma bindDSPSP_mono A B (m n : DSPSP A) (f g : A -> DSPSP B) :
    ordDSPSP m n -> (forall a, ordDSPSP (f a) (g a)) ->
    ordDSPSP (bindDSPSP m f) (bindDSPSP n g).
  Proof.
    intros Hmn Hfg p b [a H]. exists a. apply Hfg.
    apply (getDSPSP_mono (f a) (getDSPSP m p a) (getDSPSP n p a) b).
    - exact (Hmn p a).
    - exact H.
  Qed.
End PureDSPMonad.

(* ================================================================= *)
(** ** [DSPSP] is [DSP]                                               *)
(* ================================================================= *)

(** Three identifications compose: [DSPSP] is [ASPSP] by construction,
    [ASPSP] is [ASP] ([ASPMonad.v]), and [ASP] is [DSP] (above).  Each is
    the identity on transformers, up to reading a proposition as a predicate
    on [unit]. *)

Lemma dspsp_to_aspsp_morphism :
  @MonadMorphism DSPSP ASPSP Monad_DSPSP Monad_ASPSP Eq1_DSPSP Eq1_ASPSP
    (fun A => @dspsp_to_aspsp A).
Proof.
  constructor.
  - intros A x y H p a. exact (H p a).
  - intros A a p b. reflexivity.
  - intros A B x k p b. reflexivity.
Qed.

Lemma aspsp_to_dspsp_morphism :
  @MonadMorphism ASPSP DSPSP Monad_ASPSP Monad_DSPSP Eq1_ASPSP Eq1_DSPSP
    (fun A => @aspsp_to_dspsp A).
Proof.
  constructor.
  - intros A x y H p a. exact (H p a).
  - intros A a p b. reflexivity.
  - intros A B x k p b. reflexivity.
Qed.

Lemma aspsp_to_dspsp_to_aspsp {A} (w : ASPSP A) :
  @eq1 ASPSP Eq1_ASPSP A (dspsp_to_aspsp (aspsp_to_dspsp w)) w.
Proof. intros p a. reflexivity. Qed.

Lemma dspsp_to_aspsp_to_dspsp {A} (w : DSPSP A) :
  @eq1 DSPSP Eq1_DSPSP A (aspsp_to_dspsp (dspsp_to_aspsp w)) w.
Proof. intros p a. reflexivity. Qed.

Lemma ordASPSP_aspsp_to_dspsp {A} (w w' : ASPSP A) :
  ordASPSP w w' <-> ordDSPSP (aspsp_to_dspsp w) (aspsp_to_dspsp w').
Proof. reflexivity. Qed.

Lemma ordDSPSP_dspsp_to_aspsp {A} (w w' : DSPSP A) :
  ordDSPSP w w' <-> ordASPSP (dspsp_to_aspsp w) (dspsp_to_aspsp w').
Proof. reflexivity. Qed.

Definition dspsp_to_dsp {A} (w : DSPSP A) : DSP A :=
  asp_to_dsp (aspsp_to_asp (dspsp_to_aspsp w)).

Definition dsp_to_dspsp {A} (d : DSP A) : DSPSP A :=
  aspsp_to_dspsp (asp_to_aspsp (dsp_to_asp d)).

Lemma get_dspsp_to_dsp {A} (w : DSPSP A) P a :
  getDSP (dspsp_to_dsp w) P a <-> getDSPSP w (P tt) a.
Proof. reflexivity. Qed.

Lemma get_dsp_to_dspsp {A} (d : DSP A) p a :
  getDSPSP (dsp_to_dspsp d) p a <-> getDSPPure d p a.
Proof. reflexivity. Qed.

(** The two maps are mutually inverse. *)

Lemma dspsp_to_dsp_to_dspsp {A} (w : DSPSP A) :
  @eq1 DSPSP Eq1_DSPSP A (dsp_to_dspsp (dspsp_to_dsp w)) w.
Proof. intros p a. reflexivity. Qed.

Lemma dsp_to_dspsp_to_dsp {A} (d : DSP A) :
  @eq1 DSP Eq1_DSP A (dspsp_to_dsp (dsp_to_dspsp d)) d.
Proof.
  intros P a. apply (getDSP_cong d (fun _ => P tt) P a). intros []. reflexivity.
Qed.

(** Both preserve [ret] and [bind]. *)

Theorem dspsp_to_dsp_morphism :
  @MonadMorphism DSPSP DSP Monad_DSPSP Monad_DSP Eq1_DSPSP Eq1_DSP
    (fun A => @dspsp_to_dsp A).
Proof.
  exact (@MonadMorphism_comp DSPSP ASP DSP Monad_DSPSP Monad_ASP Monad_DSP
           Eq1_DSPSP Eq1_ASP Eq1_DSP Eq1Equivalence_DSP _ _
           (@MonadMorphism_comp DSPSP ASPSP ASP Monad_DSPSP Monad_ASPSP Monad_ASP
              Eq1_DSPSP Eq1_ASPSP Eq1_ASP Eq1Equivalence_ASP _ _
              dspsp_to_aspsp_morphism aspsp_to_asp_morphism)
           asp_to_dsp_morphism).
Qed.

Theorem dsp_to_dspsp_morphism :
  @MonadMorphism DSP DSPSP Monad_DSP Monad_DSPSP Eq1_DSP Eq1_DSPSP
    (fun A => @dsp_to_dspsp A).
Proof.
  exact (@MonadMorphism_comp DSP ASPSP DSPSP Monad_DSP Monad_ASPSP Monad_DSPSP
           Eq1_DSP Eq1_ASPSP Eq1_DSPSP Eq1Equivalence_DSPSP _ _
           (@MonadMorphism_comp DSP ASP ASPSP Monad_DSP Monad_ASP Monad_ASPSP
              Eq1_DSP Eq1_ASP Eq1_ASPSP Eq1Equivalence_ASPSP _ _
              dsp_to_asp_morphism asp_to_aspsp_morphism)
           aspsp_to_dspsp_morphism).
Qed.

(** Both preserve and reflect the order. *)

Lemma ordDSPSP_dspsp_to_dsp {A} (w w' : DSPSP A) :
  ordDSPSP w w' <-> ordDSP (dspsp_to_dsp w) (dspsp_to_dsp w').
Proof.
  split.
  - intros H P a. exact (H (P tt) a).
  - intros H p a. exact (H (fun _ => p) a).
Qed.

Lemma ordDSP_dsp_to_dspsp {A} (d d' : DSP A) :
  ordDSP d d' <-> ordDSPSP (dsp_to_dspsp d) (dsp_to_dspsp d').
Proof.
  split.
  - intros H p a. exact (H (fun _ => p) a).
  - intros H P a HP.
    refine (proj1 (getDSP_cong d' (fun _ => P tt) P a _) _);
      [ intros []; reflexivity |].
    apply (H (P tt) a).
    refine (proj2 (getDSP_cong d (fun _ => P tt) P a _) HP).
    intros []. reflexivity.
Qed.

(** So [DSPSP] is a specification monad: its order is [ASPSP]'s. *)

Theorem OrderedMonad_DSPSP :
  @OrderedMonad DSPSP Monad_DSPSP Eq1_DSPSP (@ordDSPSP).
Proof.
  exact (@OrderedMonad_pullback DSPSP ASPSP Monad_DSPSP Monad_ASPSP
           Eq1_DSPSP Eq1_ASPSP Eq1Equivalence_ASPSP
           (fun A => @dspsp_to_aspsp A) (@ordASPSP)
           dspsp_to_aspsp_morphism OrderedMonad_ASPSP).
Qed.

(** The three identifications are ordered isomorphisms. *)

Definition OrderedMonadIso_ASPSP_DSPSP :
  @OrderedMonadIso ASPSP DSPSP Monad_ASPSP Monad_DSPSP Eq1_ASPSP Eq1_DSPSP
    (@ordASPSP) (@ordDSPSP) :=
  {| omi_to := fun A => @aspsp_to_dspsp A ;
     omi_from := fun A => @dspsp_to_aspsp A ;
     omi_to_morphism := aspsp_to_dspsp_morphism ;
     omi_from_morphism := dspsp_to_aspsp_morphism ;
     omi_from_to := fun A w => aspsp_to_dspsp_to_aspsp w ;
     omi_to_from := fun A w => dspsp_to_aspsp_to_dspsp w ;
     omi_to_order := fun A w w' => ordASPSP_aspsp_to_dspsp w w' ;
     omi_from_order := fun A w w' => ordDSPSP_dspsp_to_aspsp w w' |}.

Definition OrderedMonadIso_DSPSP_DSP :
  @OrderedMonadIso DSPSP DSP Monad_DSPSP Monad_DSP Eq1_DSPSP Eq1_DSP
    (@ordDSPSP) (@ordDSP) :=
  {| omi_to := fun A => @dspsp_to_dsp A ;
     omi_from := fun A => @dsp_to_dspsp A ;
     omi_to_morphism := dspsp_to_dsp_morphism ;
     omi_from_morphism := dsp_to_dspsp_morphism ;
     omi_from_to := fun A w => dspsp_to_dsp_to_dspsp w ;
     omi_to_from := fun A d => dsp_to_dspsp_to_dsp d ;
     omi_to_order := fun A w w' => ordDSPSP_dspsp_to_dsp w w' ;
     omi_from_order := fun A d d' => ordDSP_dsp_to_dspsp d d' |}.

Definition OrderedMonadIso_DSP_ASP :
  @OrderedMonadIso DSP ASP Monad_DSP Monad_ASP Eq1_DSP Eq1_ASP (@ordDSP) (@ordASP) :=
  {| omi_to := fun A => @dsp_to_asp A ;
     omi_from := fun A => @asp_to_dsp A ;
     omi_to_morphism := dsp_to_asp_morphism ;
     omi_from_morphism := asp_to_dsp_morphism ;
     omi_from_to := fun A d => dsp_to_asp_to_dsp d ;
     omi_to_from := fun A m => asp_to_dsp_to_asp m ;
     omi_to_order := fun A d d' => ordDSP_dsp_to_asp d d' ;
     omi_from_order := fun A m m' => ordASP_asp_to_dsp m m' |}.

(** Lifted through [stateT S]:
    [stateT S ASPSP ≅ stateT S DSPSP ≅ stateT S DSP ≅ stateT S ASP]. *)

Definition OrderedMonadIso_StASPSP_StDSPSP (S : Type) :
  @OrderedMonadIso (stateT S ASPSP) (stateT S DSPSP)
    (@Monad_stateT S ASPSP Monad_ASPSP) (@Monad_stateT S DSPSP Monad_DSPSP)
    (@Eq1_stateT S ASPSP Eq1_ASPSP) (@Eq1_stateT S DSPSP Eq1_DSPSP)
    (@le_stateT S ASPSP (@ordASPSP)) (@le_stateT S DSPSP (@ordDSPSP)) :=
  OrderedMonadIso_stateT S OrderedMonadIso_ASPSP_DSPSP.

Definition OrderedMonadIso_StDSPSP_StDSP (S : Type) :
  @OrderedMonadIso (stateT S DSPSP) (stateT S DSP)
    (@Monad_stateT S DSPSP Monad_DSPSP) (@Monad_stateT S DSP Monad_DSP)
    (@Eq1_stateT S DSPSP Eq1_DSPSP) (@Eq1_stateT S DSP Eq1_DSP)
    (@le_stateT S DSPSP (@ordDSPSP)) (@le_stateT S DSP (@ordDSP)) :=
  @OrderedMonadIso_stateT S DSPSP DSP _ _ _ _ _ Eq1Equivalence_DSP _ MonadLawsE_DSP _ _
    OrderedMonadIso_DSPSP_DSP.

Definition OrderedMonadIso_StDSP_StASP (S : Type) :
  @OrderedMonadIso (stateT S DSP) (stateT S ASP)
    (@Monad_stateT S DSP Monad_DSP) (@Monad_stateT S ASP Monad_ASP)
    (@Eq1_stateT S DSP Eq1_DSP) (@Eq1_stateT S ASP Eq1_ASP)
    (@le_stateT S DSP (@ordDSP)) (@le_stateT S ASP (@ordASP)) :=
  @OrderedMonadIso_stateT S DSP ASP _ _ _ _ Eq1Equivalence_DSP _ MonadLawsE_DSP _ _ _
    OrderedMonadIso_DSP_ASP.

(** [stateT S DSPSP] is a specification monad ([OrderedMonad_stateT]), so
    an ordered isomorphism with [DSPSt S] would make [DSPSt S] one too
    ([OrderedMonad_of_iso]).  With two distinct states it is not. *)

Theorem no_OrderedMonadIso_DSPSt {S} (s0 s1 : S) :
  s0 <> s1 ->
  @OrderedMonadIso (DSPSt S) (stateT S DSPSP)
    (Monad_DSPSt S) (@Monad_stateT S DSPSP Monad_DSPSP)
    (Eq1_DSPSt S) (@Eq1_stateT S DSPSP Eq1_DSPSP)
    (@ordDSPSt S) (@le_stateT S DSPSP (@ordDSPSP)) -> False.
Proof.
  intros Hne I.
  exact (not_OrderedMonad_DSPSt_two_states s0 s1 Hne
           (OrderedMonad_of_iso (@ordDSPSt S) (@le_stateT S DSPSP (@ordDSPSP)) I
              (OrderedMonad_stateT (@ordDSPSP) OrderedMonad_DSPSP))).
Qed.

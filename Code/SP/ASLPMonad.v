(** * The arrow-derived ASLP monads

    [ASLP], [ASLPSt S] and [ASLPStExc S] are the monads of the arrows
    [ASLPArr], [ASLPStArr S] and [ASLPStExcArr S] at input [unit], ordered
    pointwise on their readings.  Taking the ASP or the DSLP component is a
    monad morphism into the ASP or DSLP monad of the same stack
    ([aspOfASLP_monad_morphism], [dslpOfASLP_St_morphism], ...).  An ASLP
    element is the join of its components ([aslp_split]), so [ret] and
    [bind] are the joins of the ASP and DSLP [ret] and [bind] on the
    components: the paper's formulas ([getASLPPure_ret], [getASLPPure_bind],
    [getASLPSt_ret], [getASLPSt_bind], [getASLPStExc_ret],
    [getASLPStExc_bind]).

    Without state [ASLP] is a specification monad, because it is [DSLP]
    ([OrderedMonad_ASLP]).  [ASLPSt S] and [ASLPStExc S] are not once [S]
    has two distinct states ([not_OrderedMonad_ASLPSt_two_states],
    [not_OrderedMonad_ASLPStExc_two_states]), and on [ASLPSt bool] no bind
    at all is left-unital and monotone ([aslp_arbitrary_bind_impossible]).

    The last part of the file defines the stateless monad directly, with no
    arrow, as [ASLPSP], and shows that it is [ASLP].  The identifications
    [DSLPSP ≅ ASLPSP ≅ ASLP ≅ DSLP] are ordered isomorphisms, also under
    [stateT S] ([OrderedMonadIso_StDSLPSP_StASLPSP],
    [OrderedMonadIso_StASLPSP_StASLP], [OrderedMonadIso_StASLP_StDSLP]).
    With two distinct states no ordered isomorphism relates [ASLPSt S] to
    [stateT S ASLPSP] ([no_OrderedMonadIso_ASLPSt]). *)
From Coq Require Import Morphisms RelationClasses Setoid Classical_Prop.
From ExtLib Require Import Monad StateMonad.
From ITree Require Import Basics.Monad.
From Incorrectness.Lib.Arrow Require Import Arrow OptionArrowT StateArrowT.
From Incorrectness.Lib.Monad Require Import OrderedMonad TransformerLaws.
From Incorrectness.Lib.Arrow Require Import ArrowMonad ArrowMorphism.
From Incorrectness.SP Require Export SPostArr DSPASLPArr.
From Incorrectness.SP Require Import ASPMonad DSLPMonad.

Definition ASLP (A : Type) : Type := ASLPArr unit A.
#[global] Instance Monad_ASLP : Monad ASLP := Monad_Arrow ASLPArr unit.
#[global] Instance Eq1_ASLP : Eq1 ASLP := @Eq1_Arrow ASLPArr ArrowEq_ASLPArr unit.
Definition Eq1Equivalence_ASLP : @Eq1Equivalence ASLP _ Eq1_ASLP :=
  @Eq1Equivalence_Arrow ASLPArr _ _ ArrowEq_ASLPArr unit.
Definition MonadLawsE_ASLP : @MonadLawsE ASLP Eq1_ASLP Monad_ASLP :=
  @MonadLawsE_Arrow ASLPArr _ _ ArrowEq_ASLPArr _ _ unit.

Definition ASLPSt (S A : Type) : Type := ASLPStArr S unit A.
Definition ASLPStExc (S A : Type) : Type := ASLPStExcArr S unit A.
#[global] Instance Monad_ASLPSt S : Monad (ASLPSt S) := Monad_Arrow _ unit.
#[global] Instance Monad_ASLPStExc S : Monad (ASLPStExc S) := Monad_Arrow _ unit.
#[global] Instance Eq1_ASLPSt S : Eq1 (ASLPSt S) :=
  @Eq1_Arrow (ASLPStArr S) (ArrowEq_ASLPStArr S) unit.
#[global] Instance Eq1_ASLPStExc S : Eq1 (ASLPStExc S) :=
  @Eq1_Arrow (ASLPStExcArr S) (ArrowEq_ASLPStExcArr S) unit.
Definition MonadLawsE_ASLPSt S : @MonadLawsE (ASLPSt S) (Eq1_ASLPSt S) (Monad_ASLPSt S) :=
  @MonadLawsE_Arrow (ASLPStArr S) _ (ArrowApply_ASLPStArr S) (ArrowEq_ASLPStArr S)
    (ArrowLaws_ASLPStArr S) (ArrowApplyLaws_ASLPStArr S) unit.
Definition MonadLawsE_ASLPStExc S : @MonadLawsE (ASLPStExc S) (Eq1_ASLPStExc S) (Monad_ASLPStExc S) :=
  @MonadLawsE_Arrow (ASLPStExcArr S) _ (ArrowApply_ASLPStExcArr S)
    (ArrowEq_ASLPStExcArr S) (ArrowLaws_ASLPStExcArr S) (ArrowApplyLaws_ASLPStExcArr S) unit.

Definition ordASLP {A} (m n : ASLP A) : Prop := forall P b, getASLP m P b -> getASLP n P b.
Definition ordASLPSt {S A} (m n : ASLPSt S A) : Prop := forall P b, getASLP m P b -> getASLP n P b.
Definition ordASLPStExc {S A} (m n : ASLPStExc S A) : Prop := forall P b, getASLP m P b -> getASLP n P b.

Definition getASLPPure {A} (w : ASLP A) (p : Prop) (a : A) : Prop := getASLP w (fun _ => p) a.
Definition getASLPSt {S A} (w : ASLPSt S A) (pre : S -> Prop) (r : A * S) : Prop :=
  getASLP w (fun p => pre (snd p)) r.
Lemma ordASLPSt_get {S A} (m n : ASLPSt S A) :
  ordASLPSt m n <-> (forall pre r, getASLPSt m pre r -> getASLPSt n pre r).
Proof.
  split.
  - intros H pre r. apply H.
  - intros H P r HP.
    refine (proj1 (getASLP_cong n (fun p => P (tt, snd p)) P r _) _);
      [ intros [[] s]; reflexivity |].
    apply (H (fun s => P (tt, s)) r).
    refine (proj1 (getASLP_cong m P (fun p => P (tt, snd p)) r _) HP).
    intros [[] s]; reflexivity.
Qed.
Definition getASLPStExc {S A} (w : ASLPStExc S A) (pre : S -> Prop) (r : option (A * S)) : Prop :=
  getASLP w (fun p => pre (snd p)) r.
Lemma ordASLPStExc_get {S A} (m n : ASLPStExc S A) :
  ordASLPStExc m n <-> (forall pre r, getASLPStExc m pre r -> getASLPStExc n pre r).
Proof.
  split.
  - intros H pre r. apply H.
  - intros H P r HP.
    refine (proj1 (getASLP_cong n (fun p => P (tt, snd p)) P r _) _);
      [ intros [[] s]; reflexivity |].
    apply (H (fun s => P (tt, s)) r).
    refine (proj1 (getASLP_cong m P (fun p => P (tt, snd p)) r _) HP).
    intros [[] s]; reflexivity.
Qed.

(** ** The components are monad morphisms

    At input [unit], the arrow morphisms [aspOfASLP_morphism] and
    [dslpOfASLP_morphism], and their lifts through the state and option
    transformers, are monad morphisms. *)

Lemma aspOfASLP_monad_morphism :
  @MonadMorphism ASLP ASP Monad_ASLP Monad_ASP Eq1_ASLP Eq1_ASP (fun A => @aspOfASLP unit A).
Proof.
  exact (@arrow_morphism_monad ASLPArr ASPArr _ _ _ _ _ _ _ _ (fun A B => @aspOfASLP A B)
           aspOfASLP_morphism ArrowLaws_ASPArr unit ArrowApplyLaws_ASPArr).
Qed.

Lemma dslpOfASLP_monad_morphism :
  @MonadMorphism ASLP DSLP Monad_ASLP Monad_DSLP Eq1_ASLP Eq1_DSLP
    (fun A => @dslpOfASLP unit A).
Proof.
  exact (@arrow_morphism_monad ASLPArr DSLPArr _ _ _ _ _ _ _ _ (fun A B => @dslpOfASLP A B)
           dslpOfASLP_morphism ArrowLaws_DSLPArr unit ArrowApplyLaws_DSLPArr).
Qed.

Lemma aspOfASLP_St_morphism S :
  @MonadMorphism (ASLPSt S) (ASPSt S) (Monad_ASLPSt S) (Monad_ASPSt S) (Eq1_ASLPSt S)
    (Eq1_ASPSt S) (fun A => @aspOfASLP (unit * S) (A * S)).
Proof.
  exact (@arrow_morphism_monad (stateArrT S ASLPArr) (stateArrT S ASPArr) _ _ _ _ _ _ _ _
           (state_arrow_map S (fun A B => @aspOfASLP A B))
           (@state_arrow_morphism ASLPArr ASPArr _ _ _ _ _ _ _ _ (fun A B => @aspOfASLP A B)
              aspOfASLP_morphism ArrowLaws_ASPArr S ArrowApplyLaws_ASPArr)
           (@ArrowLaws_stateArrT S ASPArr Arrow_ASPArr ArrowEq_ASPArr ArrowLaws_ASPArr) unit
           (@ArrowApplyLaws_stateArrT S ASPArr Arrow_ASPArr ArrowApply_ASPArr ArrowEq_ASPArr
              ArrowLaws_ASPArr ArrowApplyLaws_ASPArr)).
Qed.

Lemma dslpOfASLP_St_morphism S :
  @MonadMorphism (ASLPSt S) (DSLPSt S) (Monad_ASLPSt S) (Monad_DSLPSt S) (Eq1_ASLPSt S)
    (Eq1_DSLPSt S) (fun A => @dslpOfASLP (unit * S) (A * S)).
Proof.
  exact (@arrow_morphism_monad (stateArrT S ASLPArr) (stateArrT S DSLPArr) _ _ _ _ _ _ _ _
           (state_arrow_map S (fun A B => @dslpOfASLP A B))
           (@state_arrow_morphism ASLPArr DSLPArr _ _ _ _ _ _ _ _ (fun A B => @dslpOfASLP A B)
              dslpOfASLP_morphism ArrowLaws_DSLPArr S ArrowApplyLaws_DSLPArr)
           (@ArrowLaws_stateArrT S DSLPArr Arrow_DSLPArr ArrowEq_DSLPArr ArrowLaws_DSLPArr) unit
           (@ArrowApplyLaws_stateArrT S DSLPArr Arrow_DSLPArr ArrowApply_DSLPArr ArrowEq_DSLPArr
              ArrowLaws_DSLPArr ArrowApplyLaws_DSLPArr)).
Qed.

Lemma aspOfASLP_StExc_morphism S :
  @MonadMorphism (ASLPStExc S) (ASPStExc S) (Monad_ASLPStExc S) (Monad_ASPStExc S)
    (Eq1_ASLPStExc S) (Eq1_ASPStExc S) (fun A => @aspOfASLP (unit * S) (option (A * S))).
Proof.
  exact (@arrow_morphism_monad (stateArrT S (optionArrT ASLPArr))
           (stateArrT S (optionArrT ASPArr)) _ _ _ _ _ _ _ _
           (state_arrow_map S (option_arrow_map (fun A B => @aspOfASLP A B)))
           (@state_option_arrow_morphism ASLPArr ASPArr _ _ _ _ _ _ _ _
              (fun A B => @aspOfASLP A B) aspOfASLP_morphism ArrowLaws_ASPArr S
              ArrowChoiceLaws_ASPArr ArrowApplyLaws_ASPArr)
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

Lemma dslpOfASLP_StExc_morphism S :
  @MonadMorphism (ASLPStExc S) (DSLPStExc S) (Monad_ASLPStExc S) (Monad_DSLPStExc S)
    (Eq1_ASLPStExc S) (Eq1_DSLPStExc S) (fun A => @dslpOfASLP (unit * S) (option (A * S))).
Proof.
  exact (@arrow_morphism_monad (stateArrT S (optionArrT ASLPArr))
           (stateArrT S (optionArrT DSLPArr)) _ _ _ _ _ _ _ _
           (state_arrow_map S (option_arrow_map (fun A B => @dslpOfASLP A B)))
           (@state_option_arrow_morphism ASLPArr DSLPArr _ _ _ _ _ _ _ _
              (fun A B => @dslpOfASLP A B) dslpOfASLP_morphism ArrowLaws_DSLPArr S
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

Lemma getASLPPure_ret {A} (x : A) p a :
  getASLPPure (ret x) p a
  <-> ASPMonad.getASP (retASP x) p a \/ DSLPMonad.getDSLP (retDSLP x) p a.
Proof.
  pose proof (mm_ret aspOfASLP_monad_morphism x (fun _ => p) a) as Ha.
  pose proof (mm_ret dslpOfASLP_monad_morphism x (fun _ => p) a) as Hd.
  etransitivity; [ exact (aslp_split _ (fun _ => p) a) |].
  split; intros [H | H].
  - left. exact (proj1 Ha H).
  - right. exact (proj1 Hd H).
  - left. exact (proj2 Ha H).
  - right. exact (proj2 Hd H).
Qed.

Lemma getASLPPure_bind {A B} (m : ASLP A) (k : A -> ASLP B) p b :
  getASLPPure (bind m k) p b
  <-> ASPMonad.getASP (bindASP (aspOfASLP m) (fun a => aspOfASLP (k a))) p b
      \/ DSLPMonad.getDSLP (bindDSLP (dslpOfASLP m) (fun a => dslpOfASLP (k a))) p b.
Proof.
  pose proof (mm_bind aspOfASLP_monad_morphism m k (fun _ => p) b) as Ha.
  pose proof (mm_bind dslpOfASLP_monad_morphism m k (fun _ => p) b) as Hd.
  etransitivity; [ exact (aslp_split _ (fun _ => p) b) |].
  split; intros [H | H].
  - left. exact (proj1 Ha H).
  - right. exact (proj1 Hd H).
  - left. exact (proj2 Ha H).
  - right. exact (proj2 Hd H).
Qed.

Lemma getASLPSt_ret {S A} (x : A) pre r :
  getASLPSt (@ret (ASLPSt S) (Monad_ASLPSt S) A x) pre r
  <-> @getASPSt S A (@retASPSt S A x) pre r \/ @getDSLPSt S A (@retDSLPSt S A x) pre r.
Proof.
  pose proof (mm_ret (aspOfASLP_St_morphism S) x (fun p => pre (snd p)) r) as Ha.
  pose proof (mm_ret (dslpOfASLP_St_morphism S) x (fun p => pre (snd p)) r) as Hd.
  etransitivity; [ exact (aslp_split _ (fun p => pre (snd p)) r) |].
  split; intros [H | H].
  - left. exact (proj1 Ha H).
  - right. exact (proj1 Hd H).
  - left. exact (proj2 Ha H).
  - right. exact (proj2 Hd H).
Qed.

Lemma getASLPSt_bind {S A B} (m : ASLPSt S A) (k : A -> ASLPSt S B) pre r :
  getASLPSt (@bind (ASLPSt S) (Monad_ASLPSt S) A B m k) pre r
  <-> @getASPSt S B (@bindASPSt S A B (aspOfASLP m) (fun a => aspOfASLP (k a))) pre r
      \/ @getDSLPSt S B (@bindDSLPSt S A B (dslpOfASLP m) (fun a => dslpOfASLP (k a))) pre r.
Proof.
  pose proof (mm_bind (aspOfASLP_St_morphism S) m k (fun p => pre (snd p)) r) as Ha.
  pose proof (mm_bind (dslpOfASLP_St_morphism S) m k (fun p => pre (snd p)) r) as Hd.
  etransitivity; [ exact (aslp_split _ (fun p => pre (snd p)) r) |].
  split; intros [H | H].
  - left. exact (proj1 Ha H).
  - right. exact (proj1 Hd H).
  - left. exact (proj2 Ha H).
  - right. exact (proj2 Hd H).
Qed.

Lemma getASLPStExc_ret {S A} (x : A) pre r :
  getASLPStExc (@ret (ASLPStExc S) (Monad_ASLPStExc S) A x) pre r
  <-> @getASPStExc S A (@retASPStExc S A x) pre r
      \/ @getDSLPStExc S A (@retDSLPStExc S A x) pre r.
Proof.
  pose proof (mm_ret (aspOfASLP_StExc_morphism S) x (fun p => pre (snd p)) r) as Ha.
  pose proof (mm_ret (dslpOfASLP_StExc_morphism S) x (fun p => pre (snd p)) r) as Hd.
  etransitivity; [ exact (aslp_split _ (fun p => pre (snd p)) r) |].
  split; intros [H | H].
  - left. exact (proj1 Ha H).
  - right. exact (proj1 Hd H).
  - left. exact (proj2 Ha H).
  - right. exact (proj2 Hd H).
Qed.

Lemma getASLPStExc_bind {S A B} (m : ASLPStExc S A) (k : A -> ASLPStExc S B) pre r :
  getASLPStExc (@bind (ASLPStExc S) (Monad_ASLPStExc S) A B m k) pre r
  <-> @getASPStExc S B (@bindASPStExc S A B (aspOfASLP m) (fun a => aspOfASLP (k a))) pre r
      \/ @getDSLPStExc S B
           (@bindDSLPStExc S A B (dslpOfASLP m) (fun a => dslpOfASLP (k a))) pre r.
Proof.
  pose proof (mm_bind (aspOfASLP_StExc_morphism S) m k (fun p => pre (snd p)) r) as Ha.
  pose proof (mm_bind (dslpOfASLP_StExc_morphism S) m k (fun p => pre (snd p)) r) as Hd.
  etransitivity; [ exact (aslp_split _ (fun p => pre (snd p)) r) |].
  split; intros [H | H].
  - left. exact (proj1 Ha H).
  - right. exact (proj1 Hd H).
  - left. exact (proj2 Ha H).
  - right. exact (proj2 Hd H).
Qed.

(** ** No ordered monad on stateful ASLP

    [aslpFrom t y0] accepts [y0] at the preconditions holding at [t], and
    every other outcome at every precondition.  [aslpEverywhere HS y0]
    accepts [y0] at the preconditions holding at some state, and every
    other outcome at every precondition.  Once [S] has two distinct states
    [s0] and [s1], [ret tt] is below [aslpFrom s0 (tt, s0)].  Followed by
    [aslpEverywhere], [ret tt] accepts [(tt, s0)] at the precondition
    [s = s1], but [aslpFrom s0 (tt, s0)] does not: the ASP and the DSLP
    component of that [bind] both need the precondition at [s0]. *)

#[program] Definition aslpFrom {S Y} (t : S) (y0 : Y) : ASLPArr (unit * S) Y :=
  fun (P : unit * S -> Prop) (y : Y) => y = y0 -> P (tt, t).
Next Obligation.
  split; [| split ].
  - intros P Q HPQ y H Ey. exact (HPQ _ (H Ey)).
  - intros y _. exact I.
  - intros J [j0] p y. split.
    + intro H. destruct (classic (y = y0)) as [Ey | Hn].
      * destruct (H Ey) as [j Hj]. exists j. intros _. exact Hj.
      * exists j0. intro Ey. exact (False_ind _ (Hn Ey)).
    + intros [j Hj] Ey. exists j. exact (Hj Ey).
Qed.

#[program] Definition aslpEverywhere {S Y} (HS : inhabited S) (y0 : Y) : ASLPArr (unit * S) Y :=
  fun (P : unit * S -> Prop) (y : Y) => y = y0 -> exists s, P (tt, s).
Next Obligation.
  split; [| split ].
  - intros P Q HPQ y H Ey. destruct (H Ey) as [s Hs]. exists s. exact (HPQ _ Hs).
  - intros y _. destruct HS as [s]. exists s. exact I.
  - intros J [j0] p y. split.
    + intro H. destruct (classic (y = y0)) as [Ey | Hn].
      * destruct (H Ey) as [s [j Hj]]. exists j. intros _. exists s. exact Hj.
      * exists j0. intro Ey. exact (False_ind _ (Hn Ey)).
    + intros [j Hj] Ey. destruct (Hj Ey) as [s Hs]. exists s. exists j. exact Hs.
Qed.

Lemma aspOfASLP_aslpFrom {S Y} (t : S) (y0 : Y) (Q : unit * S -> Prop) y :
  aspOfASLP (aslpFrom t y0) Q y <-> y = y0 /\ Q (tt, t).
Proof.
  change ((y = y0 -> Q (tt, t)) /\ ~ (y = y0 -> False) <-> y = y0 /\ Q (tt, t)).
  split.
  - intros [H Hn]. pose proof (NNPP _ Hn) as Ey. exact (conj Ey (H Ey)).
  - intros [Ey HQ]. split; [ intros _; exact HQ | intro Hn; exact (Hn Ey) ].
Qed.

Lemma dslpOfASLP_aslpFrom {S Y} (t : S) (y0 : Y) (Q : unit * S -> Prop) y :
  dslpOfASLP (aslpFrom t y0) Q y <-> (y = y0 -> Q (tt, t)).
Proof.
  change (~ (y = y0 -> ~ Q (tt, t)) \/ (y = y0 -> False) <-> (y = y0 -> Q (tt, t))).
  split.
  - intros [Hn | Hf] Ey.
    + apply NNPP. intro HnQ. apply Hn. intros _. exact HnQ.
    + exfalso. exact (Hf Ey).
  - intro H. destruct (classic (y = y0)) as [Ey | Hne].
    + left. intro Hc. exact (Hc Ey (H Ey)).
    + right. exact Hne.
Qed.

Lemma aspOfASLP_aslpEverywhere {S Y} (HS : inhabited S) (y0 : Y) (Q : unit * S -> Prop) y :
  aspOfASLP (aslpEverywhere HS y0) Q y <-> y = y0 /\ exists s, Q (tt, s).
Proof.
  change ((y = y0 -> exists s, Q (tt, s)) /\ ~ (y = y0 -> exists s : S, False)
          <-> y = y0 /\ exists s, Q (tt, s)).
  split.
  - intros [H Hn]. assert (Ey : y = y0).
    { apply NNPP. intro Hne. apply Hn. intro Ey. exfalso. exact (Hne Ey). }
    exact (conj Ey (H Ey)).
  - intros [Ey HQ]. split; [ intros _; exact HQ |]. intro Hf. destruct (Hf Ey) as [_ []].
Qed.

Lemma dslpOfASLP_aslpEverywhere {S Y} (HS : inhabited S) (y0 : Y) (Q : unit * S -> Prop) y :
  dslpOfASLP (aslpEverywhere HS y0) Q y <-> (y = y0 -> forall s, Q (tt, s)).
Proof.
  change (~ (y = y0 -> exists s, ~ Q (tt, s)) \/ (y = y0 -> exists s : S, False)
          <-> (y = y0 -> forall s, Q (tt, s))).
  split.
  - intros [Hn | Hf] Ey s.
    + apply NNPP. intro HnQ. apply Hn. intros _. exists s. exact HnQ.
    + destruct (Hf Ey) as [_ []].
  - intro H. destruct (classic (y = y0)) as [Ey | Hne].
    + left. intro Hc. destruct (Hc Ey) as [s Hs]. exact (Hs (H Ey s)).
    + right. intro Ey. exfalso. exact (Hne Ey).
Qed.

Theorem not_OrderedMonad_ASLPSt_two_states {S} (s0 s1 : S) :
  s0 <> s1 -> ~ @OrderedMonad (ASLPSt S) (Monad_ASLPSt S) (Eq1_ASLPSt S) (@ordASLPSt S).
Proof.
  intro Hne.
  refine (@not_OrderedMonad (ASLPSt S) (Monad_ASLPSt S) (Eq1_ASLPSt S) (@ordASLPSt S) unit unit
            (@ret (ASLPSt S) (Monad_ASLPSt S) unit tt) (aslpFrom s0 (tt, s0))
            (fun _ => aslpEverywhere (inhabits s0) (tt, s0)) _ _ _).
  - intros a P r H. exact H.
  - apply (proj2 (ordASLPSt_get _ _)). intros pre r H Er. subst r.
    destruct (proj1 (getASLPSt_ret tt pre (tt, s0)) H) as [Ha | Hd].
    + destruct (proj1 (getASPSt_ret S tt pre (tt, s0)) Ha) as [s [Hp E]].
      injection E as Es. subst s. exact Hp.
    + exact (proj1 (getDSLPSt_ret S tt pre (tt, s0)) Hd s0 eq_refl).
  - intro H.
    assert (Hr : getASLPSt (@bind (ASLPSt S) (Monad_ASLPSt S) unit unit
                              (@ret (ASLPSt S) (Monad_ASLPSt S) unit tt)
                              (fun _ => aslpEverywhere (inhabits s0) (tt, s0)))
                   (fun s => s = s1) (tt, s0)).
    { apply (proj2 (@bind_ret_l (ASLPSt S) (Eq1_ASLPSt S) (Monad_ASLPSt S) (MonadLawsE_ASLPSt S)
                      unit unit (fun _ => aslpEverywhere (inhabits s0) (tt, s0)) tt
                      (fun p => snd p = s1) (tt, s0))).
      intros _. exists s1. exact eq_refl. }
    destruct (proj1 (getASLPSt_bind _ _ _ _) (proj1 (ordASLPSt_get _ _) H _ _ Hr))
      as [Ha | Hd].
    + destruct (proj1 (getASPSt_bind S _ _ _ _) Ha) as [[] Hk].
      destruct (proj1 (aspOfASLP_aslpEverywhere _ _ _ _) Hk) as [_ [s Hs]].
      destruct (proj1 (aspOfASLP_aslpFrom _ _ _ _) Hs) as [_ Hp].
      exact (Hne Hp).
    + pose proof (proj1 (getDSLPSt_bind S _ _ _ _) Hd tt) as Hk.
      pose proof (proj1 (dslpOfASLP_aslpEverywhere _ _ _ _) Hk eq_refl s0) as Hs.
      exact (Hne (proj1 (dslpOfASLP_aslpFrom _ _ _ _) Hs eq_refl)).
Qed.

Theorem not_OrderedMonad_ASLPSt :
  ~ @OrderedMonad (ASLPSt bool) (Monad_ASLPSt bool) (Eq1_ASLPSt bool) (@ordASLPSt bool).
Proof. apply (not_OrderedMonad_ASLPSt_two_states false true). discriminate. Qed.

(** With exceptions, the same witnesses with the terminating outcome
    [(tt, s0)] read as [Some (tt, s0)]. *)

Theorem not_OrderedMonad_ASLPStExc_two_states {S} (s0 s1 : S) :
  s0 <> s1 ->
  ~ @OrderedMonad (ASLPStExc S) (Monad_ASLPStExc S) (Eq1_ASLPStExc S) (@ordASLPStExc S).
Proof.
  intro Hne.
  refine (@not_OrderedMonad (ASLPStExc S) (Monad_ASLPStExc S) (Eq1_ASLPStExc S)
            (@ordASLPStExc S) unit unit (@ret (ASLPStExc S) (Monad_ASLPStExc S) unit tt)
            (aslpFrom s0 (Some (tt, s0)))
            (fun _ => aslpEverywhere (inhabits s0) (Some (tt, s0))) _ _ _).
  - intros a P r H. exact H.
  - apply (proj2 (ordASLPStExc_get _ _)). intros pre r H Er. subst r.
    destruct (proj1 (getASLPStExc_ret tt pre (Some (tt, s0))) H) as [Ha | Hd].
    + destruct (proj1 (getASPStExc_ret S tt pre (Some (tt, s0))) Ha) as [s [Hp E]].
      injection E as Es. subst s. exact Hp.
    + exact (proj1 (getDSLPStExc_ret S tt pre (Some (tt, s0))) Hd s0 eq_refl).
  - intro H.
    assert (Hr : getASLPStExc (@bind (ASLPStExc S) (Monad_ASLPStExc S) unit unit
                                 (@ret (ASLPStExc S) (Monad_ASLPStExc S) unit tt)
                                 (fun _ => aslpEverywhere (inhabits s0) (Some (tt, s0))))
                   (fun s => s = s1) (Some (tt, s0))).
    { apply (proj2 (@bind_ret_l (ASLPStExc S) (Eq1_ASLPStExc S) (Monad_ASLPStExc S)
                      (MonadLawsE_ASLPStExc S) unit unit
                      (fun _ => aslpEverywhere (inhabits s0) (Some (tt, s0))) tt
                      (fun p => snd p = s1) (Some (tt, s0)))).
      intros _. exists s1. exact eq_refl. }
    destruct (proj1 (getASLPStExc_bind _ _ _ _) (proj1 (ordASLPStExc_get _ _) H _ _ Hr))
      as [Ha | Hd].
    + destruct (proj1 (getASPStExc_bind S _ _ _ _) Ha) as [[[] Hk] | [E _]];
        [| discriminate E ].
      destruct (proj1 (aspOfASLP_aslpEverywhere _ _ _ _) Hk) as [_ [s Hs]].
      destruct (proj1 (aspOfASLP_aslpFrom _ _ _ _) Hs) as [_ Hp].
      exact (Hne Hp).
    + pose proof (proj1 (proj1 (getDSLPStExc_bind S _ _ _ _) Hd) tt) as Hk.
      pose proof (proj1 (dslpOfASLP_aslpEverywhere _ _ _ _) Hk eq_refl s0) as Hs.
      exact (Hne (proj1 (dslpOfASLP_aslpFrom _ _ _ _) Hs eq_refl)).
Qed.

Theorem not_OrderedMonad_ASLPStExc :
  ~ @OrderedMonad (ASLPStExc bool) (Monad_ASLPStExc bool) (Eq1_ASLPStExc bool)
      (@ordASLPStExc bool).
Proof. apply (not_OrderedMonad_ASLPStExc_two_states false true). discriminate. Qed.

(** ** No bind on [ASLPSt bool] is left-unital and monotone

    The dual of [dsp_arbitrary_bind_impossible] in [DSPMonad.v]: for an
    ARBITRARY [beta], the left-identity law for the monad's return and
    monotonicity in the first argument are jointly unsatisfiable.  The proof
    uses only that the result of [beta] is in the carrier, so monotone,
    terminating and disjunctive.

    The probes are the same evaluations of the precondition.  Here
    [aslpAtFinal] is below every return, so [beta aslpAtFinal aslpAt] is
    below every [aslpAt b].  By termination it accepts the full
    precondition, which is the join of the singletons, hence by
    disjunctivity some singleton [{b0}]; being below [aslpAt false] and
    [aslpAt true], that forces [b0] to be both. *)

#[program] Definition aslpAtFinal : ASLPSt bool bool :=
  fun (P : unit * bool -> Prop) (r : bool * bool) => P (tt, snd r).
Next Obligation.
  split; [| split ].
  - intros P Q H r. apply H.
  - intros r. exact I.
  - intros I _ p r. reflexivity.
Qed.

#[program] Definition aslpAt (b : bool) : ASLPSt bool unit :=
  fun (P : unit * bool -> Prop) (_ : unit * bool) => P (tt, b).
Next Obligation.
  split; [| split ].
  - intros P Q H r. apply H.
  - intros r. exact I.
  - intros I _ p r. reflexivity.
Qed.

Theorem aslp_arbitrary_bind_impossible :
  forall beta : ASLPSt bool bool -> (bool -> ASLPSt bool unit) -> ASLPSt bool unit,
    (forall (b : bool) (k : bool -> ASLPSt bool unit),
       @eq1 (ASLPSt bool) (Eq1_ASLPSt bool) unit (beta (ret b) k) (k b)) ->
    (forall (m0 m1 : ASLPSt bool bool) (k : bool -> ASLPSt bool unit),
       ordASLPSt m0 m1 -> ordASLPSt (beta m0 k) (beta m1 k)) ->
    False.
Proof.
  intros beta Hlid Hmono.
  assert (Hret : forall b : bool, ordASLPSt aslpAtFinal (ret b)).
  { intros b P r H. cbn. right. intros [[] s] Hr. subst r. exact H. }
  assert (Hbound : forall b b0 : bool,
            getASLP (beta aslpAtFinal aslpAt) (fun p => snd p = b0) (tt, false) ->
            b = b0).
  { intros b b0 H.
    exact (proj1 (Hlid b aslpAt _ _)
             (Hmono aslpAtFinal (ret b) aslpAt (Hret b) _ _ H)). }
  destruct (proj2_sig (beta aslpAtFinal aslpAt)) as [Hm [Ht Hd]].
  assert (Hex : exists b0 : bool,
            getASLP (beta aslpAtFinal aslpAt) (fun p => snd p = b0) (tt, false)).
  { apply (proj1 (Hd bool (inhabits true) (fun b p => snd p = b) (tt, false))).
    refine (Hm (fun _ => True) _ _ (tt, false) (Ht (tt, false))).
    intros p _. exists (snd p). reflexivity. }
  destruct Hex as [b0 Hb0].
  pose proof (Hbound false b0 Hb0) as Hf. pose proof (Hbound true b0 Hb0) as Htr.
  rewrite <- Hf in Htr. discriminate Htr.
Qed.

(** ** Without state, ASLP is DSLP

    The dual of the collapse in [DSPMonad.v].  At input [unit] a
    precondition is a single proposition: a monotone, terminating
    transformer accepts [a] at [P] exactly when [P tt] holds or it accepts
    [a] at the false predicate ([sp_unit_terminating]).  So the two
    healthiness conditions cut the same transformers out of
    [SPArrT unit A] ([dslp_aslp_unit_hom], [aslp_dslp_unit_hom]), an ASLP
    element is its DSLP component ([aslp_to_dslp_dslpOfASLP]), and the
    identity on transformers is an isomorphism between the monads [ASLP]
    and [DSLP]: [aslp_to_dslp] and [dslp_to_aslp] are mutually inverse,
    preserve [ret] and [bind], and carry the pointwise orders to each
    other.

    The two monads are given independently, each by its own arrow, so
    preservation of [ret] and [bind] is a theorem, and with it the ordered
    monad structure of [ASLP] ([OrderedMonad_ASLP]).  [sp_unit_terminating],
    and with it everything below, is classical. *)

Lemma sp_unit_terminating {A} (w : SPArrT unit A) :
  sp_monotone w -> sp_terminating w ->
  forall P a, w P a <-> P tt \/ w (fun _ => False) a.
Proof.
  intros Hm Ht P a. split.
  - intro H. destruct (classic (P tt)) as [Hp | Hn]; [ left; exact Hp | right ].
    refine (Hm P (fun _ => False) _ a H). intros [] Hp. exact (Hn Hp).
  - intros [Hp | Hb].
    + refine (Hm (fun _ => True) P _ a (Ht a)). intros [] _. exact Hp.
    + refine (Hm (fun _ => False) P _ a Hb). intros _ [].
Qed.

Lemma dslp_aslp_unit_hom {A} (w : SPArrT unit A) :
  sp_monotone w /\ sp_terminating w /\ sp_conjunctive w ->
  sp_monotone w /\ sp_terminating w /\ sp_disjunctive w.
Proof.
  intros [Hm [Ht _]]. split; [ exact Hm | split; [ exact Ht |] ].
  intros J [j0] p b. split.
  - intro H. destruct (proj1 (sp_unit_terminating w Hm Ht _ b) H) as [[i Hi] | Hb].
    + exists i. exact (proj2 (sp_unit_terminating w Hm Ht (p i) b) (or_introl Hi)).
    + exists j0. exact (proj2 (sp_unit_terminating w Hm Ht (p j0) b) (or_intror Hb)).
  - intros [i H].
    exact (Hm (p i) (fun u => exists i, p i u) (fun u Hu => ex_intro _ i Hu) b H).
Qed.

Lemma aslp_dslp_unit_hom {A} (w : SPArrT unit A) :
  sp_monotone w /\ sp_terminating w /\ sp_disjunctive w ->
  sp_monotone w /\ sp_terminating w /\ sp_conjunctive w.
Proof.
  intros [Hm [Ht _]]. split; [ exact Hm | split; [ exact Ht |] ].
  intros J _ p b. split.
  - intros H j. exact (Hm (fun u => forall i, p i u) (p j) (fun u Hu => Hu j) b H).
  - intro H. apply (proj2 (sp_unit_terminating w Hm Ht _ b)).
    destruct (classic (w (fun _ => False) b)) as [Hb | Hnb]; [ right; exact Hb | left ].
    intro i. destruct (proj1 (sp_unit_terminating w Hm Ht (p i) b) (H i)) as [Hi | Hb];
      [ exact Hi | exact (False_ind _ (Hnb Hb)) ].
Qed.

Definition aslp_to_dslp {A} (l : ASLP A) : DSLP A :=
  exist _ (getASLP l) (aslp_dslp_unit_hom _ (proj2_sig l)).

Definition dslp_to_aslp {A} (n : DSLP A) : ASLP A :=
  exist _ (getDSLPArr n) (dslp_aslp_unit_hom _ (proj2_sig n)).

Lemma get_aslp_to_dslp {A} (l : ASLP A) P a :
  getDSLPArr (aslp_to_dslp l) P a <-> getASLP l P a.
Proof. reflexivity. Qed.

Lemma get_dslp_to_aslp {A} (n : DSLP A) P a :
  getASLP (dslp_to_aslp n) P a <-> getDSLPArr n P a.
Proof. reflexivity. Qed.

Lemma dslp_to_aslp_to_dslp {A} (n : DSLP A) :
  @eq1 DSLP Eq1_DSLP A (aslp_to_dslp (dslp_to_aslp n)) n.
Proof. intros P a. reflexivity. Qed.

Lemma aslp_to_dslp_to_aslp {A} (l : ASLP A) :
  @eq1 ASLP Eq1_ASLP A (dslp_to_aslp (aslp_to_dslp l)) l.
Proof. intros P a. reflexivity. Qed.

Lemma ordASLP_aslp_to_dslp {A} (l l' : ASLP A) :
  ordASLP l l' <-> ordDSLP (aslp_to_dslp l) (aslp_to_dslp l').
Proof. split; intro H; exact H. Qed.

Lemma ordDSLP_dslp_to_aslp {A} (n n' : DSLP A) :
  ordDSLP n n' <-> ordASLP (dslp_to_aslp n) (dslp_to_aslp n').
Proof. split; intro H; exact H. Qed.

Lemma aslp_to_dslp_dslpOfASLP {A} (l : ASLP A) :
  @eq1 DSLP Eq1_DSLP A (aslp_to_dslp l) (dslpOfASLP l).
Proof.
  destruct (proj2_sig l) as [Hm [Ht _]].
  intros P a. split.
  - intro H. destruct (classic (getASLP l (fun _ => False) a)) as [Hb | Hnb];
      [ right; exact Hb | left ].
    intro Hc. destruct (proj1 (sp_unit_terminating (getASLP l) Hm Ht P a) H) as [Hp | Hb];
      [| exact (Hnb Hb) ].
    destruct (proj1 (sp_unit_terminating (getASLP l) Hm Ht (fun x => ~ P x) a) Hc)
      as [Hn | Hb]; [ exact (Hn Hp) | exact (Hnb Hb) ].
  - intro H. exact (proj2 (aslp_split l P a) (or_intror H)).
Qed.

(** So without state ASLP is a specification monad under its own order: the
    order and its laws are DSLP's, pulled back along [aslp_to_dslp]. *)

Lemma aslp_to_dslp_morphism :
  @MonadMorphism ASLP DSLP Monad_ASLP Monad_DSLP Eq1_ASLP Eq1_DSLP
    (fun A => @aslp_to_dslp A).
Proof.
  exact (@MonadMorphism_ext ASLP DSLP Monad_ASLP Monad_DSLP Eq1_ASLP Eq1_DSLP
           Eq1Equivalence_DSLP MonadLawsE_DSLP (fun A => @aslp_to_dslp A)
           (fun A => @dslpOfASLP unit A) (fun A l => aslp_to_dslp_dslpOfASLP l)
           dslpOfASLP_monad_morphism).
Qed.

Lemma dslp_to_aslp_morphism :
  @MonadMorphism DSLP ASLP Monad_DSLP Monad_ASLP Eq1_DSLP Eq1_ASLP
    (fun A => @dslp_to_aslp A).
Proof.
  constructor.
  - intros A x y H P a. exact (H P a).
  - intros A x P a. exact (iff_sym (mm_ret aslp_to_dslp_morphism x P a)).
  - intros A B m k P b.
    etransitivity;
      [| exact (iff_sym (mm_bind aslp_to_dslp_morphism (dslp_to_aslp m)
                           (fun a => dslp_to_aslp (k a)) P b)) ].
    exact (@Proper_bind DSLP Eq1_DSLP Monad_DSLP MonadLawsE_DSLP A B
             m (aslp_to_dslp (dslp_to_aslp m)) (fun P a => iff_refl _)
             k (fun a => aslp_to_dslp (dslp_to_aslp (k a))) (fun a P b => iff_refl _) P b).
Qed.

Theorem OrderedMonad_ASLP : @OrderedMonad ASLP Monad_ASLP Eq1_ASLP (@ordASLP).
Proof.
  exact (OrderedMonad_pullback (fun A => @aslp_to_dslp A) (@ordDSLP)
           aslp_to_dslp_morphism OrderedMonad_DSLP).
Qed.

(* ================================================================= *)
(** * The directly defined monad [ASLPSP]                             *)
(* ================================================================= *)

(** The dual of [DSPSP] in [DSPMonad.v].  Written down directly on
    [SPPure A = Prop -> A -> Prop], the ASLP carrier condition is
    terminating and disjunctive, and at a [Prop] precondition that is
    EQUIVALENT to the DSLP one, [MSingleton] ([term_disj_iff_msingleton]):
    termination alone already forces [MSingleton]
    ([terminating_to_msingleton]), and [MSingleton] gives both connectives
    back ([msingleton_to_meet], [msingleton_to_disjunctive]).

    So [ASLPSP] is [DSLPSP] under a different presentation of the same
    subset of [SPPure], and its monad structure is transported rather than
    rebuilt.

    [ASLPSP] and [ASLP] are the same monad: [aslpsp_to_aslp] and
    [aslp_to_aslpsp] are mutually inverse, preserve [ret] and [bind], and
    carry the orders to each other. *)

From Coq Require Import PropExtensionality.
From Incorrectness.SP Require Import RawSP.

Section PureASLPMonad.

  Definition TerminatingDisjunctive {A} (w : SPPure A) : Prop :=
    Terminating w /\ Disjunctive w.

  Definition ASLPSP (A : Type) : Type := { w : SPPure A | TerminatingDisjunctive w }.

  Definition getASLPSP {A} (w : ASLPSP A) : SPPure A := proj1_sig w.

  Theorem term_disj_iff_msingleton {A} (w : SPPure A) :
    TerminatingDisjunctive w <-> MSingleton w.
  Proof.
    split.
    - intros [HT _]. exact (terminating_to_msingleton w HT).
    - intro H. split;
        [ exact (proj1 (msingleton_to_meet w H))
        | exact (msingleton_to_disjunctive w H) ].
  Qed.

  Definition dslpsp_to_aslpsp {A} (w : DSLPSP A) : ASLPSP A :=
    exist _ (getDSLPSP w) (proj2 (term_disj_iff_msingleton (getDSLPSP w)) (proj2_sig w)).

  Definition aslpsp_to_dslpsp {A} (w : ASLPSP A) : DSLPSP A :=
    exist _ (getASLPSP w) (proj1 (term_disj_iff_msingleton (getASLPSP w)) (proj2_sig w)).

  Lemma getASLPSP_dslpsp_to_aslpsp {A} (w : DSLPSP A) p a :
    getASLPSP (dslpsp_to_aslpsp w) p a <-> getDSLPSP w p a.
  Proof. split; intro H; exact H. Qed.

  Lemma getDSLPSP_aslpsp_to_dslpsp {A} (w : ASLPSP A) p a :
    getDSLPSP (aslpsp_to_dslpsp w) p a <-> getASLPSP w p a.
  Proof. split; intro H; exact H. Qed.

  Definition retASLPSP {A} (v : A) : ASLPSP A := dslpsp_to_aslpsp (retDSLPSP v).

  Definition bindASLPSP {A B} (m : ASLPSP A) (k : A -> ASLPSP B) : ASLPSP B :=
    dslpsp_to_aslpsp (bindDSLPSP (aslpsp_to_dslpsp m) (fun a => aslpsp_to_dslpsp (k a))).

  #[global] Instance Monad_ASLPSP : Monad ASLPSP :=
    {| ret := fun _ => retASLPSP ;
      bind := fun _ _ => bindASLPSP |}.

  #[global] Instance Eq1_ASLPSP : Eq1 ASLPSP :=
    fun A m n => forall p a, getASLPSP m p a <-> getASLPSP n p a.

  #[global] Instance Eq1Equivalence_ASLPSP
    : @Eq1Equivalence ASLPSP _ Eq1_ASLPSP.
  Proof.
    intro A. constructor.
    - intros x p a. tauto.
    - intros x y H p a. specialize (H p a). tauto.
    - intros x y z H1 H2 p a. specialize (H1 p a); specialize (H2 p a). tauto.
  Qed.

  #[global] Instance MonadLawsE_ASLPSP : @MonadLawsE ASLPSP Eq1_ASLPSP _.
  Proof.
    destruct (@MonadLawsE_DSLPSP) as [Lbrl Lbrr Lbb Lpb].
    constructor.
    - intros A B f x. exact (Lbrl A B (fun a => aslpsp_to_dslpsp (f a)) x).
    - intros A x. exact (Lbrr A (aslpsp_to_dslpsp x)).
    - intros A B C x f g.
      exact (Lbb A B C (aslpsp_to_dslpsp x) (fun a => aslpsp_to_dslpsp (f a))
               (fun b => aslpsp_to_dslpsp (g b))).
    - intros A B x y Hxy f g Hfg.
      exact (Lpb A B (aslpsp_to_dslpsp x) (aslpsp_to_dslpsp y) Hxy
               (fun a => aslpsp_to_dslpsp (f a)) (fun a => aslpsp_to_dslpsp (g a)) Hfg).
  Qed.

  Definition ordASLPSP {A} (m1 m2 : ASLPSP A) : Prop :=
    forall p a, getASLPSP m1 p a -> getASLPSP m2 p a.
  Definition ordASLPSPAt {A} (pre : Prop) (m1 m2 : ASLPSP A) : Prop :=
    forall a, getASLPSP m1 pre a -> getASLPSP m2 pre a.

  Lemma ordASLPSP_refl A (m : ASLPSP A) : ordASLPSP m m.
  Proof. intros p a H. exact H. Qed.
  Lemma bindASLPSP_mono A B (m n : ASLPSP A) (f g : A -> ASLPSP B) :
    ordASLPSP m n -> (forall a, ordASLPSP (f a) (g a)) ->
    ordASLPSP (bindASLPSP m f) (bindASLPSP n g).
  Proof.
    intros Hmn Hfg p b Hb a. apply Hfg.
    apply (getMSP_mono (aslpsp_to_dslpsp (f a)) (getASLPSP m p a) (getASLPSP n p a) b).
    - exact (Hmn p a).
    - exact (Hb a).
  Qed.
End PureASLPMonad.

(* ================================================================= *)
(** ** [ASLPSP] is [ASLP]                                             *)
(* ================================================================= *)

(** Three identifications compose: [ASLPSP] is [DSLPSP] by construction,
    [DSLPSP] is [DSLP] ([DSLPMonad.v]), and [DSLP] is [ASLP] (above). *)

Lemma aslpsp_to_dslpsp_morphism :
  @MonadMorphism ASLPSP DSLPSP Monad_ASLPSP Monad_DSLPSP Eq1_ASLPSP Eq1_DSLPSP
    (fun A => @aslpsp_to_dslpsp A).
Proof.
  constructor.
  - intros A x y H p a. exact (H p a).
  - intros A a p b. reflexivity.
  - intros A B x k p b. reflexivity.
Qed.

Lemma dslpsp_to_aslpsp_morphism :
  @MonadMorphism DSLPSP ASLPSP Monad_DSLPSP Monad_ASLPSP Eq1_DSLPSP Eq1_ASLPSP
    (fun A => @dslpsp_to_aslpsp A).
Proof.
  constructor.
  - intros A x y H p a. exact (H p a).
  - intros A a p b. reflexivity.
  - intros A B x k p b. reflexivity.
Qed.

Lemma dslpsp_to_aslpsp_to_dslpsp {A} (w : DSLPSP A) :
  @eq1 DSLPSP Eq1_DSLPSP A (aslpsp_to_dslpsp (dslpsp_to_aslpsp w)) w.
Proof. intros p a. reflexivity. Qed.

Lemma aslpsp_to_dslpsp_to_aslpsp {A} (w : ASLPSP A) :
  @eq1 ASLPSP Eq1_ASLPSP A (dslpsp_to_aslpsp (aslpsp_to_dslpsp w)) w.
Proof. intros p a. reflexivity. Qed.

Lemma ordDSLPSP_dslpsp_to_aslpsp {A} (w w' : DSLPSP A) :
  ordDSLPSP w w' <-> ordASLPSP (dslpsp_to_aslpsp w) (dslpsp_to_aslpsp w').
Proof. reflexivity. Qed.

Lemma ordASLPSP_aslpsp_to_dslpsp {A} (w w' : ASLPSP A) :
  ordASLPSP w w' <-> ordDSLPSP (aslpsp_to_dslpsp w) (aslpsp_to_dslpsp w').
Proof. reflexivity. Qed.

Definition aslpsp_to_aslp {A} (w : ASLPSP A) : ASLP A :=
  dslp_to_aslp (dslpsp_to_dslp (aslpsp_to_dslpsp w)).

Definition aslp_to_aslpsp {A} (l : ASLP A) : ASLPSP A :=
  dslpsp_to_aslpsp (dslp_to_dslpsp (aslp_to_dslp l)).

Lemma get_aslpsp_to_aslp {A} (w : ASLPSP A) P a :
  getASLP (aslpsp_to_aslp w) P a <-> getASLPSP w (P tt) a.
Proof. reflexivity. Qed.

Lemma get_aslp_to_aslpsp {A} (l : ASLP A) p a :
  getASLPSP (aslp_to_aslpsp l) p a <-> getASLPPure l p a.
Proof. reflexivity. Qed.

(** The two maps are mutually inverse. *)

Lemma aslpsp_to_aslp_to_aslpsp {A} (w : ASLPSP A) :
  @eq1 ASLPSP Eq1_ASLPSP A (aslp_to_aslpsp (aslpsp_to_aslp w)) w.
Proof. intros p a. reflexivity. Qed.

Lemma aslp_to_aslpsp_to_aslp {A} (l : ASLP A) :
  @eq1 ASLP Eq1_ASLP A (aslpsp_to_aslp (aslp_to_aslpsp l)) l.
Proof.
  intros P a. apply (getASLP_cong l (fun _ => P tt) P a). intros []. reflexivity.
Qed.

(** Both preserve [ret] and [bind]. *)

Theorem aslpsp_to_aslp_morphism :
  @MonadMorphism ASLPSP ASLP Monad_ASLPSP Monad_ASLP Eq1_ASLPSP Eq1_ASLP
    (fun A => @aslpsp_to_aslp A).
Proof.
  exact (@MonadMorphism_comp ASLPSP DSLP ASLP Monad_ASLPSP Monad_DSLP Monad_ASLP
           Eq1_ASLPSP Eq1_DSLP Eq1_ASLP Eq1Equivalence_ASLP _ _
           (@MonadMorphism_comp ASLPSP DSLPSP DSLP Monad_ASLPSP Monad_DSLPSP Monad_DSLP
              Eq1_ASLPSP Eq1_DSLPSP Eq1_DSLP Eq1Equivalence_DSLP _ _
              aslpsp_to_dslpsp_morphism dslpsp_to_dslp_morphism)
           dslp_to_aslp_morphism).
Qed.

Theorem aslp_to_aslpsp_morphism :
  @MonadMorphism ASLP ASLPSP Monad_ASLP Monad_ASLPSP Eq1_ASLP Eq1_ASLPSP
    (fun A => @aslp_to_aslpsp A).
Proof.
  exact (@MonadMorphism_comp ASLP DSLPSP ASLPSP Monad_ASLP Monad_DSLPSP Monad_ASLPSP
           Eq1_ASLP Eq1_DSLPSP Eq1_ASLPSP Eq1Equivalence_ASLPSP _ _
           (@MonadMorphism_comp ASLP DSLP DSLPSP Monad_ASLP Monad_DSLP Monad_DSLPSP
              Eq1_ASLP Eq1_DSLP Eq1_DSLPSP Eq1Equivalence_DSLPSP _ _
              aslp_to_dslp_morphism dslp_to_dslpsp_morphism)
           dslpsp_to_aslpsp_morphism).
Qed.

(** Both preserve and reflect the order. *)

Lemma ordASLPSP_aslpsp_to_aslp {A} (w w' : ASLPSP A) :
  ordASLPSP w w' <-> ordASLP (aslpsp_to_aslp w) (aslpsp_to_aslp w').
Proof.
  split.
  - intros H P a. exact (H (P tt) a).
  - intros H p a. exact (H (fun _ => p) a).
Qed.

Lemma ordASLP_aslp_to_aslpsp {A} (l l' : ASLP A) :
  ordASLP l l' <-> ordASLPSP (aslp_to_aslpsp l) (aslp_to_aslpsp l').
Proof.
  split.
  - intros H p a. exact (H (fun _ => p) a).
  - intros H P a HP.
    refine (proj1 (getASLP_cong l' (fun _ => P tt) P a _) _);
      [ intros []; reflexivity |].
    apply (H (P tt) a).
    refine (proj2 (getASLP_cong l (fun _ => P tt) P a _) HP).
    intros []. reflexivity.
Qed.

(** So [ASLPSP] is a specification monad: its order is [DSLPSP]'s. *)

Theorem OrderedMonad_ASLPSP :
  @OrderedMonad ASLPSP Monad_ASLPSP Eq1_ASLPSP (@ordASLPSP).
Proof.
  exact (@OrderedMonad_pullback ASLPSP DSLPSP Monad_ASLPSP Monad_DSLPSP
           Eq1_ASLPSP Eq1_DSLPSP Eq1Equivalence_DSLPSP
           (fun A => @aslpsp_to_dslpsp A) (@ordDSLPSP)
           aslpsp_to_dslpsp_morphism OrderedMonad_DSLPSP).
Qed.

(** The three identifications are ordered isomorphisms. *)

Definition OrderedMonadIso_DSLPSP_ASLPSP :
  @OrderedMonadIso DSLPSP ASLPSP Monad_DSLPSP Monad_ASLPSP Eq1_DSLPSP Eq1_ASLPSP
    (@ordDSLPSP) (@ordASLPSP) :=
  {| omi_to := fun A => @dslpsp_to_aslpsp A ;
     omi_from := fun A => @aslpsp_to_dslpsp A ;
     omi_to_morphism := dslpsp_to_aslpsp_morphism ;
     omi_from_morphism := aslpsp_to_dslpsp_morphism ;
     omi_from_to := fun A w => dslpsp_to_aslpsp_to_dslpsp w ;
     omi_to_from := fun A w => aslpsp_to_dslpsp_to_aslpsp w ;
     omi_to_order := fun A w w' => ordDSLPSP_dslpsp_to_aslpsp w w' ;
     omi_from_order := fun A w w' => ordASLPSP_aslpsp_to_dslpsp w w' |}.

Definition OrderedMonadIso_ASLPSP_ASLP :
  @OrderedMonadIso ASLPSP ASLP Monad_ASLPSP Monad_ASLP Eq1_ASLPSP Eq1_ASLP
    (@ordASLPSP) (@ordASLP) :=
  {| omi_to := fun A => @aslpsp_to_aslp A ;
     omi_from := fun A => @aslp_to_aslpsp A ;
     omi_to_morphism := aslpsp_to_aslp_morphism ;
     omi_from_morphism := aslp_to_aslpsp_morphism ;
     omi_from_to := fun A w => aslpsp_to_aslp_to_aslpsp w ;
     omi_to_from := fun A l => aslp_to_aslpsp_to_aslp l ;
     omi_to_order := fun A w w' => ordASLPSP_aslpsp_to_aslp w w' ;
     omi_from_order := fun A l l' => ordASLP_aslp_to_aslpsp l l' |}.

Definition OrderedMonadIso_ASLP_DSLP :
  @OrderedMonadIso ASLP DSLP Monad_ASLP Monad_DSLP Eq1_ASLP Eq1_DSLP
    (@ordASLP) (@ordDSLP) :=
  {| omi_to := fun A => @aslp_to_dslp A ;
     omi_from := fun A => @dslp_to_aslp A ;
     omi_to_morphism := aslp_to_dslp_morphism ;
     omi_from_morphism := dslp_to_aslp_morphism ;
     omi_from_to := fun A l => aslp_to_dslp_to_aslp l ;
     omi_to_from := fun A n => dslp_to_aslp_to_dslp n ;
     omi_to_order := fun A l l' => ordASLP_aslp_to_dslp l l' ;
     omi_from_order := fun A n n' => ordDSLP_dslp_to_aslp n n' |}.

(** Lifted through [stateT S]:
    [stateT S DSLPSP ≅ stateT S ASLPSP ≅ stateT S ASLP ≅ stateT S DSLP]. *)

Definition OrderedMonadIso_StDSLPSP_StASLPSP (S : Type) :
  @OrderedMonadIso (stateT S DSLPSP) (stateT S ASLPSP)
    (@Monad_stateT S DSLPSP Monad_DSLPSP) (@Monad_stateT S ASLPSP Monad_ASLPSP)
    (@Eq1_stateT S DSLPSP Eq1_DSLPSP) (@Eq1_stateT S ASLPSP Eq1_ASLPSP)
    (@le_stateT S DSLPSP (@ordDSLPSP)) (@le_stateT S ASLPSP (@ordASLPSP)) :=
  OrderedMonadIso_stateT S OrderedMonadIso_DSLPSP_ASLPSP.

Definition OrderedMonadIso_StASLPSP_StASLP (S : Type) :
  @OrderedMonadIso (stateT S ASLPSP) (stateT S ASLP)
    (@Monad_stateT S ASLPSP Monad_ASLPSP) (@Monad_stateT S ASLP Monad_ASLP)
    (@Eq1_stateT S ASLPSP Eq1_ASLPSP) (@Eq1_stateT S ASLP Eq1_ASLP)
    (@le_stateT S ASLPSP (@ordASLPSP)) (@le_stateT S ASLP (@ordASLP)) :=
  @OrderedMonadIso_stateT S ASLPSP ASLP _ _ _ _ _ Eq1Equivalence_ASLP _ MonadLawsE_ASLP _ _
    OrderedMonadIso_ASLPSP_ASLP.

Definition OrderedMonadIso_StASLP_StDSLP (S : Type) :
  @OrderedMonadIso (stateT S ASLP) (stateT S DSLP)
    (@Monad_stateT S ASLP Monad_ASLP) (@Monad_stateT S DSLP Monad_DSLP)
    (@Eq1_stateT S ASLP Eq1_ASLP) (@Eq1_stateT S DSLP Eq1_DSLP)
    (@le_stateT S ASLP (@ordASLP)) (@le_stateT S DSLP (@ordDSLP)) :=
  @OrderedMonadIso_stateT S ASLP DSLP _ _ _ _ Eq1Equivalence_ASLP _ MonadLawsE_ASLP _ _ _
    OrderedMonadIso_ASLP_DSLP.

(** [stateT S ASLPSP] is a specification monad ([OrderedMonad_stateT]), so
    an ordered isomorphism with [ASLPSt S] would make [ASLPSt S] one too
    ([OrderedMonad_of_iso]).  With two distinct states it is not. *)

Theorem no_OrderedMonadIso_ASLPSt {S} (s0 s1 : S) :
  s0 <> s1 ->
  @OrderedMonadIso (ASLPSt S) (stateT S ASLPSP)
    (Monad_ASLPSt S) (@Monad_stateT S ASLPSP Monad_ASLPSP)
    (Eq1_ASLPSt S) (@Eq1_stateT S ASLPSP Eq1_ASLPSP)
    (@ordASLPSt S) (@le_stateT S ASLPSP (@ordASLPSP)) -> False.
Proof.
  intros Hne I.
  exact (not_OrderedMonad_ASLPSt_two_states s0 s1 Hne
           (OrderedMonad_of_iso (@ordASLPSt S) (@le_stateT S ASLPSP (@ordASLPSP)) I
              (OrderedMonad_stateT (@ordASLPSP) OrderedMonad_ASLPSP))).
Qed.

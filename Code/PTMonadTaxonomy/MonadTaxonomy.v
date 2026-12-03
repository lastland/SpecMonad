(** * The taxonomy on the predicate-transformer monads

    The three relations of the taxonomy -- implication, contrapositive,
    Galois connection -- as relations between monads.  No computation and
    no observation appears: an element of a monad is a predicate
    transformer, and the relations are between elements.

    [Carriers.v] places the carriers of the monads inside the
    monotone arrow carrier, where the three relations are stated once
    ([TransformerRelations.v]).  This file states them on the monads; its
    [Section Flavours] has the edges between the eight monads.

    They are defined on the two broad monads, in the monads' own terms:

      [WSt S]                      monotone WP transformers
      [SPStMonotone.SPStMon S]     monotone SP transformers

      implication      [impliesWSt] on [WSt S];  [impliesSPSt] on [SPStMon S]
      contrapositive   [contraWSt] on [WSt S];  [contraSPSt] on [SPStMon S]
      Galois           [GaloisSPWP m w]: the SP element is left adjoint to the WP one
                       [GaloisWPSP w m]: the WP element is left adjoint to the SP one

    Each is the corresponding relation of the arrow carrier
    ([TransformerRelations.v]), read through the carrier isomorphisms of
    the first part ([impliesWSt_pt], [contraWSt_pt], [GaloisSPWP_pt]
    &c.), and has that relation's laws.

    Each is a RELATION BETWEEN MONADS ([Lib/Monad/MonadRelation.v]): it holds
    at [ret] and is preserved by [bind].  [SPStMon S] has two structures,
    angelic and demonic, each a monad only up to an inequation
    ([MonotoneSPSt.v]); the contrapositive exchanges them, and
    each Galois relation pairs one of them with [WSt S].

    Every flavour maps into its broad monad ([toWSt]; [asSPStMon] &c.), and
    [Section Flavours] has the instances between the flavours' own monads,
    one theorem each:

      implication, WP   [MonadRelation_dwp_implies_dwlp] and its converse
                        [MonadRelation_dwlp_implies_dwp]; likewise
                        DWP - AWP, AWP - AWLP, DWLP - AWLP
      implication, SP   [MonadRelation_dsp_implies_asp] and its converse
                        [MonadRelation_asp_implies_dsp]; likewise
                        DSP - DSLP, ASP - ASLP, DSLP - ASLP
      contrapositive    [MonadRelation_contra_awp_dwlp_one] and [_two];
                        likewise DWP - AWLP, ASP - DSLP, DSP - ASLP
      Galois            [MonadRelation_galois_asp_dwlp],
                        [MonadRelation_galois_awp_dslp]

    Between SP flavours, DSP and ASLP are compared through one of their two
    parts ([aspOfDSP], [dslpOfDSP]; [aspOfASLP], [dslpOfASLP]): the
    ASP part on an edge with ASP, the DSLP part on an edge with DSLP.  [bind]
    does not preserve the pointwise order of DSP or of ASLP
    ([not_OrderedMonad_DSPSt], [not_OrderedMonad_ASLPSt]); it preserves the
    order of ASP or of DSLP read through a part, since each part is a monad
    morphism ([aspOfDSP_St_morphism] &c., [MonadRelation_order_morphisms]).
    A DSP element is the meet of its parts and an ASLP element the join of
    its ([dsp_meet_parts], [aslp_join_parts]), so
    in the four directions of the taxonomy an instance entails the
    implication between the elements themselves ([dsp_implies_asp_part]
    &c.).  A converse instance relates an element to a part only:
    [MonadRelation_asp_implies_dsp] says that the ASP element implies the ASP
    part of the DSP element.

    In a contrapositive or Galois instance every element of either flavour
    has a partner in the other ([contra_awp_in_dwlp], [galois_asp_in_dwlp]
    &c.), unique by the laws of the relation.

    The relations do not depend on the transformers a monad is built with
    ([Lib/Monad/MonadRelation.v]).  On the WP side implication and the
    contrapositive are relations of the base monad [WPure] with itself
    ([MonadRelation_impliesWPure], [MonadRelation_contraWPure]); the ones on
    [WSt S] are their [stateT] lifts ([impliesWSt_lift], [contraWSt_lift]),
    and one more lift gives them on [WStExc S] and between any two flavours
    with state and exceptions ([MonadRelation_impliesWStExc],
    [MonadRelation_implies_WPSubStExc] &c.).  On the SP side an implication
    instance is an order read through a part, and each part is a monad
    morphism at every stack ([aspOfDSP_St_morphism],
    [aspOfDSP_StExc_morphism] &c.), so the eight instances hold again
    between the state-and-exception monads
    ([MonadRelation_dsp_implies_asp_exc] &c.).  An SP contrapositive
    between ASP and DSLP holds at [ret] and is preserved by [bind]: with
    state through the angelic and the demonic structure of [SPStMon S]
    ([MonadRelation_contraSPSt]), and without state and with exceptions
    directly.  Negation exchanges the two parts, so a DSP element and an
    ASLP element are contrapositive exactly when the ASP part of the one and
    the DSLP part of the other are ([contra_dsp_aslp_parts]), and the
    instances between DSP and ASLP are read through the parts
    ([MonadRelation_contra_dsp_aslp_pure],
    [MonadRelation_contra_dsp_aslp_exc_one] &c.).

    A Galois relation has an SP side and a WP side, and each of the two
    Galois instances holds without state, with state, and with state and
    exceptions.  Without state an element of ASP or DSLP is determined by
    the outputs it produces, an element of the monad [Pred] of sets of
    results; the Galois relations between [Pred] and [WPure]
    ([GaloisPredWP], [GaloisWPPred]; [PredMonad.v]) are relations of monads,
    and reading an element as its outputs preserves [ret] and [bind]
    ([MonadRelation_galois_asp_dwlp_pure],
    [MonadRelation_galois_awp_dslp_pure]).  With state the Galois relations
    between [SPStMon S] and [WSt S] are relations of monads
    ([MonadRelation_GaloisSPWP], [MonadRelation_GaloisWPSP]), read through
    the inclusions of the flavours ([MonadRelation_galois_asp_dwlp],
    [MonadRelation_galois_awp_dslp]).  With state and exceptions each
    instance follows from the [ret] and [bind] of the two monads
    ([MonadRelation_galois_asp_dwlp_exc],
    [MonadRelation_galois_awp_dslp_exc]).

    Without state the implication instances hold through the parts
    ([MonadRelation_asp_implies_aslp_pure] &c.), while implication between
    the elements themselves holds of any two ([asp_implies_aslp_any_pure]
    &c.).

    Without any transformer the flavours collapse two by two
    ([DSPMonad.v], [ASLPMonad.v]): a DSP element is an ASP element
    ([dsp_to_asp]), and an ASLP element a DSLP element ([aslp_to_dslp]).
    "The same transformer" is then a relation between the two monads
    ([MonadRelation_dsp_asp_pure], [MonadRelation_aslp_dslp_pure]).

    Statements marked classical use excluded middle; the others do not.
    Every relation of monads with DSP or ASLP on one side is classical,
    because the two monads are ([DSPMonad.v], [ASLPMonad.v]).  The
    contrapositives are classical.  The Galois relations are not, at any
    stack. *)

From Coq Require Import Morphisms RelationClasses Relation_Definitions Setoid Classical_Prop.
From ExtLib Require Import Monad StateMonad OptionMonad.
From ITree Require Import Basics.Monad.
From Incorrectness.Lib.Arrow Require Import
  Arrow OptionArrowT StateArrowT.
From Incorrectness.Lib.Monad Require Import
  OrderedMonad.
From Incorrectness.Lib.Arrow Require Import
  ArrowMonad.
From Incorrectness.Lib.Monad Require Import
  MonadRelation.
From Incorrectness.Lib.Monad Require Import TransformerLaws.
From Incorrectness.SP Require Import SPostArr DSPASLPArr.
From Incorrectness.PTMonadTaxonomy Require Import TransformerRelations.
From Incorrectness.WP Require Import
  WPure WPVariants.
From Incorrectness.SP Require Import
  ASPMonad DSLPMonad DSPMonad ASLPMonad.
From Incorrectness.PTMonadTaxonomy Require Import SPStBindComparisons.
From Incorrectness.Relational Require
  PredMonad.
From Incorrectness.SP Require
  RawSP.
From Incorrectness.PTMonadTaxonomy Require
  MonotoneSPSt.
From Incorrectness.PTMonadTaxonomy Require Import Carriers.

Import MonotoneSPSt.SPStMonotone.

Local Notation Monad_SPStMon_angelic := (@AngelicMonotone.Monad__AngelicSPStMon _).
Local Notation Monad_SPStMon_demonic := (@DemonicMonotone.Monad__DemonicSPStMon _).

Local Notation Pred := PredMonad.PredM.Pred.
Local Notation Monad_Pred := PredMonad.PredM.Monad_Pred.
(* ================================================================= *)
(** * The three relations, on the monads                             *)
(* ================================================================= *)

(* ================================================================= *)
(** ** The base WP monad [WPure]                                     *)
(* ================================================================= *)

(** Implication and the contrapositive are relations of [WPure] with itself,
    and every WP monad of the development is a stack of monad transformers
    over [WPure] or over one of its flavours.  A monad relation lifts through
    each transformer ([Lib/Monad/MonadRelation.v]), so the two relations are
    proved once, here, and every stack inherits them: pointwise in the start
    state under [stateT], at postconditions on [option A] under [optionT]. *)

Section WPureRelations.

  Definition impliesWPure {A} (w1 w2 : WPure A) : Prop :=
    forall Q : A -> Prop, w1 Q -> w2 Q.

  Definition contraWPure {A} (w1 w2 : WPure A) : Prop :=
    forall Q : A -> Prop, w1 Q <-> ~ w2 (fun a => ~ Q a).

  Theorem MonadRelation_impliesWPure :
    @MonadRelation WPure WPure Monad_WPure Monad_WPure (fun A => @impliesWPure A).
  Proof.
    constructor.
    - intros A a Q H. exact H.
    - intros A B m n k k' Hm Hk Q H.
      exact (Hm _ (getWPure_mono m _ _ (fun a Ha => Hk a Q Ha) H)).
  Qed.

  (** Classical. *)
  Theorem MonadRelation_contraWPure :
    @MonadRelation WPure WPure Monad_WPure Monad_WPure (fun A => @contraWPure A).
  Proof.
    constructor.
    - intros A a Q. change (Q a <-> ~ ~ Q a). split.
      + intros H Hn. exact (Hn H).
      + apply NNPP.
    - intros A B m n k k' Hm Hk Q.
      change (getWPure m (fun a => getWPure (k a) Q)
              <-> ~ getWPure n (fun a => getWPure (k' a) (fun b => ~ Q b))).
      split.
      + intros H Hn. apply (proj1 (Hm _) H).
        refine (getWPure_mono n _ _ _ Hn). intros a Ha Hka.
        exact (proj1 (Hk a Q) Hka Ha).
      + intro Hn. apply (proj2 (Hm _)). intro H. apply Hn.
        refine (getWPure_mono n _ _ _ H). intros a Ha.
        apply NNPP. intro Hk'. apply Ha. exact (proj2 (Hk a Q) Hk').
  Qed.

  (** Any two flavours, through their inclusions into [WPure]. *)
  Lemma MonadRelation_implies_toWPure (h1 h2 : WPHealth) :
    @MonadRelation (WPSub h1) (WPSub h2) (Monad_WPSub h1) (Monad_WPSub h2)
      (fun A w1 w2 => impliesWPure (toWPure w1) (toWPure w2)).
  Proof.
    refine (@MonadRelation_pullback (WPSub h1) (WPSub h2)
              (Monad_WPSub h1) (Monad_WPSub h2)
              WPure WPure Monad_WPure Monad_WPure
              (fun A => @impliesWPure A)
              (fun A => @eq1 WPure Eq1_WPure A) (fun A => @eq1 WPure Eq1_WPure A)
              (fun A => @toWPure h1 A) (fun A => @toWPure h2 A)
              _
              (fun A a => toWPure_ret h1 a) (fun A B m k => toWPure_bind h1 m k)
              (fun A a => toWPure_ret h2 a) (fun A B n k => toWPure_bind h2 n k)
              MonadRelation_impliesWPure).
    intros A x x' y y' Ex Ey H Q Hx.
    apply (proj2 (Ey Q)). apply (H Q). exact (proj1 (Ex Q) Hx).
  Qed.

  (** Classical. *)
  Lemma MonadRelation_contra_toWPure (h1 h2 : WPHealth) :
    @MonadRelation (WPSub h1) (WPSub h2) (Monad_WPSub h1) (Monad_WPSub h2)
      (fun A w1 w2 => contraWPure (toWPure w1) (toWPure w2)).
  Proof.
    refine (@MonadRelation_pullback (WPSub h1) (WPSub h2)
              (Monad_WPSub h1) (Monad_WPSub h2)
              WPure WPure Monad_WPure Monad_WPure
              (fun A => @contraWPure A)
              (fun A => @eq1 WPure Eq1_WPure A) (fun A => @eq1 WPure Eq1_WPure A)
              (fun A => @toWPure h1 A) (fun A => @toWPure h2 A)
              _
              (fun A a => toWPure_ret h1 a) (fun A B m k => toWPure_bind h1 m k)
              (fun A a => toWPure_ret h2 a) (fun A B n k => toWPure_bind h2 n k)
              MonadRelation_contraWPure).
    intros A x x' y y' Ex Ey H Q.
    etransitivity; [ exact (Ex Q) |]. etransitivity; [ exact (H Q) |].
    split; intros Hn Hy; apply Hn; apply (Ey (fun a => ~ Q a)); exact Hy.
  Qed.
End WPureRelations.

(* ================================================================= *)
(** ** The WP monad [WSt S]                                          *)
(* ================================================================= *)

Section WPMonad.
  Context {S : Type}.

  (** *** Implication *)

  Definition impliesWSt {A} (w1 w2 : WSt S A) : Prop :=
    forall (Q : A * S -> Prop) s, runStateT w1 s Q -> runStateT w2 s Q.

  Lemma impliesWSt_pt {A} (w1 w2 : WSt S A) :
    impliesWSt w1 w2 <-> pt_le (wstPT w1) (wstPT w2).
  Proof. split; intro H; exact H. Qed.

  (** It is the converse of the refinement [ordWSt]. *)
  Lemma impliesWSt_ordWSt {A} (w1 w2 : WSt S A) : impliesWSt w1 w2 <-> ordWSt w2 w1.
  Proof. split; [ intros H s Q; exact (H Q s) | intros H Q s; exact (H s Q) ]. Qed.

  Theorem OrderedMonad_impliesWSt :
    @OrderedMonad (WSt S) (Monad__WSt S) (Eq1__WSt S) (fun A => @impliesWSt A).
  Proof.
    refine (OrderedMonad_iff (fun A (x y : WSt S A) => ordWSt y x) _
              (fun A x y => iff_sym (impliesWSt_ordWSt x y)) _).
    exact (@OrderedMonad_flip (WSt S) _ _ (Eq1Equivalence__WSt S) _
             (OrderedMonad_WSt S)).
  Qed.

  (** It is the [stateT] lift of implication in [WPure]. *)
  Lemma impliesWSt_lift {A} (w1 w2 : WSt S A) :
    impliesWSt w1 w2 <-> forall s, impliesWPure (runStateT w1 s) (runStateT w2 s).
  Proof. split; [ intros H s Q; exact (H Q s) | intros H Q s; exact (H s Q) ]. Qed.

  Theorem MonadRelation_impliesWSt :
    @MonadRelation (WSt S) (WSt S) (Monad__WSt S) (Monad__WSt S) (fun A => @impliesWSt A).
  Proof.
    exact (MonadRelation_iff _ _ (fun A w1 w2 => iff_sym (impliesWSt_lift w1 w2))
             (MonadRelation_stateT _ S MonadRelation_impliesWPure)).
  Qed.

  (** *** The contrapositive relation *)

  Definition contraWSt {A} (w1 w2 : WSt S A) : Prop :=
    forall (Q : A * S -> Prop) s,
      runStateT w1 s Q <-> ~ runStateT w2 s (fun r => ~ Q r).

  Lemma contraWSt_pt {A} (w1 w2 : WSt S A) :
    contraWSt w1 w2 <-> Contrapositive (wstPT w1) (wstPT w2).
  Proof. split; intro H; exact H. Qed.

  (** Every element has a contrapositive. *)
  Lemma contraWSt_exists {A} (w : WSt S A) : exists w', contraWSt w' w.
  Proof. exists (ptWSt (pt_dual (wstPT w))). intros Q s. reflexivity. Qed.

  Lemma contraWSt_eq1 {A} (w1 w1' w2 w2' : WSt S A) :
    @eq1 (WSt S) (Eq1__WSt S) A w1 w1' -> @eq1 (WSt S) (Eq1__WSt S) A w2 w2' ->
    (contraWSt w1 w2 <-> contraWSt w1' w2').
  Proof.
    intros E1 E2.
    pose proof (proj1 (eq1_WSt_pt w1 w1') E1) as F1.
    pose proof (proj1 (eq1_WSt_pt w2 w2') E2) as F2.
    split.
    - exact (Contrapositive_eq (wstPT w1) (wstPT w1') (wstPT w2) (wstPT w2') F1 F2).
    - exact (Contrapositive_eq (wstPT w1') (wstPT w1) (wstPT w2') (wstPT w2)
               (fun Q s => iff_sym (F1 Q s)) (fun Q s => iff_sym (F2 Q s))).
  Qed.

  (** Classical. *)
  Lemma contraWSt_sym {A} (w1 w2 : WSt S A) : contraWSt w1 w2 -> contraWSt w2 w1.
  Proof. exact (Contrapositive_sym (wstPT w1) (wstPT w2)). Qed.

  (** Each side determines the other. *)
  Lemma contraWSt_functional {A} (w1 w1' w2 : WSt S A) :
    contraWSt w1 w2 -> contraWSt w1' w2 -> @eq1 (WSt S) (Eq1__WSt S) A w1 w1'.
  Proof.
    intros H H'. apply eq1_WSt_pt.
    exact (Contrapositive_functional (wstPT w1) (wstPT w1') (wstPT w2) H H').
  Qed.

  (** Classical. *)
  Lemma contraWSt_injective {A} (w1 w2 w2' : WSt S A) :
    contraWSt w1 w2 -> contraWSt w1 w2' -> @eq1 (WSt S) (Eq1__WSt S) A w2 w2'.
  Proof.
    intros H H'. apply eq1_WSt_pt.
    exact (Contrapositive_injective (wstPT w1) (wstPT w2) (wstPT w2') H H').
  Qed.

  (** It reverses implication. *)
  Lemma contraWSt_antitone {A} (w1 w2 w1' w2' : WSt S A) :
    contraWSt w1 w2 -> contraWSt w1' w2' -> impliesWSt w2 w2' -> impliesWSt w1' w1.
  Proof.
    exact (Contrapositive_antitone (wstPT w1) (wstPT w2) (wstPT w1') (wstPT w2')).
  Qed.

  (** Classical. *)
  Lemma contraWSt_order {A} (w1 w2 w1' w2' : WSt S A) :
    contraWSt w1 w2 -> contraWSt w1' w2' -> (impliesWSt w1 w1' <-> impliesWSt w2' w2).
  Proof.
    intros H H'. split.
    - exact (contraWSt_antitone w2 w1 w2' w1' (contraWSt_sym _ _ H) (contraWSt_sym _ _ H')).
    - exact (contraWSt_antitone w1' w2' w1 w2 H' H).
  Qed.

  (** It exchanges meets and joins. *)
  Definition meetWSt {A} (w1 w2 : WSt S A) : WSt S A :=
    ptWSt (pt_meet (wstPT w1) (wstPT w2)).

  Definition joinWSt {A} (w1 w2 : WSt S A) : WSt S A :=
    ptWSt (pt_join (wstPT w1) (wstPT w2)).

  Lemma meetWSt_get {A} (w1 w2 : WSt S A) Q s :
    runStateT (meetWSt w1 w2) s Q <-> runStateT w1 s Q /\ runStateT w2 s Q.
  Proof. reflexivity. Qed.

  Lemma joinWSt_get {A} (w1 w2 : WSt S A) Q s :
    runStateT (joinWSt w1 w2) s Q <-> runStateT w1 s Q \/ runStateT w2 s Q.
  Proof. reflexivity. Qed.

  Lemma contraWSt_meet_join {A} (w1 w2 w1' w2' : WSt S A) :
    contraWSt w1 w2 -> contraWSt w1' w2' ->
    contraWSt (meetWSt w1 w1') (joinWSt w2 w2').
  Proof.
    exact (Contrapositive_meet_join (wstPT w1) (wstPT w2) (wstPT w1') (wstPT w2')).
  Qed.

  (** Classical. *)
  Lemma contraWSt_join_meet {A} (w1 w2 w1' w2' : WSt S A) :
    contraWSt w1 w2 -> contraWSt w1' w2' ->
    contraWSt (joinWSt w1 w1') (meetWSt w2 w2').
  Proof.
    exact (Contrapositive_join_meet (wstPT w1) (wstPT w2) (wstPT w1') (wstPT w2')).
  Qed.

  (** It is the [stateT] lift of the contrapositive in [WPure], so it holds at
      [ret] and is preserved by [bind].  Classical. *)
  Lemma contraWSt_lift {A} (w1 w2 : WSt S A) :
    contraWSt w1 w2 <-> forall s, contraWPure (runStateT w1 s) (runStateT w2 s).
  Proof. split; [ intros H s Q; exact (H Q s) | intros H Q s; exact (H s Q) ]. Qed.

  Theorem MonadRelation_contraWSt :
    @MonadRelation (WSt S) (WSt S) (Monad__WSt S) (Monad__WSt S) (fun A => @contraWSt A).
  Proof.
    exact (MonadRelation_iff _ _ (fun A w1 w2 => iff_sym (contraWSt_lift w1 w2))
             (MonadRelation_stateT _ S MonadRelation_contraWPure)).
  Qed.
End WPMonad.

(* ================================================================= *)
(** ** The WP monad [WStExc S]                                       *)
(* ================================================================= *)

(** One transformer further: [WStExc S] is [stateT S (optionT WPure)], and
    the two relations are the lifts of the base ones through both
    transformers.  Postconditions are on [option (A * S)].  The same holds
    for any pair of flavours, whose state-and-exception monads are
    [stateT S (optionT (WPSub h))]. *)

Section WPExcMonad.
  Context {S : Type}.

  Definition impliesWStExc {A} (w1 w2 : WStExc S A) : Prop :=
    forall (Q : option (A * S) -> Prop) s,
      unOptionT (runStateT w1 s) Q -> unOptionT (runStateT w2 s) Q.

  Definition contraWStExc {A} (w1 w2 : WStExc S A) : Prop :=
    forall (Q : option (A * S) -> Prop) s,
      unOptionT (runStateT w1 s) Q <-> ~ unOptionT (runStateT w2 s) (fun r => ~ Q r).

  Theorem MonadRelation_impliesWStExc :
    @MonadRelation (WStExc S) (WStExc S) (Monad__WStExc S) (Monad__WStExc S)
      (fun A => @impliesWStExc A).
  Proof.
    refine (MonadRelation_iff _ _ _
              (MonadRelation_stateT _ S (MonadRelation_optionT _ MonadRelation_impliesWPure))).
    intros A w1 w2. split; [ intros H Q s; exact (H s Q) | intros H s Q; exact (H Q s) ].
  Qed.

  (** Classical. *)
  Theorem MonadRelation_contraWStExc :
    @MonadRelation (WStExc S) (WStExc S) (Monad__WStExc S) (Monad__WStExc S)
      (fun A => @contraWStExc A).
  Proof.
    refine (MonadRelation_iff _ _ _
              (MonadRelation_stateT _ S (MonadRelation_optionT _ MonadRelation_contraWPure))).
    intros A w1 w2. split; [ intros H Q s; exact (H s Q) | intros H s Q; exact (H Q s) ].
  Qed.

  Theorem MonadRelation_implies_WPSubStExc (h1 h2 : WPHealth) :
    @MonadRelation (stateT S (optionT (WPSub h1))) (stateT S (optionT (WPSub h2)))
      (@Monad_stateT S _ (@Monad_optionT _ (Monad_WPSub h1)))
      (@Monad_stateT S _ (@Monad_optionT _ (Monad_WPSub h2)))
      (fun A m n => forall s,
         impliesWPure (toWPure (unOptionT (runStateT m s)))
                      (toWPure (unOptionT (runStateT n s)))).
  Proof.
    exact (MonadRelation_stateT _ S
             (MonadRelation_optionT _ (MonadRelation_implies_toWPure h1 h2))).
  Qed.

  (** Classical. *)
  Theorem MonadRelation_contra_WPSubStExc (h1 h2 : WPHealth) :
    @MonadRelation (stateT S (optionT (WPSub h1))) (stateT S (optionT (WPSub h2)))
      (@Monad_stateT S _ (@Monad_optionT _ (Monad_WPSub h1)))
      (@Monad_stateT S _ (@Monad_optionT _ (Monad_WPSub h2)))
      (fun A m n => forall s,
         contraWPure (toWPure (unOptionT (runStateT m s)))
                     (toWPure (unOptionT (runStateT n s)))).
  Proof.
    exact (MonadRelation_stateT _ S
             (MonadRelation_optionT _ (MonadRelation_contra_toWPure h1 h2))).
  Qed.
End WPExcMonad.

(* ================================================================= *)
(** ** The SP monad [SPStMon S]                                      *)
(* ================================================================= *)

Section SPMonad.
  Context {S : Type}.

  (** *** The two structures *)

  (** *** Implication *)

  (** The pointwise order [ordSPStMon] of [MonotoneSPSt.v]. *)
  Definition impliesSPSt {A} (m n : SPStMon S A) : Prop :=
    forall (P : S -> Prop) r, proj1_sig m P r -> proj1_sig n P r.

  Lemma impliesSPSt_pt {A} (m n : SPStMon S A) :
    impliesSPSt m n <-> pt_le (spstPT m) (spstPT n).
  Proof. split; intro H; exact H. Qed.

  Lemma impliesSPSt_ord {A} (m n : SPStMon S A) : impliesSPSt m n <-> m ≦ n.
  Proof. split; intro H; exact H. Qed.

  (** It is compatible with each structure. *)
  Theorem MonadRelation_impliesSPSt_angelic :
    @MonadRelation (SPStMon S) (SPStMon S) Monad_SPStMon_angelic Monad_SPStMon_angelic
      (fun A => @impliesSPSt A).
  Proof.
    constructor.
    - intros A a P r H. exact H.
    - intros A B m n k k'. exact (AngelicMonotone.bind_monotone m n k k').
  Qed.

  Theorem MonadRelation_impliesSPSt_demonic :
    @MonadRelation (SPStMon S) (SPStMon S) Monad_SPStMon_demonic Monad_SPStMon_demonic
      (fun A => @impliesSPSt A).
  Proof.
    constructor.
    - intros A a P r H. exact H.
    - intros A B m n k k'. exact (DemonicMonotone.bind_monotone m n k k').
  Qed.

  (** *** The contrapositive relation *)

  Definition contraSPSt {A} (m1 m2 : SPStMon S A) : Prop :=
    forall (P : S -> Prop) r,
      proj1_sig m1 P r <-> ~ proj1_sig m2 (fun s => ~ P s) r.

  Lemma contraSPSt_pt {A} (m1 m2 : SPStMon S A) :
    contraSPSt m1 m2 <-> Contrapositive (spstPT m1) (spstPT m2).
  Proof. split; intro H; exact H. Qed.

  (** Every element has a contrapositive. *)
  Lemma contraSPSt_exists {A} (m : SPStMon S A) : exists m', contraSPSt m' m.
  Proof. exists (ptSPSt (pt_dual (spstPT m))). intros P r. reflexivity. Qed.

  Lemma contraSPSt_equiv {A} (m1 m1' m2 m2' : SPStMon S A) :
    m1 ≈ m1' -> m2 ≈ m2' -> (contraSPSt m1 m2 <-> contraSPSt m1' m2').
  Proof.
    intros [E1 E1'] [E2 E2']. split.
    - exact (Contrapositive_eq (spstPT m1) (spstPT m1') (spstPT m2) (spstPT m2')
               (fun P r => conj (E1 P r) (E1' P r)) (fun P r => conj (E2 P r) (E2' P r))).
    - exact (Contrapositive_eq (spstPT m1') (spstPT m1) (spstPT m2') (spstPT m2)
               (fun P r => conj (E1' P r) (E1 P r)) (fun P r => conj (E2' P r) (E2 P r))).
  Qed.

  (** Classical. *)
  Lemma contraSPSt_sym {A} (m1 m2 : SPStMon S A) : contraSPSt m1 m2 -> contraSPSt m2 m1.
  Proof. exact (Contrapositive_sym (spstPT m1) (spstPT m2)). Qed.

  (** Each side determines the other. *)
  Lemma contraSPSt_functional {A} (m1 m1' m2 : SPStMon S A) :
    contraSPSt m1 m2 -> contraSPSt m1' m2 -> m1 ≈ m1'.
  Proof.
    intros H H'.
    pose proof (Contrapositive_functional (spstPT m1) (spstPT m1') (spstPT m2) H H') as E.
    split; intros P r; apply E.
  Qed.

  (** Classical. *)
  Lemma contraSPSt_injective {A} (m1 m2 m2' : SPStMon S A) :
    contraSPSt m1 m2 -> contraSPSt m1 m2' -> m2 ≈ m2'.
  Proof.
    intros H H'.
    pose proof (Contrapositive_injective (spstPT m1) (spstPT m2) (spstPT m2') H H') as E.
    split; intros P r; apply E.
  Qed.

  (** It reverses implication. *)
  Lemma contraSPSt_antitone {A} (m1 m2 m1' m2' : SPStMon S A) :
    contraSPSt m1 m2 -> contraSPSt m1' m2' -> impliesSPSt m2 m2' -> impliesSPSt m1' m1.
  Proof.
    exact (Contrapositive_antitone (spstPT m1) (spstPT m2) (spstPT m1') (spstPT m2')).
  Qed.

  (** Classical. *)
  Lemma contraSPSt_order {A} (m1 m2 m1' m2' : SPStMon S A) :
    contraSPSt m1 m2 -> contraSPSt m1' m2' -> (impliesSPSt m1 m1' <-> impliesSPSt m2' m2).
  Proof.
    intros H H'. split.
    - exact (contraSPSt_antitone m2 m1 m2' m1' (contraSPSt_sym _ _ H) (contraSPSt_sym _ _ H')).
    - exact (contraSPSt_antitone m1' m2' m1 m2 H' H).
  Qed.

  (** It exchanges meets and joins. *)
  Definition meetSPSt {A} (m1 m2 : SPStMon S A) : SPStMon S A :=
    ptSPSt (pt_meet (spstPT m1) (spstPT m2)).

  Definition joinSPSt {A} (m1 m2 : SPStMon S A) : SPStMon S A :=
    ptSPSt (pt_join (spstPT m1) (spstPT m2)).

  Lemma meetSPSt_get {A} (m1 m2 : SPStMon S A) P r :
    proj1_sig (meetSPSt m1 m2) P r <-> proj1_sig m1 P r /\ proj1_sig m2 P r.
  Proof. reflexivity. Qed.

  Lemma joinSPSt_get {A} (m1 m2 : SPStMon S A) P r :
    proj1_sig (joinSPSt m1 m2) P r <-> proj1_sig m1 P r \/ proj1_sig m2 P r.
  Proof. reflexivity. Qed.

  Lemma contraSPSt_meet_join {A} (m1 m2 m1' m2' : SPStMon S A) :
    contraSPSt m1 m2 -> contraSPSt m1' m2' ->
    contraSPSt (meetSPSt m1 m1') (joinSPSt m2 m2').
  Proof.
    exact (Contrapositive_meet_join (spstPT m1) (spstPT m2) (spstPT m1') (spstPT m2')).
  Qed.

  (** Classical. *)
  Lemma contraSPSt_join_meet {A} (m1 m2 m1' m2' : SPStMon S A) :
    contraSPSt m1 m2 -> contraSPSt m1' m2' ->
    contraSPSt (joinSPSt m1 m1') (meetSPSt m2 m2').
  Proof.
    exact (Contrapositive_join_meet (spstPT m1) (spstPT m2) (spstPT m1') (spstPT m2')).
  Qed.

  (** It exchanges the angelic and the demonic structure: classical. *)
  Lemma contraSPSt_ret {A} (a : A) :
    contraSPSt (AngelicMonotone.retP a) (DemonicMonotone.retP (S := S) a).
  Proof.
    intros P r. cbn. split.
    - intros [Hp Ha] H. exact (H Ha Hp).
    - intro H. apply NNPP. intro Hn. apply H. intros Ha Hp. apply Hn. exact (conj Hp Ha).
  Qed.

  Lemma contraSPSt_bind {A B} (m1 m2 : SPStMon S A) (k1 k2 : A -> SPStMon S B) :
    contraSPSt m1 m2 -> (forall a, contraSPSt (k1 a) (k2 a)) ->
    contraSPSt (AngelicMonotone.bindP m1 k1) (DemonicMonotone.bindP m2 k2).
  Proof.
    intros Hm Hk P r. cbn. split.
    - intros [a [si [H1 Hk1]]] Hall.
      apply (proj1 (Hm P (a, si)) H1). apply Hall. intros prei H2.
      apply NNPP. intro Hn. apply (proj1 (Hk a (fun s => s = si) r) Hk1).
      refine (proj2_sig (k2 a) _ _ r _ H2). intros s Hs Heq. subst s. exact (Hn Hs).
    - intro Hn. apply NNPP. intro Hne. apply Hn. intros a si Htest.
      apply NNPP. intro H2. apply Hne. exists a, si. split.
      + apply (proj2 (Hm P (a, si))). exact H2.
      + apply (proj2 (Hk a (fun s => s = si) r)). intro H3. exact (Htest _ H3 eq_refl).
  Qed.

  Theorem MonadRelation_contraSPSt :
    @MonadRelation (SPStMon S) (SPStMon S) Monad_SPStMon_angelic Monad_SPStMon_demonic
      (fun A => @contraSPSt A).
  Proof. constructor; [ exact (@contraSPSt_ret) | exact (@contraSPSt_bind) ]. Qed.
End SPMonad.

(* ================================================================= *)
(** ** Galois relations between the two monads                       *)
(* ================================================================= *)

Section GaloisMonads.
  Context {S : Type}.

  Definition GaloisSPWP {A} (m : SPStMon S A) (w : WSt S A) : Prop :=
    forall (P : S -> Prop) (Q : A * S -> Prop),
      (forall r, proj1_sig m P r -> Q r) <-> (forall s, P s -> runStateT w s Q).

  Definition GaloisWPSP {A} (w : WSt S A) (m : SPStMon S A) : Prop :=
    forall (Q : A * S -> Prop) (P : S -> Prop),
      (forall s, runStateT w s Q -> P s) <-> (forall r, Q r -> proj1_sig m P r).

  Lemma GaloisSPWP_pt {A} (m : SPStMon S A) (w : WSt S A) :
    GaloisSPWP m w <-> GaloisPT (spstPT m) (wstPT w).
  Proof. split; intro H; exact H. Qed.

  Lemma GaloisWPSP_pt {A} (w : WSt S A) (m : SPStMon S A) :
    GaloisWPSP w m <-> GaloisPT (wstPT w) (spstPT m).
  Proof. split; intro H; exact H. Qed.

  Lemma GaloisSPWP_equiv {A} (m m' : SPStMon S A) (w w' : WSt S A) :
    m ≈ m' -> @eq1 (WSt S) (Eq1__WSt S) A w w' -> (GaloisSPWP m w <-> GaloisSPWP m' w').
  Proof.
    intros [E E'] Ew. pose proof (proj1 (eq1_WSt_pt w w') Ew) as F. split.
    - exact (GaloisPT_eq (spstPT m) (spstPT m') (wstPT w) (wstPT w')
               (fun P r => conj (E P r) (E' P r)) F).
    - exact (GaloisPT_eq (spstPT m') (spstPT m) (wstPT w') (wstPT w)
               (fun P r => conj (E' P r) (E P r)) (fun Q s => iff_sym (F Q s))).
  Qed.

  Lemma GaloisWPSP_equiv {A} (w w' : WSt S A) (m m' : SPStMon S A) :
    @eq1 (WSt S) (Eq1__WSt S) A w w' -> m ≈ m' -> (GaloisWPSP w m <-> GaloisWPSP w' m').
  Proof.
    intros Ew [E E']. pose proof (proj1 (eq1_WSt_pt w w') Ew) as F. split.
    - exact (GaloisPT_eq (wstPT w) (wstPT w') (spstPT m) (spstPT m')
               F (fun P r => conj (E P r) (E' P r))).
    - exact (GaloisPT_eq (wstPT w') (wstPT w) (spstPT m') (spstPT m)
               (fun Q s => iff_sym (F Q s)) (fun P r => conj (E' P r) (E P r))).
  Qed.

  (** Each side determines the other. *)
  Lemma GaloisSPWP_right_unique {A} (m : SPStMon S A) (w1 w2 : WSt S A) :
    GaloisSPWP m w1 -> GaloisSPWP m w2 -> @eq1 (WSt S) (Eq1__WSt S) A w1 w2.
  Proof.
    intros G1 G2. apply eq1_WSt_pt.
    exact (GaloisPT_right_unique (spstPT m) (wstPT w1) (wstPT w2) G1 G2).
  Qed.

  Lemma GaloisSPWP_left_unique {A} (m1 m2 : SPStMon S A) (w : WSt S A) :
    GaloisSPWP m1 w -> GaloisSPWP m2 w -> m1 ≈ m2.
  Proof.
    intros G1 G2.
    pose proof (GaloisPT_left_unique (spstPT m1) (spstPT m2) (wstPT w) G1 G2) as E.
    split; intros P r; apply E.
  Qed.

  Lemma GaloisWPSP_right_unique {A} (w : WSt S A) (m1 m2 : SPStMon S A) :
    GaloisWPSP w m1 -> GaloisWPSP w m2 -> m1 ≈ m2.
  Proof.
    intros G1 G2.
    pose proof (GaloisPT_right_unique (wstPT w) (spstPT m1) (spstPT m2) G1 G2) as E.
    split; intros P r; apply E.
  Qed.

  Lemma GaloisWPSP_left_unique {A} (w1 w2 : WSt S A) (m : SPStMon S A) :
    GaloisWPSP w1 m -> GaloisWPSP w2 m -> @eq1 (WSt S) (Eq1__WSt S) A w1 w2.
  Proof.
    intros G1 G2. apply eq1_WSt_pt.
    exact (GaloisPT_left_unique (wstPT w1) (wstPT w2) (spstPT m) G1 G2).
  Qed.

  (** Passing to the adjoint reverses implication. *)
  Lemma GaloisSPWP_order {A} (m1 m2 : SPStMon S A) (w1 w2 : WSt S A) :
    GaloisSPWP m1 w1 -> GaloisSPWP m2 w2 -> (impliesSPSt m1 m2 <-> impliesWSt w2 w1).
  Proof.
    exact (GaloisPT_antitone (spstPT m1) (spstPT m2) (wstPT w1) (wstPT w2)).
  Qed.

  Lemma GaloisWPSP_order {A} (w1 w2 : WSt S A) (m1 m2 : SPStMon S A) :
    GaloisWPSP w1 m1 -> GaloisWPSP w2 m2 -> (impliesWSt w1 w2 <-> impliesSPSt m2 m1).
  Proof.
    exact (GaloisPT_antitone (wstPT w1) (wstPT w2) (spstPT m1) (spstPT m2)).
  Qed.

  (** [GaloisSPWP] pairs the angelic structure with [WSt S]. *)
  Lemma GaloisSPWP_ret {A} (a : A) : GaloisSPWP (AngelicMonotone.retP a) (ret a : WSt S A).
  Proof.
    intros P Q. cbn. split.
    - intros H s Hp. exact (H (a, s) (conj Hp eq_refl)).
    - intros H [a' s] [Hp Ha]. cbn in Hp, Ha. subst a'. exact (H s Hp).
  Qed.

  Lemma GaloisSPWP_bind {A B} (m : SPStMon S A) (w : WSt S A)
    (k : A -> SPStMon S B) (k' : A -> WSt S B) :
    GaloisSPWP m w -> (forall a, GaloisSPWP (k a) (k' a)) ->
    GaloisSPWP (AngelicMonotone.bindP m k) (bind w k').
  Proof.
    intros Gm Gk.
    change (GaloisPT (spstPT m) (wstPT w)) in Gm.
    change (forall a, GaloisPT (spstPT (k a)) (wstPT (k' a))) in Gk.
    change (GaloisPT (spstPT (AngelicMonotone.bindP m k)) (wstPT (bind w k'))).
    intros P Q. split.
    - intros H s Hp. apply wstPT_bind. revert s Hp. apply (proj1 (Gm P _)).
      intros [a si] Hm. cbn [fst snd]. refine (proj1 (Gk a (fun s => s = si) Q) _ si eq_refl).
      intros r Hr. apply H. exists a, si. exact (conj Hm Hr).
    - intros H r [a [si [Hm Hr]]].
      refine (proj2 (Gk a (fun s => s = si) Q) _ r Hr). intros s ->.
      refine (proj2 (Gm P (fun x => wstPT (k' (fst x)) Q (snd x))) _ (a, si) Hm).
      intros s Hp. apply wstPT_bind. exact (H s Hp).
  Qed.

  Theorem MonadRelation_GaloisSPWP :
    @MonadRelation (SPStMon S) (WSt S) Monad_SPStMon_angelic (Monad__WSt S)
      (fun A => @GaloisSPWP A).
  Proof. constructor; [ exact (@GaloisSPWP_ret) | exact (@GaloisSPWP_bind) ]. Qed.

  (** [GaloisWPSP] pairs [WSt S] with the demonic structure. *)
  Lemma GaloisWPSP_ret {A} (a : A) :
    GaloisWPSP (ret a : WSt S A) (DemonicMonotone.retP a).
  Proof.
    intros Q P. cbn. split.
    - intros H [a' s] Hq Ha. cbn in Ha. subst a'. exact (H s Hq).
    - intros H s Hq. exact (H (a, s) Hq eq_refl).
  Qed.

  (** The demonic [bind] tests an intermediate state against every
      precondition the continuation accepts; a right adjoint is conjunctive,
      so it accepts their meet. *)
  Lemma GaloisWPSP_bind {A B} (w : WSt S A) (m : SPStMon S A)
    (k' : A -> WSt S B) (k : A -> SPStMon S B) :
    GaloisWPSP w m -> (forall a, GaloisWPSP (k' a) (k a)) ->
    GaloisWPSP (bind w k') (DemonicMonotone.bindP m k).
  Proof.
    intros Gw Gk.
    change (GaloisPT (wstPT w) (spstPT m)) in Gw.
    change (forall a, GaloisPT (wstPT (k' a)) (spstPT (k a))) in Gk.
    change (GaloisPT (wstPT (bind w k')) (spstPT (DemonicMonotone.bindP m k))).
    intros Q P. split.
    - intros H r Hq a si Htest.
      refine (proj1 (Gw (fun x => wstPT (k' (fst x)) Q (snd x)) P) _ (a, si) _).
      + intros s Hs. apply H. apply wstPT_bind. exact Hs.
      + apply (Htest (fun s => wstPT (k' a) Q s)).
        exact (proj1 (Gk a Q (fun s => wstPT (k' a) Q s)) (fun s Hs => Hs) r Hq).
    - intros H s Hw. apply wstPT_bind in Hw. revert s Hw.
      apply (proj2 (Gw (fun x => wstPT (k' (fst x)) Q (snd x)) P)).
      intros [a si] Hk. cbn [fst snd] in Hk.
      refine (proj2 (Gk a Q (fun s => proj1_sig m P (a, s))) _ si Hk).
      intros r Hq.
      refine (getPT_mono (spstPT (k a))
                (fun s => forall i : { prei | proj1_sig (k a) prei r }, proj1_sig i s)
                _ r _ _).
      + intros s Hs. exact (H r Hq a s (fun prei Hprei => Hs (exist _ prei Hprei))).
      + apply (proj2 (GaloisPT_right_conjunctive _ _ (Gk a)
                        { prei | proj1_sig (k a) prei r }
                        (inhabits (exist _ (fun _ => True)
                                     (GaloisPT_right_terminating _ _ (Gk a) r)))
                        (fun i => proj1_sig i) r)).
        intros [prei Hprei]. exact Hprei.
  Qed.

  Theorem MonadRelation_GaloisWPSP :
    @MonadRelation (WSt S) (SPStMon S) (Monad__WSt S) Monad_SPStMon_demonic
      (fun A => @GaloisWPSP A).
  Proof. constructor; [ exact (@GaloisWPSP_ret) | exact (@GaloisWPSP_bind) ]. Qed.

  (** The contrapositives of a pair of one kind form a pair of the other.
      Classical. *)
  Lemma GaloisSPWP_contra {A} (m m' : SPStMon S A) (w w' : WSt S A) :
    GaloisSPWP m w -> contraSPSt m' m -> contraWSt w' w -> GaloisWPSP w' m'.
  Proof.
    intros G Hm Hw.
    exact (GaloisPT_eq (pt_dual (wstPT w)) (wstPT w') (pt_dual (spstPT m)) (spstPT m')
             (fun Q s => iff_sym (Hw Q s)) (fun P r => iff_sym (Hm P r))
             (GaloisPT_dual (spstPT m) (wstPT w) G)).
  Qed.

  Lemma GaloisWPSP_contra {A} (w w' : WSt S A) (m m' : SPStMon S A) :
    GaloisWPSP w m -> contraWSt w' w -> contraSPSt m' m -> GaloisSPWP m' w'.
  Proof.
    intros G Hw Hm.
    exact (GaloisPT_eq (pt_dual (spstPT m)) (spstPT m') (pt_dual (wstPT w)) (wstPT w')
             (fun P r => iff_sym (Hm P r)) (fun Q s => iff_sym (Hw Q s))
             (GaloisPT_dual (wstPT w) (spstPT m) G)).
  Qed.

  (** [GaloisSPWP] and [GaloisWPSP] are the adjointness relations [Ladj] and
      [Radj] of [MonotoneSPSt.v]. *)
  Lemma Ladj_GaloisSPWP {A} (m : SPStMon S A) (w : WSt S A) :
    AngelicMonotone.Ladj m w <-> GaloisSPWP m w.
  Proof. split; intro H; exact H. Qed.

  Lemma Radj_GaloisWPSP {A} (m : SPStMon S A) (w : WSt S A) :
    DemonicMonotone.Radj m w <-> GaloisWPSP w m.
  Proof. split; [ intros H Q P; exact (H P Q) | intros H P Q; exact (H Q P) ]. Qed.

  Definition dualSP {A} (m : SPStMon S A) : SPStMon S A :=
    ptSPSt (pt_dual (spstPT m)).

  Definition dualWP {A} (w : WSt S A) : WSt S A :=
    ptWSt (pt_dual (wstPT w)).

  Lemma contra_dualSP {A} (m : SPStMon S A) : contraSPSt (dualSP m) m.
  Proof. intros P r. reflexivity. Qed.

  Lemma contra_dualWP {A} (w : WSt S A) : contraWSt (dualWP w) w.
  Proof. intros Q s. reflexivity. Qed.

  Theorem Radj_dual_iff_Ladj {A} (m : SPStMon S A) (w : WSt S A) :
    DemonicMonotone.Radj m w <->
    AngelicMonotone.Ladj (dualSP m) (dualWP w).
  Proof.
    split.
    - intro H.
      apply (proj2 (Ladj_GaloisSPWP (dualSP m) (dualWP w))).
      eapply GaloisWPSP_contra.
      + exact (proj1 (Radj_GaloisWPSP m w) H).
      + exact (contra_dualWP w).
      + exact (contra_dualSP m).
    - intro H.
      apply (proj2 (Radj_GaloisWPSP m w)).
      eapply GaloisSPWP_contra.
      + exact (proj1 (Ladj_GaloisSPWP (dualSP m) (dualWP w)) H).
      + exact (contraSPSt_sym _ _ (contra_dualSP m)).
      + exact (contraWSt_sym _ _ (contra_dualWP w)).
  Qed.

  Theorem Ladj_iff_Radj {A} (m1 m2 : SPStMon S A) (w1 w2 : WSt S A) :
    contraSPSt m1 m2 -> contraWSt w1 w2 ->
    AngelicMonotone.Ladj m1 w1 <-> DemonicMonotone.Radj m2 w2.
  Proof.
    intros hS hW.
    split.
    - intro H.
      apply (proj2 (Radj_GaloisWPSP m2 w2)).
      eapply GaloisSPWP_contra.
      + exact (proj1 (Ladj_GaloisSPWP m1 w1) H).
      + exact (contraSPSt_sym _ _ hS).
      + exact (contraWSt_sym _ _ hW).
    - intro H.
      apply (proj2 (Ladj_GaloisSPWP m1 w1)).
      eapply GaloisWPSP_contra.
      + exact (proj1 (Radj_GaloisWPSP m2 w2) H).
      + exact hW.
      + exact hS.
  Qed.

End GaloisMonads.

(* ================================================================= *)
(** ** The flavours inside the broad monads                          *)
(* ================================================================= *)

(** The WP flavours map into [WSt S] by [toWSt], a monad morphism
    ([WPureMonad.v]).  The SP flavours map into [SPStMon S] by their
    readings at a shared precondition: [asSPStMon] and [asDSLPStMon] of
    [SPStBindComparisons.v], and [asDSPStMon] and [asASLPStMon] here.  ASP's
    monad structure is the angelic one and DSLP's the demonic one.  DSP's
    [bind] is the meet of an angelic and a demonic [bind], and ASLP's their
    join ([bindDSPSt_SPStMonotone], [bindASLPSt_SPStMonotone]). *)

Section SPInclusions.
  Context {S : Type}.

  Definition asDSPStMon {A} (m : DSPSt S A) : SPStMon S A := ptSPSt (dspStPT m).
  Definition asASLPStMon {A} (m : ASLPSt S A) : SPStMon S A := ptSPSt (aslpStPT m).

  Lemma asSPStMon_ret {A} (a : A) : asSPStMon (ret a : ASPSt S A) ≈ AngelicMonotone.retP a.
  Proof.
    split; intros P r H.
    - destruct (proj1 (getASPSt_ret S a P r) H) as [s [Hp ->]]. exact (conj Hp eq_refl).
    - destruct r as [a' s]. destruct H as [Hp Ha]. cbn in Hp, Ha. subst a'.
      apply (getASPSt_ret S a P (a, s)). exists s. exact (conj Hp eq_refl).
  Qed.

  Lemma asSPStMon_bind {A B} (m : ASPSt S A) (k : A -> ASPSt S B) :
    asSPStMon (bind m k) ≈ AngelicMonotone.bindP (asSPStMon m) (fun a => asSPStMon (k a)).
  Proof.
    split; intros P r H.
    - exact (proj1 (bindASPSt_angelic m k P r) H).
    - exact (proj2 (bindASPSt_angelic m k P r) H).
  Qed.

  Lemma asDSLPStMon_ret {A} (a : A) :
    asDSLPStMon (ret a : DSLPSt S A) ≈ DemonicMonotone.retP a.
  Proof.
    split; intros P r H.
    - destruct r as [a' s]. intro Ha. cbn in Ha. subst a'.
      exact (proj1 (getDSLPSt_ret S a P (a, s)) H s eq_refl).
    - apply (getDSLPSt_ret S a P r). intros s ->. exact (H eq_refl).
  Qed.

  Lemma asDSLPStMon_bind {A B} (m : DSLPSt S A) (k : A -> DSLPSt S B) :
    asDSLPStMon (bind m k) ≈ DemonicMonotone.bindP (asDSLPStMon m) (fun a => asDSLPStMon (k a)).
  Proof.
    split; intros P r H.
    - exact (proj1 (bindDSLPSt_demonic_formula_spec m k P r) H).
    - exact (proj2 (bindDSLPSt_demonic_formula_spec m k P r) H).
  Qed.

  (** The inclusions reflect the orders and the equivalences. *)
  Lemma ordASPSt_SPSt {A} (m n : ASPSt S A) :
    ordASPSt m n <-> impliesSPSt (asSPStMon m) (asSPStMon n).
  Proof. apply ordASPSt_pt. Qed.

  Lemma ordDSLPSt_SPSt {A} (m n : DSLPSt S A) :
    ordDSLPSt m n <-> impliesSPSt (asDSLPStMon m) (asDSLPStMon n).
  Proof. apply ordDSLPSt_pt. Qed.

  Lemma ordDSPSt_SPSt {A} (m n : DSPSt S A) :
    ordDSPSt m n <-> impliesSPSt (asDSPStMon m) (asDSPStMon n).
  Proof. apply ordDSPSt_pt. Qed.

  Lemma ordASLPSt_SPSt {A} (m n : ASLPSt S A) :
    ordASLPSt m n <-> impliesSPSt (asASLPStMon m) (asASLPStMon n).
  Proof. apply ordASLPSt_pt. Qed.

  Lemma eq1_ASPSt_SPSt {A} (m n : ASPSt S A) : eq1 m n <-> asSPStMon m ≈ asSPStMon n.
  Proof.
    split.
    - intro H. pose proof (proj1 (eq1_ASPSt_pt m n) H) as E. split; intros P r; apply E.
    - intros [E E']. apply eq1_ASPSt_pt. intros P r. exact (conj (E P r) (E' P r)).
  Qed.

  Lemma eq1_DSLPSt_SPSt {A} (m n : DSLPSt S A) : eq1 m n <-> asDSLPStMon m ≈ asDSLPStMon n.
  Proof.
    split.
    - intro H. pose proof (proj1 (eq1_DSLPSt_pt m n) H) as E. split; intros P r; apply E.
    - intros [E E']. apply eq1_DSLPSt_pt. intros P r. exact (conj (E P r) (E' P r)).
  Qed.

  Lemma eq1_DSPSt_SPSt {A} (m n : DSPSt S A) : eq1 m n <-> asDSPStMon m ≈ asDSPStMon n.
  Proof.
    split.
    - intro H. pose proof (proj1 (eq1_DSPSt_pt m n) H) as E. split; intros P r; apply E.
    - intros [E E']. apply eq1_DSPSt_pt. intros P r. exact (conj (E P r) (E' P r)).
  Qed.

  Lemma eq1_ASLPSt_SPSt {A} (m n : ASLPSt S A) : eq1 m n <-> asASLPStMon m ≈ asASLPStMon n.
  Proof.
    split.
    - intro H. pose proof (proj1 (eq1_ASLPSt_pt m n) H) as E. split; intros P r; apply E.
    - intros [E E']. apply eq1_ASLPSt_pt. intros P r. exact (conj (E P r) (E' P r)).
  Qed.
End SPInclusions.

(* ================================================================= *)
(** ** The contrapositive through the parts, at any indices          *)
(* ================================================================= *)

(** A DSP element has an ASP part and a DSLP part, and so has an ASLP
    element ([SP/DSPASLPArr.v]).  Negation exchanges the two parts, so a
    DSP element and an ASLP element are contrapositive exactly when the ASP
    part of the one and the DSLP part of the other are.  The indices are
    arbitrary, so one statement serves every stack of arrow transformers.
    Classical. *)

Section ContraParts.
  Context {X Y : Type}.

  Lemma contra_dsp_aslp_parts (d : DSPArr X Y) (l : ASLPArr X Y) :
    Contrapositive (dspMono d) (aslpMono l)
    <-> Contrapositive (aspMono (aspOfDSP d)) (dslpMono (dslpOfASLP l)).
  Proof.
    assert (Hn : forall P y, ~ getDSLPArr (dslpOfASLP l) (fun x => ~ P x) y
                             <-> getASPArr (aspOfASLP l) P y).
    { intros P y.
      change (~ (~ getASLP l (fun x => ~ ~ P x) y \/ getASLP l (fun _ => False) y)
              <-> getASLP l P y /\ ~ getASLP l (fun _ => False) y).
      rewrite (getASLP_cong l (fun x => ~ ~ P x) P y
                 (fun x => conj (@NNPP (P x)) (fun H Hn => Hn H))).
      split.
      - intro H. split.
        + apply NNPP. intro Hl. exact (H (or_introl Hl)).
        + intro Hb. exact (H (or_intror Hb)).
      - intros [Hl Hb] [H | H]; [ exact (H Hl) | exact (Hb H) ]. }
    split.
    - intros H P y.
      change (getASPArr (aspOfDSP d) P y
              <-> ~ getDSLPArr (dslpOfASLP l) (fun x => ~ P x) y).
      rewrite Hn.
      change (getDSP d (fun _ => True) y /\ ~ getDSP d (fun x => ~ P x) y
              <-> getASLP l P y /\ ~ getASLP l (fun _ => False) y).
      rewrite (H (fun _ => True) y), (H (fun x => ~ P x) y).
      rewrite (getASLP_cong l (fun x => ~ True) (fun _ => False) y
                 (fun _ => conj (fun H : ~ True => H I) (fun H : False => match H with end))).
      rewrite (getASLP_cong l (fun x => ~ ~ P x) P y
                 (fun x => conj (@NNPP (P x)) (fun H Hn => Hn H))).
      split.
      + intros [H1 H2]. split; [ exact (NNPP _ H2) | exact H1 ].
      + intros [H1 H2]. split; [ exact H2 | intro H3; exact (H3 H1) ].
    - intros H P y. change (getDSP d P y <-> ~ getASLP l (fun x => ~ P x) y).
      assert (E : forall Q y, getASPArr (aspOfDSP d) Q y <-> getASPArr (aspOfASLP l) Q y).
      { intros Q y'. rewrite <- Hn. exact (H Q y'). }
      rewrite (dsp_asp_dual d P y), (aslp_asp_dual l (fun x => ~ P x) y), E, E.
      rewrite (getASPArr_ext_iff (aspOfASLP l) (fun x => ~ ~ P x) P y
                 (fun x => conj (@NNPP (P x)) (fun H Hn => Hn H))).
      split.
      + intros [H1 H2] [H3 | H3]; [ exact (H2 H3) | exact (H3 H1) ].
      + intro H1. split.
        * apply NNPP. intro H2. exact (H1 (or_intror H2)).
        * intro H2. exact (H1 (or_introl H2)).
  Qed.
End ContraParts.

(* ================================================================= *)
(** ** The contrapositive between SP flavours, at any indices        *)
(* ================================================================= *)

(** An ASP element and a DSLP element are contrapositive exactly when they
    denote one relation, and so are a DSP element and an ASLP element, at
    any indices.  Classical. *)

Section ContraRelation.
  Context {X Y : Type}.

  Lemma contra_asp_dslp_rel (a : ASPArr X Y) (n : DSLPArr X Y) :
    Contrapositive (aspMono a) (dslpMono n)
    <-> (forall x y, aspRel a x y <-> dslpRel n x y).
  Proof.
    split.
    - intros H x y.
      exact (iff_trans (H (fun z => z = x) y) (iff_sym (dslpRel_probe n x y))).
    - intros H P y. split.
      + intros Ha Hn.
        destruct (proj1 (get_aspRel a P y) Ha) as [x [Hp Hr]].
        exact (proj1 (get_dslpRel n (fun z => ~ P z) y) Hn x (proj1 (H x y) Hr) Hp).
      + intro Hn. refine (proj2 (get_aspRel a P y) _).
        apply NNPP. intro Hex. apply Hn.
        refine (proj2 (get_dslpRel n (fun z => ~ P z) y) _). intros x Hr Hp.
        apply Hex. exists x. exact (conj Hp (proj2 (H x y) Hr)).
  Qed.

  Lemma contra_dsp_aslp_rel (d : DSPArr X Y) (l : ASLPArr X Y) :
    Contrapositive (dspMono d) (aslpMono l)
    <-> (forall x y, dspRel d x y <-> aslpRel l x y).
  Proof.
    assert (Hd : forall P y,
               getDSP d P y
               <-> (exists x, P x /\ dspRel d x y) /\ (forall x, dspRel d x y -> P x))
      by (intros P y; exact (dspRel_spec d P y)).
    assert (Hl : forall P y,
               getASLP l P y
               <-> (exists x, P x /\ aslpRel l x y) \/ (forall x, aslpRel l x y -> P x))
      by (intros P y; exact (aslpRel_spec l P y)).
    split.
    - intros H x y.
      assert (HR : forall P : X -> Prop,
                 ((exists x', P x' /\ dspRel d x' y)
                  /\ (forall x', dspRel d x' y -> P x'))
                 <-> ~ ((exists x', ~ P x' /\ aslpRel l x' y)
                        \/ (forall x', aslpRel l x' y -> ~ P x'))).
      { intro P. etransitivity; [ symmetry; exact (Hd P y) |].
        etransitivity; [ exact (H P y) |].
        split; intros Hn Hx.
        - exact (Hn (proj2 (Hl (fun x' => ~ P x') y) Hx)).
        - exact (Hn (proj1 (Hl (fun x' => ~ P x') y) Hx)). }
      split.
      + intro Hdr.
        assert (Hne : exists x0, aslpRel l x0 y).
        { apply NNPP. intro Hno.
          refine (proj1 (HR (fun _ => True)) _ _).
          - split; [ exists x; exact (conj I Hdr) | intros; exact I ].
          - right. intros x' Hx' _. exact (Hno (ex_intro _ x' Hx')). }
        destruct Hne as [x0 Hx0].
        apply NNPP. intro Hna.
        destruct (proj2 (HR (fun x' => x' <> x))) as [_ Hall].
        * intros [[x' [Hx' Hr']] | Hall'].
          -- apply Hna. assert (Heq : x' = x) by (apply NNPP; exact Hx').
             subst x'. exact Hr'.
          -- apply Hna. assert (Heq : x0 = x) by (apply NNPP; exact (Hall' x0 Hx0)).
             subst x0. exact Hx0.
        * exact (Hall x Hdr eq_refl).
      + intro Ha.
        assert (Hne : exists x0, dspRel d x0 y).
        { destruct (proj2 (HR (fun _ => True))) as [[x0 [_ Hx0]] _].
          - intros [[x' [Hf _]] | Hall]; [ exact (Hf I) | exact (Hall x Ha I) ].
          - exists x0. exact Hx0. }
        destruct Hne as [x0 Hx0].
        apply NNPP. intro Hnd.
        refine (proj1 (HR (fun x' => x' <> x)) _ _).
        * split.
          -- exists x0. split; [ intro Heq; subst x0; exact (Hnd Hx0) | exact Hx0 ].
          -- intros x' Hr' Heq. subst x'. exact (Hnd Hr').
        * left. exists x. split; [ intro Hx; exact (Hx eq_refl) | exact Ha ].
    - intros H P y. split.
      + intros Hg Hn.
        destruct (proj1 (Hd P y) Hg) as [[x [Hp Hr]] Hall].
        destruct (proj1 (Hl (fun x' => ~ P x') y) Hn) as [[x' [Hn' Hr']] | Hall'].
        * exact (Hn' (Hall x' (proj2 (H x' y) Hr'))).
        * exact (Hall' x (proj1 (H x y) Hr) Hp).
      + intro Hn. refine (proj2 (Hd P y) _). split.
        * apply NNPP. intro Hex. apply Hn.
          refine (proj2 (Hl (fun x' => ~ P x') y) _). right. intros x Hr Hp.
          apply Hex. exists x. exact (conj Hp (proj2 (H x y) Hr)).
        * intros x Hr. apply NNPP. intro Hp. apply Hn.
          refine (proj2 (Hl (fun x' => ~ P x') y) _). left.
          exists x. exact (conj Hp (proj1 (H x y) Hr)).
  Qed.
End ContraRelation.

(* ================================================================= *)
(** ** The Galois relations between [Pred] and [WPure]               *)
(* ================================================================= *)

(** Without state an element of ASP or DSLP is determined by the outputs it
    produces, an element of the monad [Pred] ([PredMonad.v]).  The set [p]
    is left adjoint to the WP element [w] when [w] holds of exactly the
    postconditions that contain [p], and right adjoint to it when [w] holds
    of exactly the postconditions that meet [p].  Each is a relation of
    monads, proved once, here.  Neither needs excluded middle. *)

Section GaloisPred.

  Definition GaloisPredWP {A} (p : Pred A) (w : WPure A) : Prop :=
    forall Q : A -> Prop, w Q <-> (forall a, p a -> Q a).

  Definition GaloisWPPred {A} (w : WPure A) (p : Pred A) : Prop :=
    forall Q : A -> Prop, w Q <-> (exists a, p a /\ Q a).

  (** The two adjunctions, with a proposition for the precondition. *)
  Lemma GaloisPredWP_adj {A} (p : Pred A) (w : WPure A) :
    GaloisPredWP p w
    <-> (forall (P : Prop) (Q : A -> Prop), (forall a, P -> p a -> Q a) <-> (P -> w Q)).
  Proof.
    split.
    - intros H P Q. split.
      + intros Hq HP. apply (proj2 (H Q)). intros a Ha. exact (Hq a HP Ha).
      + intros Hw a HP Ha. exact (proj1 (H Q) (Hw HP) a Ha).
    - intros H Q. split.
      + intros Hw a Ha. exact (proj2 (H True Q) (fun _ => Hw) a I Ha).
      + intro Hq. exact (proj1 (H True Q) (fun a _ Ha => Hq a Ha) I).
  Qed.

  Lemma GaloisWPPred_adj {A} (w : WPure A) (p : Pred A) :
    GaloisWPPred w p
    <-> (forall (Q : A -> Prop) (P : Prop), (w Q -> P) <-> (forall a, Q a -> p a -> P)).
  Proof.
    split.
    - intros H Q P. split.
      + intros Hw a Hq Ha. apply Hw. apply (proj2 (H Q)). exists a. exact (conj Ha Hq).
      + intros Hall Hw. destruct (proj1 (H Q) Hw) as [a [Ha Hq]]. exact (Hall a Hq Ha).
    - intros H Q. split.
      + intro Hw.
        exact (proj2 (H Q (exists a, p a /\ Q a))
                 (fun a Hq Ha => ex_intro _ a (conj Ha Hq)) Hw).
      + intros [a [Ha Hq]]. exact (proj1 (H Q (w Q)) (fun Hw => Hw) a Hq Ha).
  Qed.

  Lemma GaloisPredWP_ext {A} (p p' : Pred A) (w : WPure A) :
    (forall a, p a <-> p' a) -> GaloisPredWP p' w -> GaloisPredWP p w.
  Proof.
    intros E H Q. etransitivity; [ exact (H Q) |].
    split; intros Hq a Ha; apply Hq; apply E; exact Ha.
  Qed.

  Lemma GaloisWPPred_ext {A} (w : WPure A) (p p' : Pred A) :
    (forall a, p a <-> p' a) -> GaloisWPPred w p' -> GaloisWPPred w p.
  Proof.
    intros E H Q. etransitivity; [ exact (H Q) |].
    split; intros [a [Ha Hq]]; exists a; (split; [ apply E; exact Ha | exact Hq ]).
  Qed.

  Theorem MonadRelation_GaloisPredWP :
    @MonadRelation Pred WPure Monad_Pred Monad_WPure (fun A => @GaloisPredWP A).
  Proof.
    constructor.
    - intros A a Q. change (Q a <-> (forall a', a' = a -> Q a')). split.
      + intros H a' E. subst a'. exact H.
      + intro H. exact (H a eq_refl).
    - intros A B m n k k' Hm Hk Q.
      change (getWPure n (fun a => getWPure (k' a) Q)
              <-> (forall b, (exists a, m a /\ k a b) -> Q b)).
      etransitivity; [ exact (Hm (fun a => getWPure (k' a) Q)) |].
      split.
      + intros H b [a [Ha Hb]]. exact (proj1 (Hk a Q) (H a Ha) b Hb).
      + intros H a Ha. apply (proj2 (Hk a Q)). intros b Hb.
        exact (H b (ex_intro _ a (conj Ha Hb))).
  Qed.

  Theorem MonadRelation_GaloisWPPred :
    @MonadRelation WPure Pred Monad_WPure Monad_Pred (fun A => @GaloisWPPred A).
  Proof.
    constructor.
    - intros A a Q. change (Q a <-> (exists a', a' = a /\ Q a')). split.
      + intro H. exists a. exact (conj eq_refl H).
      + intros [a' [E H]]. subst a'. exact H.
    - intros A B m n k k' Hm Hk Q.
      change (getWPure m (fun a => getWPure (k a) Q)
              <-> (exists b, (exists a, n a /\ k' a b) /\ Q b)).
      etransitivity; [ exact (Hm (fun a => getWPure (k a) Q)) |].
      split.
      + intros [a [Ha Hq]]. destruct (proj1 (Hk a Q) Hq) as [b [Hb HQ]].
        exists b. exact (conj (ex_intro _ a (conj Ha Hb)) HQ).
      + intros [b [[a [Ha Hb]] HQ]]. exists a. split; [ exact Ha |].
        exact (proj2 (Hk a Q) (ex_intro _ b (conj Hb HQ))).
  Qed.

  (** Any WP flavour, through its inclusion into [WPure]. *)
  Lemma MonadRelation_GaloisPredWP_toWPure (h : WPHealth) :
    @MonadRelation Pred (WPSub h) Monad_Pred (Monad_WPSub h)
      (fun A p w => GaloisPredWP p (toWPure w)).
  Proof.
    refine (@MonadRelation_pullback Pred (WPSub h) Monad_Pred (Monad_WPSub h)
              Pred WPure Monad_Pred Monad_WPure
              (fun A => @GaloisPredWP A)
              (fun A => @eq (Pred A)) (fun A => @eq1 WPure Eq1_WPure A)
              (fun A p => p) (fun A => @toWPure h A)
              _
              (fun A a => eq_refl) (fun A B m k => eq_refl)
              (fun A a => toWPure_ret h a) (fun A B n k => toWPure_bind h n k)
              MonadRelation_GaloisPredWP).
    intros A x x' y y' Ex Ey H Q. subst x'.
    etransitivity; [ exact (Ey Q) | exact (H Q) ].
  Qed.

  Lemma MonadRelation_GaloisWPPred_toWPure (h : WPHealth) :
    @MonadRelation (WPSub h) Pred (Monad_WPSub h) Monad_Pred
      (fun A w p => GaloisWPPred (toWPure w) p).
  Proof.
    refine (@MonadRelation_pullback (WPSub h) Pred (Monad_WPSub h) Monad_Pred
              WPure Pred Monad_WPure Monad_Pred
              (fun A => @GaloisWPPred A)
              (fun A => @eq1 WPure Eq1_WPure A) (fun A => @eq (Pred A))
              (fun A => @toWPure h A) (fun A p => p)
              _
              (fun A a => toWPure_ret h a) (fun A B m k => toWPure_bind h m k)
              (fun A a => eq_refl) (fun A B n k => eq_refl)
              MonadRelation_GaloisWPPred).
    intros A x x' y y' Ex Ey H Q. subst y'.
    etransitivity; [ exact (Ex Q) | exact (H Q) ].
  Qed.
End GaloisPred.

(* ================================================================= *)
(** ** Orders read through monad morphisms                            *)
(* ================================================================= *)

(** The order of a specification monad, read through a monad morphism on
    each side, is a relation of monads between the two sources.  The
    implication edges between the SP flavours are of this kind: the order
    of ASP or of DSLP, read through a part of a DSP or an ASLP element on
    one side and through the identity on the other. *)

Section OrderMorphisms.

  Lemma MonadMorphism_id {W : Type -> Type} {MonadW : Monad W} {Eq1W : Eq1 W}
    {EqW : @Eq1Equivalence W MonadW Eq1W} :
    @MonadMorphism W W MonadW MonadW Eq1W Eq1W (fun A x => x).
  Proof.
    constructor.
    - intros A x y H. exact H.
    - intros A a. destruct (EqW A) as [Hr _ _]. apply Hr.
    - intros A B x k. destruct (EqW B) as [Hr _ _]. apply Hr.
  Qed.

  Theorem MonadRelation_order_morphisms {M N W : Type -> Type}
    {MonadM : Monad M} {MonadN : Monad N} {MonadW : Monad W}
    {Eq1M : Eq1 M} {Eq1N : Eq1 N} {Eq1W : Eq1 W} {EqW : @Eq1Equivalence W MonadW Eq1W}
    (le : forall A, relation (W A)) (f : forall A, M A -> W A) (g : forall A, N A -> W A) :
    @OrderedMonad W MonadW Eq1W le ->
    @MonadMorphism M W MonadM MonadW Eq1M Eq1W f ->
    @MonadMorphism N W MonadN MonadW Eq1N Eq1W g ->
    @MonadRelation M N MonadM MonadN (fun A m n => le A (f A m) (g A n)).
  Proof.
    intros HO Hf Hg.
    refine (@MonadRelation_pullback M N MonadM MonadN W W MonadW MonadW le
              (fun A => @eq1 W Eq1W A) (fun A => @eq1 W Eq1W A) f g _
              (fun A a => mm_ret Hf a) (fun A B m k => mm_bind Hf m k)
              (fun A a => mm_ret Hg a) (fun A B n k => mm_bind Hg n k)
              (MonadRelation_OrderedMonad le HO)).
    intros A x x' y y' Ex Ey H.
    destruct (@om_preorder W MonadW Eq1W le HO A) as [_ Ht].
    destruct (EqW A) as [_ Hs _].
    exact (Ht _ _ _ (@om_eq1 W MonadW Eq1W le HO A x x' Ex)
              (Ht _ _ _ H (@om_eq1 W MonadW Eq1W le HO A y' y (Hs _ _ Ey)))).
  Qed.
End OrderMorphisms.


(* ================================================================= *)
(** ** The edges between the flavours                                *)
(* ================================================================= *)

(** The instances between the flavours' own monads.  Each is written out
    for its pair of flavours, with the relation of the broad monads applied
    to the two inclusions. *)

Section Flavours.
  Context {S : Type}.

  (* --------------------------------------------------------------- *)
  (** *** Implication between the WP flavours                         *)
  (* --------------------------------------------------------------- *)

  (** Every flavour's [ret] and [bind] are [WSt S]'s, so implication in
      [WSt S] relates any two flavours as monads. *)
  Lemma MonadRelation_implies_toWSt (h1 h2 : WPHealth) :
    @MonadRelation (WPSubSt h1 S) (WPSubSt h2 S) (Monad_WPSubSt h1 S) (Monad_WPSubSt h2 S)
      (fun A w1 w2 => impliesWSt (toWSt w1) (toWSt w2)).
  Proof.
    refine (@MonadRelation_pullback (WPSubSt h1 S) (WPSubSt h2 S)
              (Monad_WPSubSt h1 S) (Monad_WPSubSt h2 S)
              (WSt S) (WSt S) (Monad__WSt S) (Monad__WSt S)
              (fun A => @impliesWSt S A)
              (fun A => @eq1 (WSt S) (Eq1__WSt S) A) (fun A => @eq1 (WSt S) (Eq1__WSt S) A)
              (fun A => @toWSt h1 S A) (fun A => @toWSt h2 S A)
              _
              (fun A a => toWSt_ret h1 S a) (fun A B m k => toWSt_bind h1 S m k)
              (fun A a => toWSt_ret h2 S a) (fun A B n k => toWSt_bind h2 S n k)
              MonadRelation_impliesWSt).
    intros A x x' y y' Ex Ey H Q s Hx.
    apply (proj2 (Ey s Q)). apply (H Q s). exact (proj1 (Ex s Q) Hx).
  Qed.

  (** The four implications of the taxonomy between WP flavours, each with
      its converse. *)
  Theorem MonadRelation_dwp_implies_dwlp :
    @MonadRelation (DWPSt S) (DWLPSt S) (Monad_DWPSt S) (Monad_DWLPSt S)
      (fun A d l => impliesWSt (toWSt d) (toWSt l)).
  Proof. exact (MonadRelation_implies_toWSt dwp_health dwlp_health). Qed.

  Theorem MonadRelation_dwlp_implies_dwp :
    @MonadRelation (DWLPSt S) (DWPSt S) (Monad_DWLPSt S) (Monad_DWPSt S)
      (fun A l d => impliesWSt (toWSt l) (toWSt d)).
  Proof. exact (MonadRelation_implies_toWSt dwlp_health dwp_health). Qed.

  Theorem MonadRelation_dwp_implies_awp :
    @MonadRelation (DWPSt S) (AWPSt S) (Monad_DWPSt S) (Monad_AWPSt S)
      (fun A d a => impliesWSt (toWSt d) (toWSt a)).
  Proof. exact (MonadRelation_implies_toWSt dwp_health awp_health). Qed.

  Theorem MonadRelation_awp_implies_dwp :
    @MonadRelation (AWPSt S) (DWPSt S) (Monad_AWPSt S) (Monad_DWPSt S)
      (fun A a d => impliesWSt (toWSt a) (toWSt d)).
  Proof. exact (MonadRelation_implies_toWSt awp_health dwp_health). Qed.

  Theorem MonadRelation_awp_implies_awlp :
    @MonadRelation (AWPSt S) (AWLPSt S) (Monad_AWPSt S) (Monad_AWLPSt S)
      (fun A a l => impliesWSt (toWSt a) (toWSt l)).
  Proof. exact (MonadRelation_implies_toWSt awp_health awlp_health). Qed.

  Theorem MonadRelation_awlp_implies_awp :
    @MonadRelation (AWLPSt S) (AWPSt S) (Monad_AWLPSt S) (Monad_AWPSt S)
      (fun A l a => impliesWSt (toWSt l) (toWSt a)).
  Proof. exact (MonadRelation_implies_toWSt awlp_health awp_health). Qed.

  Theorem MonadRelation_dwlp_implies_awlp :
    @MonadRelation (DWLPSt S) (AWLPSt S) (Monad_DWLPSt S) (Monad_AWLPSt S)
      (fun A l l' => impliesWSt (toWSt l) (toWSt l')).
  Proof. exact (MonadRelation_implies_toWSt dwlp_health awlp_health). Qed.

  Theorem MonadRelation_awlp_implies_dwlp :
    @MonadRelation (AWLPSt S) (DWLPSt S) (Monad_AWLPSt S) (Monad_DWLPSt S)
      (fun A l l' => impliesWSt (toWSt l) (toWSt l')).
  Proof. exact (MonadRelation_implies_toWSt awlp_health dwlp_health). Qed.

  (* --------------------------------------------------------------- *)
  (** *** Implication between the SP flavours                         *)
  (* --------------------------------------------------------------- *)

  (** DSP and ASLP are compared with the other flavours through their parts
      ([SP/DSPASLPArr.v]).  A DSP element is the meet of
      its two parts, and an ASLP element the join of its two.  Classical. *)
  Lemma dsp_meet_parts {A} (d : DSPSt S A) :
    asDSPStMon d ≈ meetSPSt (asSPStMon (aspOfDSP d)) (asDSLPStMon (dslpOfDSP d)).
  Proof.
    split; intros P r H.
    - exact (proj1 (dsp_split d (fun p => P (snd p)) r) H).
    - exact (proj2 (dsp_split d (fun p => P (snd p)) r) H).
  Qed.

  Lemma aslp_join_parts {A} (l : ASLPSt S A) :
    asASLPStMon l ≈ joinSPSt (asSPStMon (aspOfASLP l)) (asDSLPStMon (dslpOfASLP l)).
  Proof.
    split; intros P r H.
    - exact (proj1 (aslp_split l (fun p => P (snd p)) r) H).
    - exact (proj2 (aslp_split l (fun p => P (snd p)) r) H).
  Qed.

  (** Between two elements of one flavour, implication in [SPStMon S] is the
      pointwise order of the flavour's own carrier. *)
  Lemma impliesSPSt_asp {A} (m m' : ASPSt S A) :
    impliesSPSt (asSPStMon m) (asSPStMon m')
    <-> (forall P r, getASPArr m P r -> getASPArr m' P r).
  Proof. exact (iff_sym (ordASPSt_get S m m')). Qed.

  Lemma impliesSPSt_dslp {A} (n n' : DSLPSt S A) :
    impliesSPSt (asDSLPStMon n) (asDSLPStMon n')
    <-> (forall P r, getDSLPArr n P r -> getDSLPArr n' P r).
  Proof. exact (iff_sym (ordDSLPSt_get S n n')). Qed.

  (** The four implications of the taxonomy between SP flavours, each with
      its converse.  An ASP-kind edge compares ASP parts and a DSLP-kind edge
      DSLP parts: it is the order of [ASPSt S] or of [DSLPSt S], read through
      a part, a monad morphism ([aspOfDSP_St_morphism] &c.), on one side and
      through the identity on the other ([MonadRelation_order_morphisms]).
      Classical. *)

  Theorem MonadRelation_dsp_implies_asp :
    @MonadRelation (DSPSt S) (ASPSt S) (Monad_DSPSt S) (Monad_ASPSt S)
      (fun A d a => impliesSPSt (asSPStMon (aspOfDSP d)) (asSPStMon a)).
  Proof.
    refine (MonadRelation_iff
              (fun A (d : DSPSt S A) (a : ASPSt S A) => ordASPSt (aspOfDSP d) a) _
              (fun A d a => ordASPSt_SPSt (aspOfDSP d) a) _).
    exact (MonadRelation_order_morphisms (@ordASPSt S)
             (fun A => @aspOfDSP (unit * S) (A * S)) (fun A a => a)
             (OrderedMonad_ASPSt S) (aspOfDSP_St_morphism S) MonadMorphism_id).
  Qed.

  Theorem MonadRelation_asp_implies_dsp :
    @MonadRelation (ASPSt S) (DSPSt S) (Monad_ASPSt S) (Monad_DSPSt S)
      (fun A a d => impliesSPSt (asSPStMon a) (asSPStMon (aspOfDSP d))).
  Proof.
    refine (MonadRelation_iff
              (fun A (a : ASPSt S A) (d : DSPSt S A) => ordASPSt a (aspOfDSP d)) _
              (fun A a d => ordASPSt_SPSt a (aspOfDSP d)) _).
    exact (MonadRelation_order_morphisms (@ordASPSt S)
             (fun A a => a) (fun A => @aspOfDSP (unit * S) (A * S))
             (OrderedMonad_ASPSt S) MonadMorphism_id (aspOfDSP_St_morphism S)).
  Qed.

  Theorem MonadRelation_dsp_implies_dslp :
    @MonadRelation (DSPSt S) (DSLPSt S) (Monad_DSPSt S) (Monad_DSLPSt S)
      (fun A d n => impliesSPSt (asDSLPStMon (dslpOfDSP d)) (asDSLPStMon n)).
  Proof.
    refine (MonadRelation_iff
              (fun A (d : DSPSt S A) (n : DSLPSt S A) => ordDSLPSt (dslpOfDSP d) n) _
              (fun A d n => ordDSLPSt_SPSt (dslpOfDSP d) n) _).
    exact (MonadRelation_order_morphisms (@ordDSLPSt S)
             (fun A => @dslpOfDSP (unit * S) (A * S)) (fun A n => n)
             (OrderedMonad_DSLPSt S) (dslpOfDSP_St_morphism S) MonadMorphism_id).
  Qed.

  Theorem MonadRelation_dslp_implies_dsp :
    @MonadRelation (DSLPSt S) (DSPSt S) (Monad_DSLPSt S) (Monad_DSPSt S)
      (fun A n d => impliesSPSt (asDSLPStMon n) (asDSLPStMon (dslpOfDSP d))).
  Proof.
    refine (MonadRelation_iff
              (fun A (n : DSLPSt S A) (d : DSPSt S A) => ordDSLPSt n (dslpOfDSP d)) _
              (fun A n d => ordDSLPSt_SPSt n (dslpOfDSP d)) _).
    exact (MonadRelation_order_morphisms (@ordDSLPSt S)
             (fun A n => n) (fun A => @dslpOfDSP (unit * S) (A * S))
             (OrderedMonad_DSLPSt S) MonadMorphism_id (dslpOfDSP_St_morphism S)).
  Qed.

  Theorem MonadRelation_asp_implies_aslp :
    @MonadRelation (ASPSt S) (ASLPSt S) (Monad_ASPSt S) (Monad_ASLPSt S)
      (fun A a l => impliesSPSt (asSPStMon a) (asSPStMon (aspOfASLP l))).
  Proof.
    refine (MonadRelation_iff
              (fun A (a : ASPSt S A) (l : ASLPSt S A) => ordASPSt a (aspOfASLP l)) _
              (fun A a l => ordASPSt_SPSt a (aspOfASLP l)) _).
    exact (MonadRelation_order_morphisms (@ordASPSt S)
             (fun A a => a) (fun A => @aspOfASLP (unit * S) (A * S))
             (OrderedMonad_ASPSt S) MonadMorphism_id (aspOfASLP_St_morphism S)).
  Qed.

  Theorem MonadRelation_aslp_implies_asp :
    @MonadRelation (ASLPSt S) (ASPSt S) (Monad_ASLPSt S) (Monad_ASPSt S)
      (fun A l a => impliesSPSt (asSPStMon (aspOfASLP l)) (asSPStMon a)).
  Proof.
    refine (MonadRelation_iff
              (fun A (l : ASLPSt S A) (a : ASPSt S A) => ordASPSt (aspOfASLP l) a) _
              (fun A l a => ordASPSt_SPSt (aspOfASLP l) a) _).
    exact (MonadRelation_order_morphisms (@ordASPSt S)
             (fun A => @aspOfASLP (unit * S) (A * S)) (fun A a => a)
             (OrderedMonad_ASPSt S) (aspOfASLP_St_morphism S) MonadMorphism_id).
  Qed.

  Theorem MonadRelation_dslp_implies_aslp :
    @MonadRelation (DSLPSt S) (ASLPSt S) (Monad_DSLPSt S) (Monad_ASLPSt S)
      (fun A n l => impliesSPSt (asDSLPStMon n) (asDSLPStMon (dslpOfASLP l))).
  Proof.
    refine (MonadRelation_iff
              (fun A (n : DSLPSt S A) (l : ASLPSt S A) => ordDSLPSt n (dslpOfASLP l)) _
              (fun A n l => ordDSLPSt_SPSt n (dslpOfASLP l)) _).
    exact (MonadRelation_order_morphisms (@ordDSLPSt S)
             (fun A n => n) (fun A => @dslpOfASLP (unit * S) (A * S))
             (OrderedMonad_DSLPSt S) MonadMorphism_id (dslpOfASLP_St_morphism S)).
  Qed.

  Theorem MonadRelation_aslp_implies_dslp :
    @MonadRelation (ASLPSt S) (DSLPSt S) (Monad_ASLPSt S) (Monad_DSLPSt S)
      (fun A l n => impliesSPSt (asDSLPStMon (dslpOfASLP l)) (asDSLPStMon n)).
  Proof.
    refine (MonadRelation_iff
              (fun A (l : ASLPSt S A) (n : DSLPSt S A) => ordDSLPSt (dslpOfASLP l) n) _
              (fun A l n => ordDSLPSt_SPSt (dslpOfASLP l) n) _).
    exact (MonadRelation_order_morphisms (@ordDSLPSt S)
             (fun A => @dslpOfASLP (unit * S) (A * S)) (fun A n => n)
             (OrderedMonad_DSLPSt S) (dslpOfASLP_St_morphism S) MonadMorphism_id).
  Qed.

  (** The same eight instances one transformer further, between the
      flavours' state-and-exception monads: the order of [ASPStExc S] or of
      [DSLPStExc S], read through a part at the state-and-exception indices
      ([aspOfDSP_StExc_morphism] &c.).  Each relation is the pointwise
      order of an ASP or a DSLP carrier, which [ordASPStExc_get] and
      [ordDSLPStExc_get] read at a shared precondition on the start state.
      Classical. *)
  Theorem MonadRelation_dsp_implies_asp_exc :
    @MonadRelation (DSPStExc S) (ASPStExc S) (Monad_DSPStExc S) (Monad_ASPStExc S)
      (fun A d a => ordASPStExc (aspOfDSP d) a).
  Proof.
    exact (MonadRelation_order_morphisms (@ordASPStExc S)
             (fun A => @aspOfDSP (unit * S) (option (A * S))) (fun A a => a)
             (OrderedMonad_ASPStExc S) (aspOfDSP_StExc_morphism S) MonadMorphism_id).
  Qed.

  Theorem MonadRelation_asp_implies_dsp_exc :
    @MonadRelation (ASPStExc S) (DSPStExc S) (Monad_ASPStExc S) (Monad_DSPStExc S)
      (fun A a d => ordASPStExc a (aspOfDSP d)).
  Proof.
    exact (MonadRelation_order_morphisms (@ordASPStExc S)
             (fun A a => a) (fun A => @aspOfDSP (unit * S) (option (A * S)))
             (OrderedMonad_ASPStExc S) MonadMorphism_id (aspOfDSP_StExc_morphism S)).
  Qed.

  Theorem MonadRelation_dsp_implies_dslp_exc :
    @MonadRelation (DSPStExc S) (DSLPStExc S) (Monad_DSPStExc S) (Monad_DSLPStExc S)
      (fun A d n => ordDSLPStExc (dslpOfDSP d) n).
  Proof.
    exact (MonadRelation_order_morphisms (@ordDSLPStExc S)
             (fun A => @dslpOfDSP (unit * S) (option (A * S))) (fun A n => n)
             (OrderedMonad_DSLPStExc S) (dslpOfDSP_StExc_morphism S) MonadMorphism_id).
  Qed.

  Theorem MonadRelation_dslp_implies_dsp_exc :
    @MonadRelation (DSLPStExc S) (DSPStExc S) (Monad_DSLPStExc S) (Monad_DSPStExc S)
      (fun A n d => ordDSLPStExc n (dslpOfDSP d)).
  Proof.
    exact (MonadRelation_order_morphisms (@ordDSLPStExc S)
             (fun A n => n) (fun A => @dslpOfDSP (unit * S) (option (A * S)))
             (OrderedMonad_DSLPStExc S) MonadMorphism_id (dslpOfDSP_StExc_morphism S)).
  Qed.

  Theorem MonadRelation_asp_implies_aslp_exc :
    @MonadRelation (ASPStExc S) (ASLPStExc S) (Monad_ASPStExc S) (Monad_ASLPStExc S)
      (fun A a l => ordASPStExc a (aspOfASLP l)).
  Proof.
    exact (MonadRelation_order_morphisms (@ordASPStExc S)
             (fun A a => a) (fun A => @aspOfASLP (unit * S) (option (A * S)))
             (OrderedMonad_ASPStExc S) MonadMorphism_id (aspOfASLP_StExc_morphism S)).
  Qed.

  Theorem MonadRelation_aslp_implies_asp_exc :
    @MonadRelation (ASLPStExc S) (ASPStExc S) (Monad_ASLPStExc S) (Monad_ASPStExc S)
      (fun A l a => ordASPStExc (aspOfASLP l) a).
  Proof.
    exact (MonadRelation_order_morphisms (@ordASPStExc S)
             (fun A => @aspOfASLP (unit * S) (option (A * S))) (fun A a => a)
             (OrderedMonad_ASPStExc S) (aspOfASLP_StExc_morphism S) MonadMorphism_id).
  Qed.

  Theorem MonadRelation_dslp_implies_aslp_exc :
    @MonadRelation (DSLPStExc S) (ASLPStExc S) (Monad_DSLPStExc S) (Monad_ASLPStExc S)
      (fun A n l => ordDSLPStExc n (dslpOfASLP l)).
  Proof.
    exact (MonadRelation_order_morphisms (@ordDSLPStExc S)
             (fun A n => n) (fun A => @dslpOfASLP (unit * S) (option (A * S)))
             (OrderedMonad_DSLPStExc S) MonadMorphism_id (dslpOfASLP_StExc_morphism S)).
  Qed.

  Theorem MonadRelation_aslp_implies_dslp_exc :
    @MonadRelation (ASLPStExc S) (DSLPStExc S) (Monad_ASLPStExc S) (Monad_DSLPStExc S)
      (fun A l n => ordDSLPStExc (dslpOfASLP l) n).
  Proof.
    exact (MonadRelation_order_morphisms (@ordDSLPStExc S)
             (fun A => @dslpOfASLP (unit * S) (option (A * S))) (fun A n => n)
             (OrderedMonad_DSLPStExc S) (dslpOfASLP_StExc_morphism S) MonadMorphism_id).
  Qed.

  (** In the four directions of the taxonomy an instance entails the
      implication between the elements themselves.  Classical. *)
  Lemma dsp_implies_asp_part {A} (d : DSPSt S A) (a : ASPSt S A) :
    impliesSPSt (asSPStMon (aspOfDSP d)) (asSPStMon a) ->
    impliesSPSt (asDSPStMon d) (asSPStMon a).
  Proof. intros H P r Hd. exact (H P r (proj1 (proj1 (dsp_meet_parts d) P r Hd))). Qed.

  Lemma dsp_implies_dslp_part {A} (d : DSPSt S A) (n : DSLPSt S A) :
    impliesSPSt (asDSLPStMon (dslpOfDSP d)) (asDSLPStMon n) ->
    impliesSPSt (asDSPStMon d) (asDSLPStMon n).
  Proof. intros H P r Hd. exact (H P r (proj2 (proj1 (dsp_meet_parts d) P r Hd))). Qed.

  Lemma asp_implies_aslp_part {A} (a : ASPSt S A) (l : ASLPSt S A) :
    impliesSPSt (asSPStMon a) (asSPStMon (aspOfASLP l)) ->
    impliesSPSt (asSPStMon a) (asASLPStMon l).
  Proof.
    intros H P r Ha. exact (proj2 (aslp_join_parts l) P r (or_introl (H P r Ha))).
  Qed.

  Lemma dslp_implies_aslp_part {A} (n : DSLPSt S A) (l : ASLPSt S A) :
    impliesSPSt (asDSLPStMon n) (asDSLPStMon (dslpOfASLP l)) ->
    impliesSPSt (asDSLPStMon n) (asASLPStMon l).
  Proof.
    intros H P r Hn. exact (proj2 (aslp_join_parts l) P r (or_intror (H P r Hn))).
  Qed.

  (* --------------------------------------------------------------- *)
  (** *** Contrapositive                                              *)
  (* --------------------------------------------------------------- *)

  (** For a pair of flavours X - Y, with elements [x] and [y]:

        [_one]   [x Q] exactly when not [y (not Q)]
        [_two]   [y Q] exactly when not [x (not Q)]

      Classical throughout. *)

  (** Between any two WP flavours the contrapositive is a relation of
      monads. *)
  Lemma MonadRelation_contra_toWSt (h1 h2 : WPHealth) :
    @MonadRelation (WPSubSt h1 S) (WPSubSt h2 S) (Monad_WPSubSt h1 S) (Monad_WPSubSt h2 S)
      (fun A w1 w2 => contraWSt (toWSt w1) (toWSt w2)).
  Proof.
    refine (@MonadRelation_pullback (WPSubSt h1 S) (WPSubSt h2 S)
              (Monad_WPSubSt h1 S) (Monad_WPSubSt h2 S)
              (WSt S) (WSt S) (Monad__WSt S) (Monad__WSt S)
              (fun A => @contraWSt S A)
              (fun A => @eq1 (WSt S) (Eq1__WSt S) A) (fun A => @eq1 (WSt S) (Eq1__WSt S) A)
              (fun A => @toWSt h1 S A) (fun A => @toWSt h2 S A)
              (fun A x x' y y' Ex Ey => proj2 (contraWSt_eq1 x x' y y' Ex Ey))
              (fun A a => toWSt_ret h1 S a) (fun A B m k => toWSt_bind h1 S m k)
              (fun A a => toWSt_ret h2 S a) (fun A B n k => toWSt_bind h2 S n k)
              MonadRelation_contraWSt).
  Qed.

  Theorem MonadRelation_contra_awp_dwlp_one :
    @MonadRelation (AWPSt S) (DWLPSt S) (Monad_AWPSt S) (Monad_DWLPSt S)
      (fun A a l => contraWSt (toWSt a) (toWSt l)).
  Proof. exact (MonadRelation_contra_toWSt awp_health dwlp_health). Qed.

  Theorem MonadRelation_contra_awp_dwlp_two :
    @MonadRelation (AWPSt S) (DWLPSt S) (Monad_AWPSt S) (Monad_DWLPSt S)
      (fun A a l => contraWSt (toWSt l) (toWSt a)).
  Proof. exact (MonadRelation_flip _ (MonadRelation_contra_toWSt dwlp_health awp_health)). Qed.

  Theorem MonadRelation_contra_dwp_awlp_one :
    @MonadRelation (DWPSt S) (AWLPSt S) (Monad_DWPSt S) (Monad_AWLPSt S)
      (fun A d l => contraWSt (toWSt d) (toWSt l)).
  Proof. exact (MonadRelation_contra_toWSt dwp_health awlp_health). Qed.

  Theorem MonadRelation_contra_dwp_awlp_two :
    @MonadRelation (DWPSt S) (AWLPSt S) (Monad_DWPSt S) (Monad_AWLPSt S)
      (fun A d l => contraWSt (toWSt l) (toWSt d)).
  Proof. exact (MonadRelation_flip _ (MonadRelation_contra_toWSt awlp_health dwp_health)). Qed.

  (** Between SP flavours a flavour's monad fixes the input [unit], and its
      precondition is on the start state. *)
  Lemma unit_input_pre (P : unit * S -> Prop) p : P p <-> P (tt, snd p).
  Proof. destruct p as [[] s]. reflexivity. Qed.

  Lemma contra_unit_input {T : Type} (f g : (unit * S -> Prop) -> T -> Prop) :
    (forall P Q r, (forall p, P p <-> Q p) -> (f P r <-> f Q r)) ->
    (forall P Q r, (forall p, P p <-> Q p) -> (g P r <-> g Q r)) ->
    ((forall (P : S -> Prop) r,
         f (fun p => P (snd p)) r <-> ~ g (fun p => ~ P (snd p)) r)
     <-> (forall (P : unit * S -> Prop) r, f P r <-> ~ g (fun p => ~ P p) r)).
  Proof.
    intros Hf Hg. split.
    - intros H P r.
      etransitivity;
        [ exact (Hf P (fun p => P (tt, snd p)) r (unit_input_pre P)) |].
      etransitivity; [ exact (H (fun s => P (tt, s)) r) |].
      apply not_iff_compat.
      exact (Hg (fun p => ~ P (tt, snd p)) (fun p => ~ P p) r
               (fun p => not_iff_compat (iff_sym (unit_input_pre P p)))).
    - intros H P r. exact (H (fun p => P (snd p)) r).
  Qed.

  (** ASP - DSLP: [contraSPSt] relates the angelic and the demonic structure
      of [SPStMon S] ([MonadRelation_contraSPSt]), and the inclusions carry
      the [ret] and [bind] of ASP to the angelic ones and those of DSLP to
      the demonic ones ([asSPStMon_bind], [asDSLPStMon_bind]). *)
  Theorem MonadRelation_contra_asp_dslp_one :
    @MonadRelation (ASPSt S) (DSLPSt S) (Monad_ASPSt S) (Monad_DSLPSt S)
      (fun A m n => contraSPSt (asSPStMon m) (asDSLPStMon n)).
  Proof.
    exact (@MonadRelation_pullback (ASPSt S) (DSLPSt S) (Monad_ASPSt S) (Monad_DSLPSt S)
             (SPStMon S) (SPStMon S) Monad_SPStMon_angelic Monad_SPStMon_demonic
             (fun A => @contraSPSt S A)
             (fun A x y => x ≈ y) (fun A x y => x ≈ y)
             (fun A => @asSPStMon S A) (fun A => @asDSLPStMon S A)
             (fun A x x' y y' Ex Ey => proj2 (contraSPSt_equiv x x' y y' Ex Ey))
             (fun A a => asSPStMon_ret a) (fun A B m k => asSPStMon_bind m k)
             (fun A a => asDSLPStMon_ret a) (fun A B n k => asDSLPStMon_bind n k)
             MonadRelation_contraSPSt).
  Qed.

  Theorem MonadRelation_contra_asp_dslp_two :
    @MonadRelation (ASPSt S) (DSLPSt S) (Monad_ASPSt S) (Monad_DSLPSt S)
      (fun A m n => contraSPSt (asDSLPStMon n) (asSPStMon m)).
  Proof.
    exact (MonadRelation_iff _ _
             (fun A m n => conj (contraSPSt_sym (asSPStMon m) (asDSLPStMon n))
                                (contraSPSt_sym (asDSLPStMon n) (asSPStMon m)))
             MonadRelation_contra_asp_dslp_one).
  Qed.

  (** DSP - ASLP: negation exchanges the parts ([contra_dsp_aslp_parts]), so
      the instance is the ASP - DSLP one, read through the ASP part of the
      DSP element and the DSLP part of the ASLP element. *)
  Lemma contraSPSt_dsp_aslp_parts {A} (m : DSPSt S A) (n : ASLPSt S A) :
    contraSPSt (asDSPStMon m) (asASLPStMon n)
    <-> contraSPSt (asSPStMon (aspOfDSP m)) (asDSLPStMon (dslpOfASLP n)).
  Proof.
    etransitivity;
      [ exact (contra_unit_input (getDSP m) (getASLP n) (getDSP_cong m) (getASLP_cong n)) |].
    etransitivity; [ exact (contra_dsp_aslp_parts m n) |].
    symmetry.
    exact (contra_unit_input (getASPArr (aspOfDSP m)) (getDSLPArr (dslpOfASLP n))
             (getASPArr_ext_iff (aspOfDSP m)) (getDSLPArr_ext_iff (dslpOfASLP n))).
  Qed.

  Theorem MonadRelation_contra_dsp_aslp_one :
    @MonadRelation (DSPSt S) (ASLPSt S) (Monad_DSPSt S) (Monad_ASLPSt S)
      (fun A m n => contraSPSt (asDSPStMon m) (asASLPStMon n)).
  Proof.
    refine (MonadRelation_iff
              (fun A (m : DSPSt S A) (n : ASLPSt S A) =>
                 contraSPSt (asSPStMon (aspOfDSP m)) (asDSLPStMon (dslpOfASLP n))) _
              (fun A m n => iff_sym (contraSPSt_dsp_aslp_parts m n)) _).
    refine (@MonadRelation_pullback (DSPSt S) (ASLPSt S) (Monad_DSPSt S) (Monad_ASLPSt S)
              (ASPSt S) (DSLPSt S) (Monad_ASPSt S) (Monad_DSLPSt S)
              (fun A m n => contraSPSt (asSPStMon m) (asDSLPStMon n))
              (fun A => @eq1 (ASPSt S) (Eq1_ASPSt S) A)
              (fun A => @eq1 (DSLPSt S) (Eq1_DSLPSt S) A)
              (fun A => @aspOfDSP (unit * S) (A * S)) (fun A => @dslpOfASLP (unit * S) (A * S))
              _
              (fun A a => mm_ret (aspOfDSP_St_morphism S) a)
              (fun A B m k => mm_bind (aspOfDSP_St_morphism S) m k)
              (fun A a => mm_ret (dslpOfASLP_St_morphism S) a)
              (fun A B n k => mm_bind (dslpOfASLP_St_morphism S) n k)
              MonadRelation_contra_asp_dslp_one).
    intros A x x' y y' Ex Ey.
    exact (proj2 (contraSPSt_equiv _ _ _ _ (proj1 (eq1_ASPSt_SPSt x x') Ex)
                                          (proj1 (eq1_DSLPSt_SPSt y y') Ey))).
  Qed.

  Theorem MonadRelation_contra_dsp_aslp_two :
    @MonadRelation (DSPSt S) (ASLPSt S) (Monad_DSPSt S) (Monad_ASLPSt S)
      (fun A m n => contraSPSt (asASLPStMon n) (asDSPStMon m)).
  Proof.
    exact (MonadRelation_iff _ _
             (fun A m n => conj (contraSPSt_sym (asDSPStMon m) (asASLPStMon n))
                                (contraSPSt_sym (asASLPStMon n) (asDSPStMon m)))
             MonadRelation_contra_dsp_aslp_one).
  Qed.

  (** The same four instances one transformer further, between the
      flavours' state-and-exception monads.  The precondition is on the
      start state and the result is in [option (A * S)].  ASP - DSLP follows
      from the [ret] and [bind] of the two monads, and DSP - ASLP is read
      through the parts again. *)
  Theorem MonadRelation_contra_asp_dslp_exc_one :
    @MonadRelation (ASPStExc S) (DSLPStExc S) (Monad_ASPStExc S) (Monad_DSLPStExc S)
      (fun A m n => forall (P : S -> Prop) r,
         getASPStExc m P r <-> ~ getDSLPStExc n (fun s => ~ P s) r).
  Proof.
    constructor.
    - intros A a P r.
      rewrite (getASPStExc_ret S a P r), (getDSLPStExc_ret S a (fun s => ~ P s) r).
      split.
      + intros [s [Hp E]] H. exact (H s E Hp).
      + intro H. apply NNPP. intro Hn. apply H. intros s E Hp.
        exact (Hn (ex_intro _ s (conj Hp E))).
    - intros A B m n k k' Hm Hk P r.
      change (getASPStExc (bindASPStExc m k) P r
              <-> ~ getDSLPStExc (bindDSLPStExc n k') (fun s => ~ P s) r).
      rewrite (getASPStExc_bind_formula S m k P r),
              (getDSLPStExc_bind_formula S n k' (fun s => ~ P s) r).
      assert (E : forall a,
                 getDSLPStExc (k' a) (fun s' => getDSLPStExc n (fun s => ~ P s) (Some (a, s'))) r
                 <-> getDSLPStExc (k' a) (fun s' => ~ getASPStExc m P (Some (a, s'))) r).
      { intro a. apply getDSLPStExc_cong. intro s'. rewrite (Hm P (Some (a, s'))).
        split; [ intros H1 H2; exact (H2 H1) | exact (NNPP _) ]. }
      split.
      + intros [[a Ha] | [-> Hnone]] [H1 H2].
        * exact (proj1 (Hk a _ r) Ha (proj1 (E a) (H1 a))).
        * exact (proj1 (Hm P None) Hnone (H2 eq_refl)).
      + intro H. apply NNPP. intro Hno. apply H. split.
        * intro a. apply (proj2 (E a)). apply NNPP. intro Hd. apply Hno. left.
          exists a. exact (proj2 (Hk a _ r) Hd).
        * intros ->. apply NNPP. intro Hd. apply Hno. right.
          exact (conj eq_refl (proj2 (Hm P None) Hd)).
  Qed.

  Theorem MonadRelation_contra_asp_dslp_exc_two :
    @MonadRelation (ASPStExc S) (DSLPStExc S) (Monad_ASPStExc S) (Monad_DSLPStExc S)
      (fun A m n => forall (P : S -> Prop) r,
         getDSLPStExc n P r <-> ~ getASPStExc m (fun s => ~ P s) r).
  Proof.
    refine (MonadRelation_iff _ _ _ MonadRelation_contra_asp_dslp_exc_one).
    intros A m n.
    pose proof (contra_unit_input (getASPArr m) (getDSLPArr n)
                  (getASPArr_ext_iff m) (getDSLPArr_ext_iff n)) as E1.
    pose proof (contra_unit_input (getDSLPArr n) (getASPArr m)
                  (getDSLPArr_ext_iff n) (getASPArr_ext_iff m)) as E2.
    split; intro H.
    - apply (proj2 E2). apply (Contrapositive_sym (aspMono m) (dslpMono n)).
      exact (proj1 E1 H).
    - apply (proj2 E1). apply (Contrapositive_sym (dslpMono n) (aspMono m)).
      exact (proj1 E2 H).
  Qed.

  Theorem MonadRelation_contra_dsp_aslp_exc_one :
    @MonadRelation (DSPStExc S) (ASLPStExc S) (Monad_DSPStExc S) (Monad_ASLPStExc S)
      (fun A m n => forall (P : S -> Prop) r,
         getDSPStExc m P r <-> ~ getASLPStExc n (fun s => ~ P s) r).
  Proof.
    refine (MonadRelation_iff
              (fun A (m : DSPStExc S A) (n : ASLPStExc S A) =>
                 forall (P : S -> Prop) r,
                   getASPStExc (aspOfDSP m) P r
                   <-> ~ getDSLPStExc (dslpOfASLP n) (fun s => ~ P s) r) _ _ _).
    - intros A m n.
      etransitivity;
        [ exact (contra_unit_input (getASPArr (aspOfDSP m)) (getDSLPArr (dslpOfASLP n))
                   (getASPArr_ext_iff (aspOfDSP m)) (getDSLPArr_ext_iff (dslpOfASLP n))) |].
      etransitivity; [ symmetry; exact (contra_dsp_aslp_parts m n) |].
      symmetry.
      exact (contra_unit_input (getDSP m) (getASLP n) (getDSP_cong m) (getASLP_cong n)).
    - refine (@MonadRelation_pullback (DSPStExc S) (ASLPStExc S)
                (Monad_DSPStExc S) (Monad_ASLPStExc S)
                (ASPStExc S) (DSLPStExc S) (Monad_ASPStExc S) (Monad_DSLPStExc S)
                (fun A m n => forall (P : S -> Prop) r,
                   getASPStExc m P r <-> ~ getDSLPStExc n (fun s => ~ P s) r)
                (fun A => @eq1 (ASPStExc S) (Eq1_ASPStExc S) A)
                (fun A => @eq1 (DSLPStExc S) (Eq1_DSLPStExc S) A)
                (fun A => @aspOfDSP (unit * S) (option (A * S)))
                (fun A => @dslpOfASLP (unit * S) (option (A * S)))
                _
                (fun A a => mm_ret (aspOfDSP_StExc_morphism S) a)
                (fun A B m k => mm_bind (aspOfDSP_StExc_morphism S) m k)
                (fun A a => mm_ret (dslpOfASLP_StExc_morphism S) a)
                (fun A B n k => mm_bind (dslpOfASLP_StExc_morphism S) n k)
                MonadRelation_contra_asp_dslp_exc_one).
      intros A x x' y y' Ex Ey H P r.
      exact (iff_trans (Ex _ r) (iff_trans (H P r) (not_iff_compat (iff_sym (Ey _ r))))).
  Qed.

  Theorem MonadRelation_contra_dsp_aslp_exc_two :
    @MonadRelation (DSPStExc S) (ASLPStExc S) (Monad_DSPStExc S) (Monad_ASLPStExc S)
      (fun A m n => forall (P : S -> Prop) r,
         getASLPStExc n P r <-> ~ getDSPStExc m (fun s => ~ P s) r).
  Proof.
    refine (MonadRelation_iff _ _ _ MonadRelation_contra_dsp_aslp_exc_one).
    intros A m n.
    pose proof (contra_unit_input (getDSP m) (getASLP n) (getDSP_cong m) (getASLP_cong n)) as E1.
    pose proof (contra_unit_input (getASLP n) (getDSP m) (getASLP_cong n) (getDSP_cong m)) as E2.
    split; intro H.
    - apply (proj2 E2). apply (Contrapositive_sym (dspMono m) (aslpMono n)).
      exact (proj1 E1 H).
    - apply (proj2 E1). apply (Contrapositive_sym (aslpMono n) (dspMono m)).
      exact (proj1 E2 H).
  Qed.

  (* --------------------------------------------------------------- *)
  (** *** Galois                                                      *)
  (* --------------------------------------------------------------- *)

  (** An ASP element is left adjoint to a WP element exactly when, from
      each start state, the WP element holds of the postconditions that
      contain the results the ASP element relates to that state.  A DSLP
      element is right adjoint to a WP element exactly when the WP element
      holds of the postconditions that meet those results.  The result type
      is arbitrary, so each statement serves with and without exceptions.
      Neither needs excluded middle. *)
  Lemma galois_asp_rel {Y} (m : ASPArr (unit * S) Y) (w : S -> (Y -> Prop) -> Prop) :
    (forall (P : S -> Prop) (Q : Y -> Prop),
        (forall y, getASPArr m (fun p => P (snd p)) y -> Q y) <-> (forall s, P s -> w s Q))
    <-> (forall s Q, w s Q <-> (forall y, aspRel m (tt, s) y -> Q y)).
  Proof.
    assert (Hpt : forall s y, getASPArr m (fun p => snd p = s) y <-> aspRel m (tt, s) y).
    { intros s y.
      refine (getASPArr_ext_iff m (fun p => snd p = s) (fun x => x = (tt, s)) y _).
      intros [[] s']. split; [ intro E; exact (f_equal (pair tt) E)
                             | intro E; exact (f_equal snd E) ]. }
    split.
    - intros H s Q. split.
      + intros Hw y Hr.
        refine (proj2 (H (fun s' => s' = s) Q) _ y (proj2 (Hpt s y) Hr)).
        intros s' E. subst s'. exact Hw.
      + intro Hq. refine (proj1 (H (fun s' => s' = s) Q) _ s eq_refl).
        intros y Hy. exact (Hq y (proj1 (Hpt s y) Hy)).
    - intros H P Q. split.
      + intros Hq s Hp. apply (proj2 (H s Q)). intros y Hr. apply Hq.
        refine (proj2 (get_aspRel m (fun p => P (snd p)) y) _).
        exists (tt, s). exact (conj Hp Hr).
      + intros Hw y Hy.
        destruct (proj1 (get_aspRel m (fun p => P (snd p)) y) Hy) as [[[] s] [Hp Hr]].
        exact (proj1 (H s Q) (Hw s Hp) y Hr).
  Qed.

  Lemma galois_dslp_rel {Y} (w : S -> (Y -> Prop) -> Prop) (n : DSLPArr (unit * S) Y) :
    (forall (Q : Y -> Prop) (P : S -> Prop),
        (forall s, w s Q -> P s) <-> (forall y, Q y -> getDSLPArr n (fun p => P (snd p)) y))
    <-> (forall s Q, w s Q <-> (exists y, dslpRel n (tt, s) y /\ Q y)).
  Proof.
    split.
    - intros H s Q. split.
      + revert s.
        refine (proj2 (H Q (fun s => exists y, dslpRel n (tt, s) y /\ Q y)) _).
        intros y Hq.
        refine (proj2 (get_dslpRel n
                         (fun p => exists y0, dslpRel n (tt, snd p) y0 /\ Q y0) y) _).
        intros [[] s] Hr. exists y. exact (conj Hr Hq).
      + intros [y [Hr Hq]].
        exact (proj1 (get_dslpRel n (fun p => w (snd p) Q) y)
                 (proj1 (H Q (fun s' => w s' Q)) (fun _ Hw => Hw) y Hq) (tt, s) Hr).
    - intros H Q P. split.
      + intros Hw y Hq.
        refine (proj2 (get_dslpRel n (fun p => P (snd p)) y) _). intros [[] s] Hr.
        apply Hw. apply (proj2 (H s Q)). exists y. exact (conj Hr Hq).
      + intros Hn s Hw. destruct (proj1 (H s Q) Hw) as [y [Hr Hq]].
        exact (proj1 (get_dslpRel n (fun p => P (snd p)) y) (Hn y Hq) (tt, s) Hr).
  Qed.

  (** [GaloisSPWP] relates the angelic structure of [SPStMon S] to [WSt S],
      and [GaloisWPSP] relates [WSt S] to the demonic structure
      ([MonadRelation_GaloisSPWP], [MonadRelation_GaloisWPSP]).  The
      inclusions carry the [ret] and [bind] of ASP to the angelic ones, those
      of DSLP to the demonic ones, and those of a WP flavour to the ones of
      [WSt S]. *)
  Theorem MonadRelation_galois_asp_dwlp :
    @MonadRelation (ASPSt S) (DWLPSt S) (Monad_ASPSt S) (Monad_DWLPSt S)
      (fun A m w => GaloisSPWP (asSPStMon m) (toWSt w)).
  Proof.
    exact (@MonadRelation_pullback (ASPSt S) (DWLPSt S) (Monad_ASPSt S) (Monad_DWLPSt S)
             (SPStMon S) (WSt S) Monad_SPStMon_angelic (Monad__WSt S)
             (fun A => @GaloisSPWP S A)
             (fun A x y => x ≈ y) (fun A => @eq1 (WSt S) (Eq1__WSt S) A)
             (fun A => @asSPStMon S A) (fun A => @toWSt dwlp_health S A)
             (fun A x x' y y' Ex Ey => proj2 (GaloisSPWP_equiv x x' y y' Ex Ey))
             (fun A a => asSPStMon_ret a) (fun A B m k => asSPStMon_bind m k)
             (fun A a => toWSt_ret dwlp_health S a)
             (fun A B n k => toWSt_bind dwlp_health S n k)
             MonadRelation_GaloisSPWP).
  Qed.

  Theorem MonadRelation_galois_awp_dslp :
    @MonadRelation (AWPSt S) (DSLPSt S) (Monad_AWPSt S) (Monad_DSLPSt S)
      (fun A a n => GaloisWPSP (toWSt a) (asDSLPStMon n)).
  Proof.
    exact (@MonadRelation_pullback (AWPSt S) (DSLPSt S) (Monad_AWPSt S) (Monad_DSLPSt S)
             (WSt S) (SPStMon S) (Monad__WSt S) Monad_SPStMon_demonic
             (fun A => @GaloisWPSP S A)
             (fun A => @eq1 (WSt S) (Eq1__WSt S) A) (fun A x y => x ≈ y)
             (fun A => @toWSt awp_health S A) (fun A => @asDSLPStMon S A)
             (fun A x x' y y' Ex Ey => proj2 (GaloisWPSP_equiv x x' y y' Ex Ey))
             (fun A a => toWSt_ret awp_health S a)
             (fun A B m k => toWSt_bind awp_health S m k)
             (fun A a => asDSLPStMon_ret a) (fun A B n k => asDSLPStMon_bind n k)
             MonadRelation_GaloisWPSP).
  Qed.

  (** The same two instances one transformer further.  The WP side is
      [stateT S (optionT DWLP)], or [stateT S (optionT AWP)], with
      postconditions on [option (A * S)].  Each follows from the [ret] and
      [bind] of the two monads: an exception of the first computation is
      passed on, and a normal outcome is handed to the continuation. *)
  Theorem MonadRelation_galois_asp_dwlp_exc :
    @MonadRelation (ASPStExc S) (stateT S (optionT DWLP))
      (Monad_ASPStExc S) (@Monad_stateT S _ (@Monad_optionT _ Monad_DWLP))
      (fun A m w => forall (P : S -> Prop) (Q : option (A * S) -> Prop),
         (forall r, getASPStExc m P r -> Q r)
         <-> (forall s, P s -> toWPure (unOptionT (runStateT w s)) Q)).
  Proof.
    constructor.
    - intros A a P Q. cbn. split.
      + intros H s Hp. apply H. apply (proj2 (getASPStExc_ret S a P (Some (a, s)))).
        exists s. exact (conj Hp eq_refl).
      + intros H r Hr. destruct (proj1 (getASPStExc_ret S a P r) Hr) as [s [Hp ->]].
        exact (H s Hp).
    - intros A B m w k k' Gm Gk P Q.
      assert (Hw : forall s, toWPure (unOptionT (runStateT (bind w k') s)) Q
                   <-> toWPure (unOptionT (runStateT w s))
                         (fun o => match o with
                                   | None => Q None
                                   | Some (a, s') => toWPure (unOptionT (runStateT (k' a) s')) Q
                                   end)).
      { intro s. cbn. split; apply getWPSub_mono; intros [[a s'] |] H; exact H. }
      change ((forall r, getASPStExc (bindASPStExc m k) P r -> Q r)
              <-> (forall s, P s -> toWPure (unOptionT (runStateT (bind w k') s)) Q)).
      split.
      + intros H s Hp. apply (proj2 (Hw s)). revert s Hp.
        apply (proj1 (Gm P _)). intros [[a s'] |] Hm.
        * revert s' Hm.
          apply (proj1 (Gk a (fun s' => getASPStExc m P (Some (a, s'))) Q)).
          intros r Hr. apply H. apply (proj2 (getASPStExc_bind_formula S m k P r)).
          left. exists a. exact Hr.
        * apply H. apply (proj2 (getASPStExc_bind_formula S m k P None)).
          right. exact (conj eq_refl Hm).
      + intros H r Hr.
        assert (Hm : forall o, getASPStExc m P o
                       -> match o with
                          | None => Q None
                          | Some (a, s') => toWPure (unOptionT (runStateT (k' a) s')) Q
                          end).
        { apply (proj2 (Gm P _)). intros s Hp. exact (proj1 (Hw s) (H s Hp)). }
        destruct (proj1 (getASPStExc_bind_formula S m k P r) Hr) as [[a Ha] | [-> Hn]].
        * refine (proj2 (Gk a (fun s' => getASPStExc m P (Some (a, s'))) Q) _ r Ha).
          intros s' Hs'. exact (Hm (Some (a, s')) Hs').
        * exact (Hm None Hn).
  Qed.

  Theorem MonadRelation_galois_awp_dslp_exc :
    @MonadRelation (stateT S (optionT AWP)) (DSLPStExc S)
      (@Monad_stateT S _ (@Monad_optionT _ Monad_AWP)) (Monad_DSLPStExc S)
      (fun A a n => forall (Q : option (A * S) -> Prop) (P : S -> Prop),
         (forall s, toWPure (unOptionT (runStateT a s)) Q -> P s)
         <-> (forall r, Q r -> getDSLPStExc n P r)).
  Proof.
    constructor.
    - intros A a Q P. cbn. split.
      + intros H r Hq. apply (proj2 (getDSLPStExc_ret S a P r)). intros s ->. exact (H s Hq).
      + intros H s Hq. exact (proj1 (getDSLPStExc_ret S a P (Some (a, s))) (H _ Hq) s eq_refl).
    - intros A B w n k' k Gw Gk Q P.
      assert (Hw : forall s, toWPure (unOptionT (runStateT (bind w k') s)) Q
                   <-> toWPure (unOptionT (runStateT w s))
                         (fun o => match o with
                                   | None => Q None
                                   | Some (a, s') => toWPure (unOptionT (runStateT (k' a) s')) Q
                                   end)).
      { intro s. cbn. split; apply getWPSub_mono; intros [[a s'] |] H; exact H. }
      change ((forall s, toWPure (unOptionT (runStateT (bind w k') s)) Q -> P s)
              <-> (forall r, Q r -> getDSLPStExc (bindDSLPStExc n k) P r)).
      split.
      + intros H.
        assert (Hn : forall o, match o with
                               | None => Q None
                               | Some (a, s') => toWPure (unOptionT (runStateT (k' a) s')) Q
                               end -> getDSLPStExc n P o).
        { apply (proj1 (Gw _ P)). intros s Hs. exact (H s (proj2 (Hw s) Hs)). }
        intros r Hq. apply (proj2 (getDSLPStExc_bind_formula S n k P r)). split.
        * intro a. revert r Hq.
          apply (proj1 (Gk a Q (fun s' => getDSLPStExc n P (Some (a, s'))))).
          intros s' Hs'. exact (Hn (Some (a, s')) Hs').
        * intros ->. exact (Hn None Hq).
      + intros H s Hs. apply (proj1 (Hw s)) in Hs. revert s Hs.
        apply (proj2 (Gw _ P)). intros [[a s'] |] Ho.
        * revert s' Ho.
          apply (proj2 (Gk a Q (fun s' => getDSLPStExc n P (Some (a, s'))))).
          intros r Hq. exact (proj1 (proj1 (getDSLPStExc_bind_formula S n k P r) (H r Hq)) a).
        * exact (proj2 (proj1 (getDSLPStExc_bind_formula S n k P None) (H None Ho)) eq_refl).
  Qed.

  (* --------------------------------------------------------------- *)
  (** *** Partners                                                    *)
  (* --------------------------------------------------------------- *)

  (** In a contrapositive or Galois instance every element of either flavour
      has a partner in the other.  Partners are unique: that is
      [contraWSt_functional], [GaloisSPWP_right_unique] &c., and the
      inclusions reflect [eq1] ([eq1_toWSt], [eq1_ASPSt_SPSt] &c.). *)

  (** Classical: the contrapositive exchanges conjunctive and disjunctive
      only classically. *)
  Lemma contra_awp_in_dwlp {A} (a : AWPSt S A) :
    exists l : DWLPSt S A, contraWSt (toWSt a) (toWSt l).
  Proof.
    exists (arrDWLPSt (dualASPArr (awpStArr a))).
    apply contraWSt_sym. intros Q s. reflexivity.
  Qed.

  Lemma contra_dwlp_in_awp {A} (l : DWLPSt S A) :
    exists a : AWPSt S A, contraWSt (toWSt a) (toWSt l).
  Proof. exists (arrAWPSt (dualDSLPArr (dwlpStArr l))). intros Q s. reflexivity. Qed.

  Lemma contra_dwp_in_awlp {A} (d : DWPSt S A) :
    exists l : AWLPSt S A, contraWSt (toWSt d) (toWSt l).
  Proof.
    exists (arrAWLPSt (dualDSPArr (dwpStArr d))).
    apply contraWSt_sym. intros Q s. reflexivity.
  Qed.

  Lemma contra_awlp_in_dwp {A} (l : AWLPSt S A) :
    exists d : DWPSt S A, contraWSt (toWSt d) (toWSt l).
  Proof. exists (arrDWPSt (dualASLPArr (awlpStArr l))). intros Q s. reflexivity. Qed.

  Lemma contra_asp_in_dslp {A} (m : ASPSt S A) :
    exists n : DSLPSt S A, contraSPSt (asSPStMon m) (asDSLPStMon n).
  Proof.
    exists (arrDSLPSt (dualASPArr (aspStArr m))).
    apply contraSPSt_sym. intros P r. reflexivity.
  Qed.

  Lemma contra_dslp_in_asp {A} (n : DSLPSt S A) :
    exists m : ASPSt S A, contraSPSt (asSPStMon m) (asDSLPStMon n).
  Proof. exists (arrASPSt (dualDSLPArr (dslpStArr n))). intros P r. reflexivity. Qed.

  Lemma contra_dsp_in_aslp {A} (m : DSPSt S A) :
    exists n : ASLPSt S A, contraSPSt (asDSPStMon m) (asASLPStMon n).
  Proof.
    exists (arrASLPSt (dualDSPArr (dspStArr m))).
    apply contraSPSt_sym. intros P r. reflexivity.
  Qed.

  Lemma contra_aslp_in_dsp {A} (n : ASLPSt S A) :
    exists m : DSPSt S A, contraSPSt (asDSPStMon m) (asASLPStMon n).
  Proof. exists (arrDSPSt (dualASLPArr (aslpStArr n))). intros P r. reflexivity. Qed.

  (** Every ASP element has a right adjoint in DWLP, and every DWLP element a
      left adjoint in ASP; likewise AWP and DSLP. *)
  Lemma galois_asp_in_dwlp {A} (m : ASPSt S A) :
    exists w : DWLPSt S A, GaloisSPWP (asSPStMon m) (toWSt w).
  Proof.
    destruct (galois_ASPArr_in_DSLPArr (aspStArr m)) as [g G].
    exists (arrDWLPSt g). exact G.
  Qed.

  Lemma galois_dwlp_in_asp {A} (w : DWLPSt S A) :
    exists m : ASPSt S A, GaloisSPWP (asSPStMon m) (toWSt w).
  Proof.
    destruct (galois_DSLPArr_in_ASPArr (dwlpStArr w)) as [f G].
    exists (arrASPSt f). exact G.
  Qed.

  Lemma galois_awp_in_dslp {A} (a : AWPSt S A) :
    exists n : DSLPSt S A, GaloisWPSP (toWSt a) (asDSLPStMon n).
  Proof.
    destruct (galois_ASPArr_in_DSLPArr (awpStArr a)) as [g G].
    exists (arrDSLPSt g). exact G.
  Qed.

  Lemma galois_dslp_in_awp {A} (n : DSLPSt S A) :
    exists a : AWPSt S A, GaloisWPSP (toWSt a) (asDSLPStMon n).
  Proof.
    destruct (galois_DSLPArr_in_ASPArr (dslpStArr n)) as [f G].
    exists (arrAWPSt f). exact G.
  Qed.

    (** The carrier conditions the nuclei of [MonotoneSPSt.v] are stated
      against are exactly membership in the named monads. *)
  Lemma asp_disj_strict {A} (m : ASPSt S A) :
    AngelicMonotone.sp_disj_strict (asSPStMon m).
  Proof.
    intros I pre r. exact (getASPArr_exists m (fun i p => pre i (snd p)) r).
  Qed.

  Lemma dslp_conj_term {A} (n : DSLPSt S A) :
    DemonicMonotone.sp_conj_term (asDSLPStMon n).
  Proof.
    intros I pre r. exact (getDSLPArr_forall n (fun i p => pre i (snd p)) r).
  Qed.

  Lemma dwlp_conj_term {A} (w : DWLPSt S A) :
    AngelicMonotone.wp_conj_term (toWSt w).
  Proof.
    intros s I post.
    destruct (proj2_sig (runStateT w s)) as [hm [ht hc]].
    destruct (classic (inhabited I)) as [hI | hI].
    - exact (hc I hI post).
    - split.
      + intros _ i. exact (match hI (inhabits i) with end).
      + intros _. revert ht.
        apply (wpure_mono_ext _ (fun _ => True) (fun r => forall i, post i r) hm).
        intro r. split;
          [ intros _ i; exact (match hI (inhabits i) with end) | intros _; constructor ].
  Qed.

  Lemma awp_disj_strict {A} (a : AWPSt S A) :
    DemonicMonotone.wp_disj_strict (toWSt a).
  Proof.
    intros s I post.
    destruct (proj2_sig (runStateT a s)) as [hm [hs hd]].
    destruct (classic (inhabited I)) as [hI | hI].
    - exact (hd I hI post).
    - split.
      + intro h. exfalso. apply hs. revert h.
        apply (wpure_mono_ext _ (fun r => exists i, post i r) (fun _ => False) hm).
        intro r. split;
          [ intros [i _]; exact (match hI (inhabits i) with end) | intros [] ].
      + intros [i _]. exact (match hI (inhabits i) with end).
  Qed.

  Lemma sp_disj_strict_arr {A} (sp : SPStMon S A)
    (hsp : AngelicMonotone.sp_disj_strict sp) :
    sp_monotone (proj1_sig sp) /\ sp_strict (proj1_sig sp)
    /\ sp_disjunctive (proj1_sig sp).
  Proof.
    split; [ exact (fun P Q H b h => proj2_sig sp P Q b H h) | split ].
    - intros r h.
      destruct (proj1 (hsp Empty_set (fun _ _ => False) r)
                  (proj2_sig sp (fun _ => False)
                     (fun _ => exists _ : Empty_set, False) r
                     (fun _ hf => match hf with end) h)) as [[] _].
    - intros J _ q r. exact (hsp J q r).
  Qed.

  Lemma sp_disj_strict_is_asp {A} (sp : SPStMon S A) :
    AngelicMonotone.sp_disj_strict sp ->
    exists m : ASPSt S A, forall P r, getASPSt m P r <-> proj1_sig sp P r.
  Proof.
    intro hsp.
    exists (arrASPSt (exist _ (proj1_sig sp) (sp_disj_strict_arr sp hsp))).
    intros P r. reflexivity.
  Qed.

  Lemma sp_conj_term_arr {A} (sp : SPStMon S A)
    (hsp : DemonicMonotone.sp_conj_term sp) :
    sp_monotone (proj1_sig sp) /\ sp_terminating (proj1_sig sp)
    /\ sp_conjunctive (proj1_sig sp).
  Proof.
    split; [ exact (fun P Q H b h => proj2_sig sp P Q b H h) | split ].
    - intro r.
      exact (proj2_sig sp _ (fun _ => True) r (fun _ _ => Logic.I)
               (proj2 (hsp Empty_set (fun _ _ => False) r)
                  (fun i : Empty_set => match i with end))).
    - intros J _ q r. exact (hsp J q r).
  Qed.

  Lemma sp_conj_term_is_dslp {A} (sp : SPStMon S A) :
    DemonicMonotone.sp_conj_term sp ->
    exists n : DSLPSt S A, forall P r, getDSLPSt n P r <-> proj1_sig sp P r.
  Proof.
    intro hsp.
    exists (arrDSLPSt (exist _ (proj1_sig sp) (sp_conj_term_arr sp hsp))).
    intros P r. reflexivity.
  Qed.

  Lemma wp_conj_term_health {A} (w : WSt S A)
    (hw : AngelicMonotone.wp_conj_term w) s :
    dwlp_health (A * S)%type (getWPure (runStateT w s)).
  Proof.
    split; [ exact (proj2_sig (runStateT w s)) | split ].
    - apply (wpure_mono_ext _ (fun r => forall i : Empty_set, (fun _ (_ : (A * S)%type) => True) i r)
               (fun _ => True) (proj2_sig (runStateT w s))).
      + intro r. split; [ intros _; constructor | intros _ [] ].
      + apply (hw s Empty_set (fun _ _ => True)). intros [].
    - intros J _ q. exact (hw s J q).
  Qed.

  Lemma wp_conj_term_is_dwlp {A} (w : WSt S A) :
    AngelicMonotone.wp_conj_term w ->
    exists v : DWLPSt S A,
      forall s Q, getWPure (runStateT (toWSt v) s) Q <-> getWPure (runStateT w s) Q.
  Proof.
    intro hw.
    exists (mkStateT (fun s => exist _ (getWPure (runStateT w s))
                              (wp_conj_term_health w hw s))).
    intros s Q. reflexivity.
  Qed.

  Lemma wp_disj_strict_health {A} (w : WSt S A)
    (hw : DemonicMonotone.wp_disj_strict w) s :
    awp_health (A * S)%type (getWPure (runStateT w s)).
  Proof.
    split; [ exact (proj2_sig (runStateT w s)) | split ].
    - intro h.
      assert (h' : getWPure (runStateT w s) (fun _ => exists _ : Empty_set, False)).
      { revert h. apply getWPure_mono. intros r hf. destruct hf. }
      destruct (proj1 (hw s Empty_set (fun _ _ => False)) h') as [[] _].
    - intros J _ q. exact (hw s J q).
  Qed.

  Lemma wp_disj_strict_is_awp {A} (w : WSt S A) :
    DemonicMonotone.wp_disj_strict w ->
    exists a : AWPSt S A,
      forall s Q, getWPure (runStateT (toWSt a) s) Q <-> getWPure (runStateT w s) Q.
  Proof.
    intro hw.
    exists (mkStateT (fun s => exist _ (getWPure (runStateT w s))
                              (wp_disj_strict_health w hw s))).
    intros s Q. reflexivity.
  Qed.
  
  (** A Galois relation carries the order of one flavour to that of the
      other. *)
  Lemma galois_asp_dwlp_order {A} (m m' : ASPSt S A) (w w' : DWLPSt S A) :
    GaloisSPWP (asSPStMon m) (toWSt w) -> GaloisSPWP (asSPStMon m') (toWSt w') ->
    (ordASPSt m m' <-> ordDWLPSt w w').
  Proof.
    intros G G'. rewrite ordASPSt_SPSt.
    etransitivity; [ exact (GaloisSPWP_order _ _ _ _ G G') |].
    exact (impliesWSt_ordWSt (toWSt w') (toWSt w)).
  Qed.

  Lemma galois_awp_dslp_order {A} (a a' : AWPSt S A) (n n' : DSLPSt S A) :
    GaloisWPSP (toWSt a) (asDSLPStMon n) -> GaloisWPSP (toWSt a') (asDSLPStMon n') ->
    (ordAWPSt a a' <-> ordDSLPSt n n').
  Proof.
    intros G G'. rewrite ordDSLPSt_SPSt.
    etransitivity; [ symmetry; exact (impliesWSt_ordWSt (toWSt a') (toWSt a)) |].
    exact (GaloisWPSP_order _ _ _ _ G' G).
  Qed.
End Flavours.

(* ================================================================= *)
(** ** Without state: implication                                     *)
(* ================================================================= *)

(** The edges ASLP ⇒ ASP and DSLP ⇒ DSP, with DSP and ASLP compared
    through their ASP or DSLP part as in [Flavours]: the order of ASP or of
    DSLP, read through the part on one side and through the identity on
    the other ([MonadRelation_order_morphisms]).  Between the elements
    themselves, implication holds of any two elements without state: at
    input [unit] an ASLP or DSLP element holds whenever the precondition
    holds of [tt], and an ASP or DSP element only then. *)

Section PureImplications.

  Theorem MonadRelation_asp_implies_aslp_pure :
    @MonadRelation ASP ASLP Monad_ASP Monad_ASLP
      (fun A a l => ordASP a (aspOfASLP l)).
  Proof.
    exact (MonadRelation_order_morphisms (@ordASP) (fun A a => a) (fun A => @aspOfASLP unit A)
             OrderedMonad_ASP MonadMorphism_id aspOfASLP_monad_morphism).
  Qed.

  Theorem MonadRelation_dsp_implies_dslp_pure :
    @MonadRelation DSP DSLP Monad_DSP Monad_DSLP
      (fun A d n => ordDSLP (dslpOfDSP d) n).
  Proof.
    exact (MonadRelation_order_morphisms (@ordDSLP) (fun A => @dslpOfDSP unit A) (fun A n => n)
             OrderedMonad_DSLP dslpOfDSP_monad_morphism MonadMorphism_id).
  Qed.

  Lemma asp_implies_aslp_any_pure {A} (a : ASP A) (l : ASLP A) P b :
    getASPArr a P b -> getASLP l P b.
  Proof.
    intro Ha.
    assert (Hp : P tt).
    { assert (Ht : ASPMonad.getASP a (P tt) b).
      { refine (proj1 (getASPArr_ext_iff a P (fun _ => P tt) b _) Ha). intros []. reflexivity. }
      exact (proj1 (proj1 (getASP_singleton a (P tt) b) Ht)). }
    apply (proj2 (get_aslp_to_dslp l P b)).
    generalize (getDSLPArr_terminating (aslp_to_dslp l) b). apply getDSLPArr_mono.
    intros [] _. exact Hp.
  Qed.

  Lemma dsp_implies_dslp_any_pure {A} (d : DSP A) (n : DSLP A) P b :
    getDSP d P b -> getDSLPArr n P b.
  Proof.
    intro Hd.
    assert (Hp : P tt).
    { assert (Ht : ASPMonad.getASP (aspOfDSP d) (P tt) b).
      { refine (proj1 (getASPArr_ext_iff (aspOfDSP d) P (fun _ => P tt) b _)
                  (proj1 (proj1 (dsp_split d P b) Hd))).
        intros []. reflexivity. }
      exact (proj1 (proj1 (getASP_singleton (aspOfDSP d) (P tt) b) Ht)). }
    generalize (getDSLPArr_terminating n b). apply getDSLPArr_mono.
    intros [] _. exact Hp.
  Qed.
End PureImplications.

(* ================================================================= *)
(** ** Without state: the contrapositive and the Galois relations    *)
(* ================================================================= *)

(** Between the pure monads the same statements hold with no transformer.
    The contrapositive between ASP and DSLP follows from the [ret] and
    [bind] of the two monads, and the one between DSP and ASLP is read
    through the parts ([contra_dsp_aslp_parts]).  For the Galois relations,
    an element of ASP or DSLP is read as the outputs it produces, an element
    of [Pred] ([GaloisPred]): for ASP the outputs reachable from [tt], and
    for DSLP the outputs at which every proposition the element guarantees
    holds.  Both readings preserve [ret] and [bind], so each edge is the
    Galois relation between [Pred] and the WP monad, read through them. *)

Section PureEdges.

  (** At input [unit] a precondition is a proposition. *)
  Lemma contra_asp_dslp_prop {A} (a : ASP A) (n : DSLP A) :
    Contrapositive (aspMono a) (dslpMono n)
    <-> (forall (p : Prop) b, ASPMonad.getASP a p b <-> ~ DSLPMonad.getDSLP n (~ p) b).
  Proof.
    split.
    - intros H p b. exact (H (fun _ => p) b).
    - intros H P b. change (getASPArr a P b <-> ~ getDSLPArr n (fun u => ~ P u) b).
      etransitivity; [ apply (getASPArr_ext_iff a P (fun _ => P tt) b); intros []; reflexivity |].
      etransitivity; [ exact (H (P tt) b) |].
      apply not_iff_compat. apply getDSLPArr_ext_iff. intros []. reflexivity.
  Qed.

  (** Classical. *)
  Theorem MonadRelation_contra_asp_dslp_pure :
    @MonadRelation ASP DSLP Monad_ASP Monad_DSLP
      (fun A a n => Contrapositive (aspMono a) (dslpMono n)).
  Proof.
    refine (MonadRelation_iff
              (fun A (a : ASP A) (n : DSLP A) =>
                 forall (p : Prop) b, ASPMonad.getASP a p b <-> ~ DSLPMonad.getDSLP n (~ p) b)
              _ (fun A a n => iff_sym (contra_asp_dslp_prop a n)) _).
    constructor.
    - intros A x p b.
      change (ASPMonad.getASP (retASP x) p b <-> ~ DSLPMonad.getDSLP (retDSLP x) (~ p) b).
      rewrite getASP_ret, getDSLP_ret. split.
      + intros [Hp E] H. exact (H E Hp).
      + intro H. split; apply NNPP; intro Hn; apply H; intros E Hp;
          [ exact (Hn Hp) | exact (Hn E) ].
    - intros A B m n k k' Hm Hk p b.
      change (ASPMonad.getASP (bindASP m k) p b
              <-> ~ DSLPMonad.getDSLP (bindDSLP n k') (~ p) b).
      rewrite getASP_bind, getDSLP_bind.
      assert (E : forall a, DSLPMonad.getDSLP (k' a) (DSLPMonad.getDSLP n (~ p) a) b
                            <-> DSLPMonad.getDSLP (k' a) (~ ASPMonad.getASP m p a) b).
      { intro a. split; apply getDSLP_mono; intro H.
        - intro Ha. exact (proj1 (Hm p a) Ha H).
        - apply NNPP. intro Hn. apply H. exact (proj2 (Hm p a) Hn). }
      split.
      + intros [a Ha] Hall.
        exact (proj1 (Hk a (ASPMonad.getASP m p a) b) Ha (proj1 (E a) (Hall a))).
      + intro Hn. apply NNPP. intro Hex. apply Hn. intro a.
        apply (proj2 (E a)). apply NNPP. intro Hd. apply Hex. exists a.
        exact (proj2 (Hk a (ASPMonad.getASP m p a) b) Hd).
  Qed.

  (** Classical. *)
  Theorem MonadRelation_contra_dsp_aslp_pure :
    @MonadRelation DSP ASLP Monad_DSP Monad_ASLP
      (fun A d l => Contrapositive (dspMono d) (aslpMono l)).
  Proof.
    refine (MonadRelation_iff
              (fun A (d : DSP A) (l : ASLP A) =>
                 Contrapositive (aspMono (aspOfDSP d)) (dslpMono (dslpOfASLP l)))
              _ (fun A d l => iff_sym (contra_dsp_aslp_parts d l)) _).
    exact (@MonadRelation_pullback DSP ASLP Monad_DSP Monad_ASLP ASP DSLP Monad_ASP Monad_DSLP
             (fun A a n => Contrapositive (aspMono a) (dslpMono n))
             (fun A => @eq1 ASP Eq1_ASP A) (fun A => @eq1 DSLP Eq1_DSLP A)
             (fun A => @aspOfDSP unit A) (fun A => @dslpOfASLP unit A)
             (fun A x x' y y' Ex Ey H =>
                Contrapositive_eq (aspMono x') (aspMono x) (dslpMono y') (dslpMono y)
                  (fun P b => iff_sym (Ex P b)) (fun P b => iff_sym (Ey P b)) H)
             (fun A a => mm_ret aspOfDSP_monad_morphism a)
             (fun A B m k => mm_bind aspOfDSP_monad_morphism m k)
             (fun A a => mm_ret dslpOfASLP_monad_morphism a)
             (fun A B n k => mm_bind dslpOfASLP_monad_morphism n k)
             MonadRelation_contra_asp_dslp_pure).
  Qed.

  Theorem MonadRelation_galois_asp_dwlp_pure :
    @MonadRelation ASP DWLP Monad_ASP Monad_DWLP
      (fun A a w => GaloisPredWP (fun y => getASPArr a (fun _ => True) y) (toWPure w)).
  Proof.
    refine (@MonadRelation_pullback ASP DWLP Monad_ASP Monad_DWLP
              Pred DWLP Monad_Pred Monad_DWLP
              (fun A p w => GaloisPredWP p (toWPure w))
              (fun A p p' => forall y, p y <-> p' y) (fun A => @eq (DWLP A))
              (fun A a y => getASPArr a (fun _ => True) y) (fun A w => w)
              _ _ _ (fun A a => eq_refl) (fun A B n k => eq_refl)
              (MonadRelation_GaloisPredWP_toWPure dwlp_health)).
    - intros A x x' y y' Ex Ey H. subst y'. exact (GaloisPredWP_ext x x' _ Ex H).
    - intros A a y. change (ASPMonad.getASP (retASP a) True y <-> y = a).
      rewrite getASP_ret.
      split; [ intros [_ E]; exact (eq_sym E) | intro E; exact (conj I (eq_sym E)) ].
    - intros A B m k b.
      change (ASPMonad.getASP (bindASP m k) True b
              <-> exists a, ASPMonad.getASP m True a /\ ASPMonad.getASP (k a) True b).
      rewrite getASP_bind. split.
      + intros [a H]. apply getASP_singleton in H. exists a. exact H.
      + intros [a H]. exists a. apply getASP_singleton. exact H.
  Qed.

  Theorem MonadRelation_galois_awp_dslp_pure :
    @MonadRelation AWP DSLP Monad_AWP Monad_DSLP
      (fun A w n => GaloisWPPred (toWPure w)
                      (fun y => forall p : Prop, DSLPMonad.getDSLP n p y -> p)).
  Proof.
    refine (@MonadRelation_pullback AWP DSLP Monad_AWP Monad_DSLP
              AWP Pred Monad_AWP Monad_Pred
              (fun A w p => GaloisWPPred (toWPure w) p)
              (fun A => @eq (AWP A)) (fun A p p' => forall y, p y <-> p' y)
              (fun A w => w) (fun A n y => forall p : Prop, DSLPMonad.getDSLP n p y -> p)
              _ (fun A a => eq_refl) (fun A B m k => eq_refl) _ _
              (MonadRelation_GaloisWPPred_toWPure awp_health)).
    - intros A x x' y y' Ex Ey H. subst x'. exact (GaloisWPPred_ext (toWPure x) y y' Ey H).
    - intros A a y.
      change ((forall p : Prop, DSLPMonad.getDSLP (retDSLP a) p y -> p) <-> y = a). split.
      + intro H. apply H. apply (proj2 (getDSLP_ret a (y = a) y)). intro E. exact (eq_sym E).
      + intros -> p H. exact (proj1 (getDSLP_ret a p a) H eq_refl).
    - intros A B n k b.
      change ((forall p : Prop, DSLPMonad.getDSLP (bindDSLP n k) p b -> p)
              <-> exists a, (forall p : Prop, DSLPMonad.getDSLP n p a -> p)
                            /\ (forall p : Prop, DSLPMonad.getDSLP (k a) p b -> p)).
      split.
      + intro H. apply H. apply (proj2 (getDSLP_bind n k _ b)). intro a.
        assert (Hk : DSLPMonad.getDSLP (k a)
                       (forall p : Prop, DSLPMonad.getDSLP (k a) p b -> p) b).
        { refine (getDSLPArr_mono (k a)
                    (fun _ => forall i : { p : Prop | DSLPMonad.getDSLP (k a) p b }, proj1_sig i)
                    _ b _ _).
          - intros _ Hi p Hp. exact (Hi (exist _ p Hp)).
          - apply (proj2 (getDSLPArr_forall (k a)
                            (fun (i : { p : Prop | DSLPMonad.getDSLP (k a) p b }) (_ : unit) =>
                               proj1_sig i) b)).
            intros [p Hp]. exact Hp. }
        assert (Hn : DSLPMonad.getDSLP n (forall p : Prop, DSLPMonad.getDSLP n p a -> p) a).
        { refine (getDSLPArr_mono n
                    (fun _ => forall i : { p : Prop | DSLPMonad.getDSLP n p a }, proj1_sig i)
                    _ a _ _).
          - intros _ Hi p Hp. exact (Hi (exist _ p Hp)).
          - apply (proj2 (getDSLPArr_forall n
                            (fun (i : { p : Prop | DSLPMonad.getDSLP n p a }) (_ : unit) =>
                               proj1_sig i) a)).
            intros [p Hp]. exact Hp. }
        revert Hk. apply getDSLP_mono. intro Hkb.
        revert Hn. apply getDSLP_mono. intro Hna. exists a. exact (conj Hna Hkb).
      + intros [a [Ha Hb]] p H.
        apply Ha. apply Hb. exact (proj1 (getDSLP_bind n k p b) H a).
  Qed.
End PureEdges.

(* ================================================================= *)
(** ** Without state: the collapse, between the monads               *)
(* ================================================================= *)

(** At a fixed input [unit] and with no transformer, [DSP] and [ASP] are
    isomorphic by the identity on transformers, and so are [ASLP] and [DSLP]
    ([DSPMonad.v], [ASLPMonad.v]).  As relations between the monads: two
    elements are the same transformer, the equality of ASP, or of DSLP, read
    through the collapse map [dsp_to_asp], or [aslp_to_dslp], on one side
    and through the identity on the other ([MonadRelation_order_morphisms]).
    Classical. *)

Section PureCollapse.

  Theorem MonadRelation_dsp_asp_pure :
    @MonadRelation DSP ASP Monad_DSP Monad_ASP
      (fun A d a => forall P b, getDSP d P b <-> getASPArr a P b).
  Proof.
    exact (MonadRelation_order_morphisms (fun A => @eq1 ASP Eq1_ASP A)
             (fun A => @dsp_to_asp A) (fun A a => a)
             (@OrderedMonad_eq1 ASP Monad_ASP Eq1_ASP Eq1Equivalence_ASP MonadLawsE_ASP)
             dsp_to_asp_morphism MonadMorphism_id).
  Qed.

  Theorem MonadRelation_aslp_dslp_pure :
    @MonadRelation ASLP DSLP Monad_ASLP Monad_DSLP
      (fun A l n => forall P b, getASLP l P b <-> getDSLPArr n P b).
  Proof.
    exact (MonadRelation_order_morphisms (fun A => @eq1 DSLP Eq1_DSLP A)
             (fun A => @aslp_to_dslp A) (fun A n => n)
             (@OrderedMonad_eq1 DSLP Monad_DSLP Eq1_DSLP Eq1Equivalence_DSLP MonadLawsE_DSLP)
             aslp_to_dslp_morphism MonadMorphism_id).
  Qed.
End PureCollapse.

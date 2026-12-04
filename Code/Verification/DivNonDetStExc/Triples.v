(** * Triples with state and exceptions, and how they lift from the base

    WP   the triple of a lifted morphism is the base triple, start state by
         start state, at the result type [option (A * S)]
         ([spec_holds_wpStExc]; [triple_dwpStExc] &c.).

    SP   the triple is the judgement on the base arrow at the indices
         [(unit * S, option (A * S))] ([triple_aspStExc] &c.).

    The last part reads each triple in terms of the outcomes of the program
    ([dwpStExc_read] &c.). *)

From ExtLib Require Import Monad.
From ITree Require Import Basics.Monad.
From Incorrectness.Lib.Monad Require Import OrderedMonad.
From ExtLib Require Import StateMonad OptionMonad.
From Incorrectness.WP Require Import
  WPure.
From Incorrectness.SP Require Import
  ASPMonad DSLPMonad DSPMonad ASLPMonad.
From Coq Require Import Morphisms RelationClasses.
From ExtLib Require Import Monad MonadState StateMonad OptionMonad.
From Incorrectness.Lib.Monad Require Import
  OrderedMonad.
From Incorrectness.Lib.Monad Require Import
  TransformerLaws.

From Incorrectness.Verification.Generic Require Import Triple.
From Incorrectness.Verification.DivNonDet Require Import Computation.
From Incorrectness.Verification.DivNonDet Require Import Morphisms.
From Incorrectness.Verification.DivNonDet Require Import Triples.
From Incorrectness.Verification.DivNonDetStExc Require Import Computation.
From Incorrectness.Verification.DivNonDetStExc Require Import Morphisms.

#[global] Instance SpecReading_WStExc (S A : Type) :
  SpecReading (WStExc S) A S (option (A * S)) := {|
  spec_read := fun w : WStExc S A =>
    Backward (fun Q s => getWPure (unOptionT (runStateT w s)) Q)
|}.

#[global] Instance SpecReading_ASPStExc (S A : Type) :
  SpecReading (ASPStExc S) A S (option (A * S)) := {|
  spec_read := fun w : ASPStExc S A => Forward (getASPStExc w)
|}.

#[global] Instance SpecReading_DSLPStExc (S A : Type) :
  SpecReading (DSLPStExc S) A S (option (A * S)) := {|
  spec_read := fun w : DSLPStExc S A => Forward (getDSLPStExc w)
|}.

#[global] Instance SpecReading_DSPStExc (S A : Type) :
  SpecReading (DSPStExc S) A S (option (A * S)) := {|
  spec_read := fun w : DSPStExc S A => Forward (getDSPStExc w)
|}.

#[global] Instance SpecReading_ASLPStExc (S A : Type) :
  SpecReading (ASLPStExc S) A S (option (A * S)) := {|
  spec_read := fun w : ASLPStExc S A => Forward (getASLPStExc w)
|}.

(** A base morphism into [WPure], under [stateT], and under [stateT] over
    [optionT]. *)
Section LiftedWP.
  Variable σ : forall A, divndNE A -> WPure A.
  Hypothesis Hσ :
    @MonadMorphism divndNE WPure Monad__divndNE Monad_WPure
      Eq1__divndNE Eq1_WPure σ.
  Variable S : Type.

  Lemma spec_holds_wpStExc {A} (m : stdivexcndNE S A) (k : approxKind)
    (P : S -> Prop) (Q : option (A * S) -> Prop) :
    spec_holds (stateT_map S (optionT_map σ) A m : WStExc S A) k P Q
    <-> forall s,
          spec_holds (σ _ (unOptionT (runStateT m s))) k (fun _ => P s) Q.
  Proof.
    exact (pt_holds_pointwise
             (fun Q' s => getWPure (σ _ (unOptionT (runStateT m s))) Q') k P Q).
  Qed.
End LiftedWP.

Theorem triple_dwpStExc {S A} (m : stdivexcndNE S A) (k : approxKind)
  (P : S -> Prop) (Q : option (A * S) -> Prop) :
  triple (@dwpStExc S) m k P Q
  <-> forall s,
        triple (@dwpPure) (unOptionT (runStateT m s)) k (fun _ => P s) Q.
Proof. exact (spec_holds_wpStExc (@dwpPure) S m k P Q). Qed.

Theorem triple_dwlpStExc {S A} (m : stdivexcndNE S A) (k : approxKind)
  (P : S -> Prop) (Q : option (A * S) -> Prop) :
  triple (@dwlpStExc S) m k P Q
  <-> forall s,
        triple (@dwlpPure) (unOptionT (runStateT m s)) k (fun _ => P s) Q.
Proof. exact (spec_holds_wpStExc (@dwlpPure) S m k P Q). Qed.

Theorem triple_awpStExc {S A} (m : stdivexcndNE S A) (k : approxKind)
  (P : S -> Prop) (Q : option (A * S) -> Prop) :
  triple (@awpStExc S) m k P Q
  <-> forall s,
        triple (@awpPure) (unOptionT (runStateT m s)) k (fun _ => P s) Q.
Proof. exact (spec_holds_wpStExc (@awpPure) S m k P Q). Qed.

Theorem triple_awlpStExc {S A} (m : stdivexcndNE S A) (k : approxKind)
  (P : S -> Prop) (Q : option (A * S) -> Prop) :
  triple (@awlpStExc S) m k P Q
  <-> forall s,
        triple (@awlpPure) (unOptionT (runStateT m s)) k (fun _ => P s) Q.
Proof. exact (spec_holds_wpStExc (@awlpPure) S m k P Q). Qed.

Theorem triple_aspStExc {S A} (m : stdivexcndNE S A) (k : approxKind)
  (P : S -> Prop) (Q : option (A * S) -> Prop) :
  triple (@aspStExc S) m k P Q
  <-> aspHolds (fun (us : unit * S) o => outStExc m (snd us) (Some o)) k
        (fun us => P (snd us)) Q.
Proof.
  refine (pt_holds_forward_iff (getASPArr (aspStExc m)) _ k (fun us => P (snd us)) Q _).
  intro r. split.
  - intros [us [o [Ho [Hp Hor]]]]. subst o. exists us. exact (conj Hp Ho).
  - intros [us [Hp Ho]]. exists us, (Some r). exact (conj Ho (conj Hp eq_refl)).
Qed.

Theorem triple_dslpStExc {S A} (m : stdivexcndNE S A) (k : approxKind)
  (P : S -> Prop) (Q : option (A * S) -> Prop) :
  triple (@dslpStExc S) m k P Q
  <-> dslpHolds (fun (us : unit * S) o => outStExc m (snd us) (Some o)) k
        (fun us => P (snd us)) Q.
Proof.
  refine (pt_holds_forward_iff (getDSLPArr (dslpStExc m)) _ k (fun us => P (snd us)) Q _).
  intro r. split.
  - intros H us Ho. exact (H us (Some r) Ho eq_refl).
  - intros H us o Ho Hor. subst o. exact (H us Ho).
Qed.

Theorem triple_dspStExc {S A} (m : stdivexcndNE S A) (k : approxKind)
  (P : S -> Prop) (Q : option (A * S) -> Prop) :
  triple (@dspStExc S) m k P Q
  <-> dspHolds (fun (us : unit * S) o => outStExc m (snd us) (Some o)) k
        (fun us => P (snd us)) Q.
Proof.
  refine (pt_holds_forward_iff (getDSP (dspStExc m)) _ k (fun us => P (snd us)) Q _).
  intro r. split; intros [Ha Hd]; split.
  - destruct Ha as [us [o [Ho [Hp Hor]]]]. subst o. exists us. exact (conj Hp Ho).
  - intros us Ho. exact (Hd us (Some r) Ho eq_refl).
  - destruct Ha as [us [Hp Ho]]. exists us, (Some r). exact (conj Ho (conj Hp eq_refl)).
  - intros us o Ho Hor. subst o. exact (Hd us Ho).
Qed.

Theorem triple_aslpStExc {S A} (m : stdivexcndNE S A) (k : approxKind)
  (P : S -> Prop) (Q : option (A * S) -> Prop) :
  triple (@aslpStExc S) m k P Q
  <-> aslpHolds (fun (us : unit * S) o => outStExc m (snd us) (Some o)) k
        (fun us => P (snd us)) Q.
Proof.
  refine (pt_holds_forward_iff (getASLP (aslpStExc m)) _ k (fun us => P (snd us)) Q _).
  intro r. split; (intros [Ha | Hd]; [ left | right ]).
  - destruct Ha as [us [o [Ho [Hp Hor]]]]. subst o. exists us. exact (conj Hp Ho).
  - intros us Ho. exact (Hd us (Some r) Ho eq_refl).
  - destruct Ha as [us [Hp Ho]]. exists us, (Some r). exact (conj Ho (conj Hp eq_refl)).
  - intros us o Ho Hor. subst o. exact (Hd us Ho).
Qed.

(* ================================================================= *)
(** * The twenty-four readings, in terms of the outcomes              *)
(* ================================================================= *)

(** What each reading says of a precondition or a postcondition, at
    the two stacks.  The WP ones hold by computation. *)

Section Readings.
  Context {S A : Type}.

  Lemma dwpStExc_read (m : stdivexcndNE S A) (s : S) (Q : option (A * S) -> Prop) :
    getWPure (unOptionT (runStateT (dwpStExc m) s)) Q
    <-> forall o, outStExc m s o -> match o with Some r => Q r | None => False end.
  Proof. reflexivity. Qed.

  Lemma dwlpStExc_read (m : stdivexcndNE S A) (s : S) (Q : option (A * S) -> Prop) :
    getWPure (unOptionT (runStateT (dwlpStExc m) s)) Q
    <-> forall o, outStExc m s o -> match o with Some r => Q r | None => True end.
  Proof. reflexivity. Qed.

  Lemma awpStExc_read (m : stdivexcndNE S A) (s : S) (Q : option (A * S) -> Prop) :
    getWPure (unOptionT (runStateT (awpStExc m) s)) Q
    <-> exists o, outStExc m s o /\ match o with Some r => Q r | None => False end.
  Proof. reflexivity. Qed.

  Lemma awlpStExc_read (m : stdivexcndNE S A) (s : S) (Q : option (A * S) -> Prop) :
    getWPure (unOptionT (runStateT (awlpStExc m) s)) Q
    <-> exists o, outStExc m s o /\ match o with Some r => Q r | None => True end.
  Proof. reflexivity. Qed.

  Lemma aspStExc_read (m : stdivexcndNE S A) (P : S -> Prop) (r : option (A * S)) :
    getASPArr (aspStExc m) (fun p => P (snd p)) r
    <-> exists s, P s /\ outStExc m s (Some r).
  Proof.
    split.
    - intros [[[] s] [o [Ho [Hp Hor]]]]. subst o. exists s. exact (conj Hp Ho).
    - intros [s [Hp Hr]]. exists (tt, s), (Some r). exact (conj Hr (conj Hp eq_refl)).
  Qed.

  Lemma dslpStExc_read (m : stdivexcndNE S A) (P : S -> Prop) (r : option (A * S)) :
    getDSLPArr (dslpStExc m) (fun p => P (snd p)) r
    <-> forall s, outStExc m s (Some r) -> P s.
  Proof.
    split.
    - intros H s Hr. exact (H (tt, s) (Some r) Hr eq_refl).
    - intros H [[] s] o Ho Hor. subst o. exact (H s Ho).
  Qed.

  Lemma dspStExc_read (m : stdivexcndNE S A) (P : S -> Prop) (r : option (A * S)) :
    getDSP (dspStExc m) (fun p => P (snd p)) r
    <-> (exists s, P s /\ outStExc m s (Some r))
        /\ (forall s, outStExc m s (Some r) -> P s).
  Proof.
    split; intros [Ha Hd].
    - exact (conj (proj1 (aspStExc_read m P r) Ha) (proj1 (dslpStExc_read m P r) Hd)).
    - exact (conj (proj2 (aspStExc_read m P r) Ha) (proj2 (dslpStExc_read m P r) Hd)).
  Qed.

  Lemma aslpStExc_read (m : stdivexcndNE S A) (P : S -> Prop) (r : option (A * S)) :
    getASLP (aslpStExc m) (fun p => P (snd p)) r
    <-> (exists s, P s /\ outStExc m s (Some r))
        \/ (forall s, outStExc m s (Some r) -> P s).
  Proof.
    split; (intros [Ha | Hd]; [ left | right ]).
    - exact (proj1 (aspStExc_read m P r) Ha).
    - exact (proj1 (dslpStExc_read m P r) Hd).
    - exact (proj2 (aspStExc_read m P r) Ha).
    - exact (proj2 (dslpStExc_read m P r) Hd).
  Qed.
End Readings.

(* ================================================================= *)
(** * Incorrectness logic, pointwise                                  *)
(* ================================================================= *)

(** An incorrectness triple is, outcome by outcome, a Lisbon triple at a
    single start state of the precondition.  The start state is the
    witness the incorrectness triple supplies for that outcome. *)
Lemma triple_aspStExc_awpStExc {S A : Type} (m : stdivexcndNE S A)
  (P : S -> Prop) (Q : option (A * S) -> Prop) :
  triple (@aspStExc _) m Under P Q
  <-> (forall r, Q r ->
         exists s, P s /\ triple (@awpStExc _) m Under (eq s) (eq r)).
Proof.
  split.
  - intros H r Hq.
    destruct (proj1 (aspStExc_read _ _ _) (H r Hq)) as [s [Hp Ho]].
    exists s. split; [ exact Hp |].
    intros s' <-. apply awpStExc_read. exists (Some r). exact (conj Ho eq_refl).
  - intros H r Hq.
    destruct (H r Hq) as [s [Hp Hawp]].
    apply aspStExc_read. exists s. split; [ exact Hp |].
    destruct (proj1 (awpStExc_read _ _ _) (Hawp s eq_refl)) as [[r'|] [Ho He]];
      [ rewrite He; exact Ho | destruct He ].
Qed.

(* ================================================================= *)
(** * The named logics                                                *)
(* ================================================================= *)

(** The [Under] triple of each reading, by the name of its logic (see
    [Generic/Triple.v]). *)
Notation TotalCorr     P m Q := (triple (@dwpStExc _) m Under P Q).
Notation PartCorr      P m Q := (triple (@dwlpStExc _) m Under P Q).
Notation LisbonLogic   P m Q := (triple (@awpStExc _) m Under P Q).
Notation AngPartCorr   P m Q := (triple (@awlpStExc _) m Under P Q).
Notation IncorrLogic   P m Q := (triple (@aspStExc _) m Under P Q).
Notation PartIncorr    P m Q := (triple (@dslpStExc _) m Under P Q).
Notation DemIncorr     P m Q := (triple (@dspStExc _) m Under P Q).
Notation AngPartIncorr P m Q := (triple (@aslpStExc _) m Under P Q).

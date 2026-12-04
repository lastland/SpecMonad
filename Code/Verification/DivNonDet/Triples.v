(** * Triples at the base setting

    How each specification monad of the base setting is read
    ([SpecReading] for [WPure], [ASP], [DSLP], [DSP], [ASLP]), and the SP
    triples of the base morphisms as one judgement on the base arrow
    ([triple_aspPure] &c.), and each reading in terms of the outcomes
    ([dwpPure_read] &c.). *)

From ExtLib Require Import Monad.
From ITree Require Import Basics.Monad.
From ExtLib Require Import StateMonad OptionMonad.
From Incorrectness.WP Require Import
  WPure.

From Coq Require Import Morphisms RelationClasses.
From ExtLib Require Import Monad MonadState StateMonad OptionMonad.
From Incorrectness.SP Require Import ASPMonad DSLPMonad DSPMonad ASLPMonad.
From Incorrectness.Verification.Generic Require Import Triple.
From Incorrectness.Verification.DivNonDet Require Import Computation.
From Incorrectness.Verification.DivNonDet Require Import Morphisms.

(** A WP element is read backward, from a postcondition to the precondition
    it needs.  Preconditions are on [unit], or on the start state;
    postconditions on the result, on result and final state, or on the
    outcome of a computation that may raise. *)

#[global] Instance SpecReading_WPure (A : Type) :
  SpecReading WPure A unit A := {|
  spec_read := fun w : WPure A => Backward (fun Q (_ : unit) => getWPure w Q)
|}.

(** An SP element is read forward, from a precondition to the postcondition
    it establishes.  The monads fix the input [unit], so a precondition is
    on [unit], or on the start state. *)

#[global] Instance SpecReading_ASP (A : Type) :
  SpecReading ASP A unit A := {|
  spec_read := fun w : ASP A => Forward (getASPArr w)
|}.

#[global] Instance SpecReading_DSLP (A : Type) :
  SpecReading DSLP A unit A := {|
  spec_read := fun w : DSLP A => Forward (getDSLPArr w)
|}.

#[global] Instance SpecReading_DSP (A : Type) :
  SpecReading DSP A unit A := {|
  spec_read := fun w : DSP A => Forward (getDSP w)
|}.

#[global] Instance SpecReading_ASLP (A : Type) :
  SpecReading ASLP A unit A := {|
  spec_read := fun w : ASLP A => Forward (getASLP w)
|}.

(** Two forward transformers that agree at [P] have the same triples at
    [P]. *)
Local Lemma pt_holds_forward_iff {X Y} (t t' : (X -> Prop) -> Y -> Prop)
  (k : approxKind) (P : X -> Prop) (Q : Y -> Prop) :
  (forall y, t P y <-> t' P y) ->
  pt_holds (Forward t) k P Q <-> pt_holds (Forward t') k P Q.
Proof.
  intro E. destruct k; split; intros H y Hy.
  - exact (proj1 (E y) (H y Hy)).
  - exact (proj2 (E y) (H y Hy)).
  - exact (H y (proj2 (E y) Hy)).
  - exact (H y (proj1 (E y) Hy)).
Qed.

(** One base arrow, three pairs of indices. *)
Theorem triple_aspPure {A} (d : divndNE A) (k : approxKind)
  (P : unit -> Prop) (Q : A -> Prop) :
  triple (@aspPure) d k P Q
  <-> aspHolds (fun (_ : unit) a => unOptionT (getNE d) (Some a)) k P Q.
Proof.
  refine (pt_holds_forward_iff (getASPArr (aspPure d)) _ k P Q _).
  intro a. split.
  - intros [u [o [Ho [Hp Hoa]]]]. subst o. exists u. exact (conj Hp Ho).
  - intros [u [Hp Ho]]. exists u, (Some a). exact (conj Ho (conj Hp eq_refl)).
Qed.

(** One base arrow, three pairs of indices. *)
Theorem triple_dslpPure {A} (d : divndNE A) (k : approxKind)
  (P : unit -> Prop) (Q : A -> Prop) :
  triple (@dslpPure) d k P Q
  <-> dslpHolds (fun (_ : unit) a => unOptionT (getNE d) (Some a)) k P Q.
Proof.
  refine (pt_holds_forward_iff (getDSLPArr (dslpPure d)) _ k P Q _).
  intro a. split.
  - intros H u Ho. exact (H u (Some a) Ho eq_refl).
  - intros H u o Ho Hoa. subst o. exact (H u Ho).
Qed.

(** One base arrow, three pairs of indices. *)
Theorem triple_dspPure {A} (d : divndNE A) (k : approxKind)
  (P : unit -> Prop) (Q : A -> Prop) :
  triple (@dspPure) d k P Q
  <-> dspHolds (fun (_ : unit) a => unOptionT (getNE d) (Some a)) k P Q.
Proof.
  refine (pt_holds_forward_iff (getDSP (dspPure d)) _ k P Q _).
  intro a. split; intros [Ha Hd]; split.
  - destruct Ha as [u [o [Ho [Hp Hoa]]]]. subst o. exists u. exact (conj Hp Ho).
  - intros u Ho. exact (Hd u (Some a) Ho eq_refl).
  - destruct Ha as [u [Hp Ho]]. exists u, (Some a). exact (conj Ho (conj Hp eq_refl)).
  - intros u o Ho Hoa. subst o. exact (Hd u Ho).
Qed.

(** One base arrow, three pairs of indices. *)
Theorem triple_aslpPure {A} (d : divndNE A) (k : approxKind)
  (P : unit -> Prop) (Q : A -> Prop) :
  triple (@aslpPure) d k P Q
  <-> aslpHolds (fun (_ : unit) a => unOptionT (getNE d) (Some a)) k P Q.
Proof.
  refine (pt_holds_forward_iff (getASLP (aslpPure d)) _ k P Q _).
  intro a. split; (intros [Ha | Hd]; [ left | right ]).
  - destruct Ha as [u [o [Ho [Hp Hoa]]]]. subst o. exists u. exact (conj Hp Ho).
  - intros u Ho. exact (Hd u (Some a) Ho eq_refl).
  - destruct Ha as [u [Hp Ho]]. exists u, (Some a). exact (conj Ho (conj Hp eq_refl)).
  - intros u o Ho Hoa. subst o. exact (Hd u Ho).
Qed.

(* ================================================================= *)
(** * The eight readings, in terms of the outcomes                    *)
(* ================================================================= *)

(** The only start point is [tt], so an SP precondition is the
    proposition [P tt]. *)

Section Readings.
  Context {A : Type}.

  Lemma dwpPure_read (d : divndNE A) (Q : A -> Prop) :
    getWPure (dwpPure d) Q
    <-> forall o, unOptionT (getNE d) o -> match o with Some a => Q a | None => False end.
  Proof. reflexivity. Qed.

  Lemma dwlpPure_read (d : divndNE A) (Q : A -> Prop) :
    getWPure (dwlpPure d) Q
    <-> forall o, unOptionT (getNE d) o -> match o with Some a => Q a | None => True end.
  Proof. reflexivity. Qed.

  Lemma awpPure_read (d : divndNE A) (Q : A -> Prop) :
    getWPure (awpPure d) Q
    <-> exists o, unOptionT (getNE d) o /\ match o with Some a => Q a | None => False end.
  Proof. reflexivity. Qed.

  Lemma awlpPure_read (d : divndNE A) (Q : A -> Prop) :
    getWPure (awlpPure d) Q
    <-> exists o, unOptionT (getNE d) o /\ match o with Some a => Q a | None => True end.
  Proof. reflexivity. Qed.

  Lemma aspPure_read (d : divndNE A) (P : unit -> Prop) (a : A) :
    getASPArr (aspPure d) P a <-> P tt /\ unOptionT (getNE d) (Some a).
  Proof.
    split.
    - intros [[] [o [Ho [Hp Hoa]]]]. subst o. exact (conj Hp Ho).
    - intros [Hp Ho]. exists tt, (Some a). exact (conj Ho (conj Hp eq_refl)).
  Qed.

  Lemma dslpPure_read (d : divndNE A) (P : unit -> Prop) (a : A) :
    getDSLPArr (dslpPure d) P a <-> (unOptionT (getNE d) (Some a) -> P tt).
  Proof.
    split.
    - intros H Ho. exact (H tt (Some a) Ho eq_refl).
    - intros H [] o Ho Hoa. subst o. exact (H Ho).
  Qed.

  Lemma dspPure_read (d : divndNE A) (P : unit -> Prop) (a : A) :
    getDSP (dspPure d) P a
    <-> (P tt /\ unOptionT (getNE d) (Some a)) /\ (unOptionT (getNE d) (Some a) -> P tt).
  Proof.
    split; intros [Ha Hd].
    - exact (conj (proj1 (aspPure_read d P a) Ha) (proj1 (dslpPure_read d P a) Hd)).
    - exact (conj (proj2 (aspPure_read d P a) Ha) (proj2 (dslpPure_read d P a) Hd)).
  Qed.

  Lemma aslpPure_read (d : divndNE A) (P : unit -> Prop) (a : A) :
    getASLP (aslpPure d) P a
    <-> (P tt /\ unOptionT (getNE d) (Some a)) \/ (unOptionT (getNE d) (Some a) -> P tt).
  Proof.
    split; (intros [Ha | Hd]; [ left | right ]).
    - exact (proj1 (aspPure_read d P a) Ha).
    - exact (proj1 (dslpPure_read d P a) Hd).
    - exact (proj2 (aspPure_read d P a) Ha).
    - exact (proj2 (dslpPure_read d P a) Hd).
  Qed.
End Readings.

(* ================================================================= *)
(** * Same outcomes, same triples                                     *)
(* ================================================================= *)

(** Each reading depends only on the outcomes, so two computations with
    the same outcomes satisfy the same triples ([triple_dwpPure_same]
    &c.), by [pt_holds_same]. *)

Section SameOutcomes.
  Context {A : Type} (d1 d2 : divndNE A).
  Hypothesis Hout : forall o, unOptionT (getNE d1) o <-> unOptionT (getNE d2) o.

  Lemma triple_dwpPure_same (k : approxKind) (P : unit -> Prop) (Q : A -> Prop) :
    triple (@dwpPure) d1 k P Q <-> triple (@dwpPure) d2 k P Q.
  Proof.
    apply pt_holds_same; cbn;
      [ pose proof Hout as Hout' | pose proof (fun o => iff_sym (Hout o)) as Hout' ].
    all: intros Q' _ H;
      apply dwpPure_read;
      intros o Ho;
      exact (proj1 (dwpPure_read _ _) H o (proj2 (Hout' o) Ho)).
  Qed.

  Lemma triple_dwlpPure_same (k : approxKind) (P : unit -> Prop) (Q : A -> Prop) :
    triple (@dwlpPure) d1 k P Q <-> triple (@dwlpPure) d2 k P Q.
  Proof.
    apply pt_holds_same; cbn;
      [ pose proof Hout as Hout' | pose proof (fun o => iff_sym (Hout o)) as Hout' ].
    all: intros Q' _ H;
      apply dwlpPure_read;
      intros o Ho;
      exact (proj1 (dwlpPure_read _ _) H o (proj2 (Hout' o) Ho)).
  Qed.

  Lemma triple_awpPure_same (k : approxKind) (P : unit -> Prop) (Q : A -> Prop) :
    triple (@awpPure) d1 k P Q <-> triple (@awpPure) d2 k P Q.
  Proof.
    apply pt_holds_same; cbn;
      [ pose proof Hout as Hout' | pose proof (fun o => iff_sym (Hout o)) as Hout' ].
    all: intros Q' _ H;
      apply awpPure_read;
      destruct (proj1 (awpPure_read _ _) H) as [o [Ho Hq]];
      exists o;
      exact (conj (proj1 (Hout' o) Ho) Hq).
  Qed.

  Lemma triple_awlpPure_same (k : approxKind) (P : unit -> Prop) (Q : A -> Prop) :
    triple (@awlpPure) d1 k P Q <-> triple (@awlpPure) d2 k P Q.
  Proof.
    apply pt_holds_same; cbn;
      [ pose proof Hout as Hout' | pose proof (fun o => iff_sym (Hout o)) as Hout' ].
    all: intros Q' _ H;
      apply awlpPure_read;
      destruct (proj1 (awlpPure_read _ _) H) as [o [Ho Hq]];
      exists o;
      exact (conj (proj1 (Hout' o) Ho) Hq).
  Qed.

  Lemma triple_aspPure_same (k : approxKind) (P : unit -> Prop) (Q : A -> Prop) :
    triple (@aspPure) d1 k P Q <-> triple (@aspPure) d2 k P Q.
  Proof.
    apply pt_holds_same; cbn;
      [ pose proof Hout as Hout' | pose proof (fun o => iff_sym (Hout o)) as Hout' ].
    all: intros P' a H;
      apply aspPure_read;
      destruct (proj1 (aspPure_read _ _ _) H) as [Hp Ho];
      exact (conj Hp (proj1 (Hout' _) Ho)).
  Qed.

  Lemma triple_dslpPure_same (k : approxKind) (P : unit -> Prop) (Q : A -> Prop) :
    triple (@dslpPure) d1 k P Q <-> triple (@dslpPure) d2 k P Q.
  Proof.
    apply pt_holds_same; cbn;
      [ pose proof Hout as Hout' | pose proof (fun o => iff_sym (Hout o)) as Hout' ].
    all: intros P' a H;
      apply dslpPure_read;
      intro Ho;
      exact (proj1 (dslpPure_read _ _ _) H (proj2 (Hout' _) Ho)).
  Qed.

  Lemma triple_dspPure_same (k : approxKind) (P : unit -> Prop) (Q : A -> Prop) :
    triple (@dspPure) d1 k P Q <-> triple (@dspPure) d2 k P Q.
  Proof.
    apply pt_holds_same; cbn;
      [ pose proof Hout as Hout' | pose proof (fun o => iff_sym (Hout o)) as Hout' ].
    all: intros P' a H;
      apply dspPure_read;
      destruct (proj1 (dspPure_read _ _ _) H) as [[Hp Ho] Hall];
      split;
      [ exact (conj Hp (proj1 (Hout' _) Ho)) | intro Ho'; exact (Hall (proj2 (Hout' _) Ho')) ].
  Qed.

  Lemma triple_aslpPure_same (k : approxKind) (P : unit -> Prop) (Q : A -> Prop) :
    triple (@aslpPure) d1 k P Q <-> triple (@aslpPure) d2 k P Q.
  Proof.
    apply pt_holds_same; cbn;
      [ pose proof Hout as Hout' | pose proof (fun o => iff_sym (Hout o)) as Hout' ].
    all: intros P' a H;
      apply aslpPure_read;
      destruct (proj1 (aslpPure_read _ _ _) H) as [[Hp Ho] | Hall];
      [ left; exact (conj Hp (proj1 (Hout' _) Ho))
      | right; intro Ho'; exact (Hall (proj2 (Hout' _) Ho')) ].
  Qed.
End SameOutcomes.

(* ================================================================= *)
(** * Incorrectness logic, pointwise                                  *)
(* ================================================================= *)

(** An incorrectness triple is, outcome by outcome, a Lisbon triple at a
    single point of the precondition.  The point is the witness the
    incorrectness triple supplies for that outcome. *)
Lemma triple_asp_awp {A : Type} (d : divndNE A)
  (P : unit -> Prop) (Q : A -> Prop) :
  triple (@aspPure) d Under P Q
  <-> (forall r, Q r ->
         exists u, P u /\ triple (@awpPure) d Under (eq u) (eq r)).
Proof.
  split.
  - intros H r Hq.
    destruct (proj1 (aspPure_read _ _ _) (H r Hq)) as [Hp Ho].
    exists tt. split; [ exact Hp |].
    intros u <-. apply awpPure_read. exists (Some r). exact (conj Ho eq_refl).
  - intros H r Hq.
    destruct (H r Hq) as [[] [Hp Hawp]].
    apply aspPure_read. split; [ exact Hp |].
    destruct (proj1 (awpPure_read _ _) (Hawp tt eq_refl)) as [[r'|] [Ho He]];
      [ rewrite He; exact Ho | destruct He ].
Qed.

(* ================================================================= *)
(** * The named logics                                                *)
(* ================================================================= *)

(** The [Under] triple of each reading, by the name of its logic (see
    [Generic/Triple.v]). *)
Notation TotalCorr     P m Q := (triple (@dwpPure) m Under P Q).
Notation PartCorr      P m Q := (triple (@dwlpPure) m Under P Q).
Notation LisbonLogic   P m Q := (triple (@awpPure) m Under P Q).
Notation AngPartCorr   P m Q := (triple (@awlpPure) m Under P Q).
Notation IncorrLogic   P m Q := (triple (@aspPure) m Under P Q).
Notation PartIncorr    P m Q := (triple (@dslpPure) m Under P Q).
Notation DemIncorr     P m Q := (triple (@dspPure) m Under P Q).
Notation AngPartIncorr P m Q := (triple (@aslpPure) m Under P Q).

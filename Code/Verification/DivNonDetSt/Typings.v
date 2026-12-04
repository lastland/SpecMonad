(** * Triples as typings with state

    The state instances of [Generic/Typings.v], and the negative results:
    no index has the ASP [Under] triple as its typings
    ([no_asp_under_index]), nor the DSLP [Over] triple
    ([no_dslp_over_index]). *)

From Coq Require Import Morphisms RelationClasses Relation_Definitions
  Classical_Prop.
From ExtLib Require Import Monad StateMonad OptionMonad.
From ITree Require Import Basics.Monad.
From Incorrectness.Lib.Monad Require Import OrderedMonad.
From Incorrectness.WP Require Import
  WPure.
From Incorrectness.SP Require Import
  ASPMonad DSLPMonad.
From Incorrectness.Verification.Generic Require Import Triple.
From Incorrectness.Verification.Generic Require Import Typings.
From Incorrectness.Verification.DivNonDet Require Import Computation.
From Incorrectness.Verification.DivNonDet Require Import Typings.
From Incorrectness.Verification.DivNonDetSt Require Import Computation.
From Incorrectness.Verification.DivNonDetSt Require Import Morphisms.
From Incorrectness.Verification.DivNonDetSt Require Import Triples.

Definition wpUnderSt {S A} (pre : S -> Prop) (post : A * S -> Prop)
  : WSt S A := mkStateT (fun s => wpUnderPure (pre s) post).

Definition wpOverSt {S A} (pre : S -> Prop) (post : A * S -> Prop)
  : WSt S A := mkStateT (fun s => wpOverPure (pre s) post).

(** For any morphism into the three WP monads, so for all four readings:
    an [Under] triple is a typing in [DM] at [wpUnder], an [Over] triple a
    typing in [DMop] at [wpOver]. *)
Section WPTypings.
  Context {M : Type -> Type}.

  Context {S : Type}.

  Theorem triple_under_wpSt (θ : forall A, M A -> WSt S A)
    {Hθ : IsMonadMorphism θ} {A} (m : M A)
    (pre : S -> Prop) (post : A * S -> Prop) :
    triple θ m Under pre post <-> ordWSt (θ A m) (wpUnderSt pre post).
  Proof.
    split; intros H s.
    - exact (proj1 (le_wpUnderPure (runStateT (θ A m) s) (pre s) post) (H s)).
    - exact (proj2 (le_wpUnderPure (runStateT (θ A m) s) (pre s) post) (H s)).
  Qed.

  Theorem triple_over_wpSt (θ : forall A, M A -> WSt S A)
    {Hθ : IsMonadMorphism θ} {A} (m : M A)
    (pre : S -> Prop) (post : A * S -> Prop) :
    triple θ m Over pre post <-> ordWSt (wpOverSt pre post) (θ A m).
  Proof.
    split; intros H s.
    - exact (proj1 (le_wpOverPure (runStateT (θ A m) s) (pre s) post) (H s)).
    - exact (proj2 (le_wpOverPure (runStateT (θ A m) s) (pre s) post) (H s)).
  Qed.
End WPTypings.

Section SPTypings.
  Context {M : Type -> Type}.

  Context {S : Type}.

  Theorem triple_over_aspSt (θ : forall A, M A -> ASPSt S A)
    {Hθ : IsMonadMorphism θ} {A} (m : M A)
    (pre : S -> Prop) (post : A * S -> Prop) :
    triple θ m Over pre post
    <-> ordASPSt (θ A m) (aspOver (fun p : unit * S => pre (snd p)) post).
  Proof. exact (le_aspOver (θ A m) (fun p => pre (snd p)) post). Qed.

  Theorem triple_under_dslpSt (θ : forall A, M A -> DSLPSt S A)
    {Hθ : IsMonadMorphism θ} {A} (m : M A)
    (pre : S -> Prop) (post : A * S -> Prop) :
    triple θ m Under pre post
    <-> ordDSLPSt (dslpUnder (fun p : unit * S => pre (snd p)) post) (θ A m).
  Proof. exact (le_dslpUnder (θ A m) (fun p => pre (snd p)) post). Qed.
End SPTypings.

(** ** No index at all

    A computation with a prescribed relation between start states and
    results, which may also diverge. *)
Definition progOf {S A} (R : S -> A * S -> Prop) : stdivndNE S A :=
  mkStateT (fun s =>
    exist _
      (@mkOptionT SetM _
         (fun o : option (A * S) =>
            match o with Some r => R s r | None => True end))
      (ex_intro _ None I)).

Lemma progOf_out {S A} (R : S -> A * S -> Prop) (s : S) (r : A * S) :
  outSt (progOf R) s (Some r) <-> R s r.
Proof. reflexivity. Qed.

(** The negative results hold at any state type with two distinct states
    and any inhabited result type, which is what the paper's lemma assumes.
    A result [r0] of [A * S] supplies the inhabitant. *)
Section NoIndex.
  Context (S A : Type) (s0 s1 : S) (Hne : s0 <> s1) (r0 : A * S).

  (** Three computations: [r0] is reached from [s0] by the first, from
      [s1] by the second, and by the third from nowhere. *)
  Definition reachFromS0 : stdivndNE S A :=
    progOf (fun s (r : A * S) => s = s0 /\ r = r0).
  Definition reachFromS1 : stdivndNE S A :=
    progOf (fun s (r : A * S) => s = s1 /\ r = r0).
  Definition reachNothing : stdivndNE S A :=
    progOf (fun (_ : S) (_ : A * S) => False).

  (** An index typed by the first two computations is typed by the third:
      split a precondition by start state, and an accepted part has its
      start state at [s0] by the first bound and at [s1] by the second, so
      the index accepts nothing.  The ASP [Under] triple is not closed that
      way: the first two computations satisfy it and the third does not.
      So no index has the triple as its typings.  This is a fact about the
      order of the ASP monad, not about the Dijkstra construction. *)
  Theorem no_asp_under_index :
    ~ exists w : ASPSt S A,
        forall m : stdivndNE S A,
          ordASPSt w (aspSt m) <->
          triple (@aspSt S) m Under
            (fun _ => True) (fun r : A * S => r = r0).
  Proof.
    intros [w Hiff].
    assert (H1 : ordASPSt w (aspSt reachFromS0)).
    { apply (proj2 (Hiff reachFromS0)). intros r Hr.
      exists (tt, s0), (Some r). exact (conj (conj eq_refl Hr) (conj I eq_refl)). }
    assert (H2 : ordASPSt w (aspSt reachFromS1)).
    { apply (proj2 (Hiff reachFromS1)). intros r Hr.
      exists (tt, s1), (Some r). exact (conj (conj eq_refl Hr) (conj I eq_refl)). }
    assert (H0 : ordASPSt w (aspSt reachNothing)).
    { intros P r Hw. exfalso.
      assert (Hj : getASPArr w (fun us => exists s : S, P us /\ snd us = s) r).
      { revert Hw. apply getASPArr_mono. intros us Hp. exists (snd us). exact (conj Hp eq_refl). }
      destruct (proj1 (getASPArr_exists w (fun (s : S) us => P us /\ snd us = s) r) Hj)
        as [s Hs].
      destruct (H1 _ r Hs) as [us [o [Ho [[_ E] Hor]]]]. subst o.
      destruct (H2 _ r Hs) as [us' [o' [Ho' [[_ E'] Hor']]]]. subst o'.
      destruct Ho as [E0 _]. destruct Ho' as [E1 _].
      exact (Hne (eq_trans (eq_sym E0) (eq_trans E (eq_trans (eq_sym E') E1)))). }
    destruct (proj1 (Hiff reachNothing) H0 r0 eq_refl) as [[[] s] [o [Ho [_ Hor]]]].
    subst o. exact Ho.
  Qed.

  (** The same for the DSLP [Over] triple, at the complements: the result
      [r0] must be reached from somewhere.  An index above the first two
      computations accepts every result at the start state [s0] and at the
      start state [s1], so at their meet, which is empty: it accepts
      everything, and is above the third. *)
  Theorem no_dslp_over_index :
    ~ exists w : DSLPSt S A,
        forall m : stdivndNE S A,
          ordDSLPSt (dslpSt m) w <->
          triple (@dslpSt S) m Over
            (fun _ => False) (fun r : A * S => r <> r0).
  Proof.
    intros [w Hiff].
    assert (H1 : ordDSLPSt (dslpSt reachFromS0) w).
    { apply (proj2 (Hiff reachFromS0)). intros r Hd E. subst r.
      exact (Hd (tt, s0) (Some r0) (conj eq_refl eq_refl) eq_refl). }
    assert (H2 : ordDSLPSt (dslpSt reachFromS1) w).
    { apply (proj2 (Hiff reachFromS1)). intros r Hd E. subst r.
      exact (Hd (tt, s1) (Some r0) (conj eq_refl eq_refl) eq_refl). }
    assert (H0 : ordDSLPSt (dslpSt reachNothing) w).
    { intros P r _.
      assert (Hm : getDSLPArr w
                     (fun us => forall b : bool, if b then snd us = s0 else snd us = s1) r).
      { apply (proj2 (getDSLPArr_forall w
                        (fun (b : bool) us => if b then snd us = s0 else snd us = s1) r)).
        intros [|].
        - refine (H1 _ r _). intros us o Ho Hor. subst o. exact (proj1 Ho).
        - refine (H2 _ r _). intros us o Ho Hor. subst o. exact (proj1 Ho). }
      revert Hm. apply getDSLPArr_mono. intros us Hus. exfalso.
      exact (Hne (eq_trans (eq_sym (Hus true)) (Hus false))). }
    refine (proj1 (Hiff reachNothing) H0 r0 _ eq_refl).
    intros us o Ho Hor. subst o. exact Ho.
  Qed.
End NoIndex.

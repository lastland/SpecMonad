(** * Triples as typings, for any morphism

    The Dijkstra monads of [DijkstraMonad.v] and the triples of [Triple.v]
    are read off the same monad morphisms; this file compares them, for any
    morphism into a target and at arbitrary indices.  Triples are typings
    where the two say the same: a WP [Under] triple is a typing in [DM] and
    a WP [Over] triple one in [DMop]; ASP [Over] is a typing in [DM] and
    DSLP [Under] one in [DMop].  For ASP [Under] and DSLP [Over], the
    indices one would like to use give more than the triple.  The instances
    and the negative results are in [DivNonDet/Typings.v],
    [DivNonDetSt/Typings.v] and [DivNonDetStExc/Typings.v]. *)

From Coq Require Import Morphisms RelationClasses Relation_Definitions
  Classical_Prop.
From ExtLib Require Import Monad StateMonad OptionMonad.
From ITree Require Import Basics.Monad.
From Incorrectness.SP Require Import SPostArr.
From Incorrectness.WP Require Import
  WPure.

(* ================================================================= *)
(** * Triples are typings                                             *)
(* ================================================================= *)

(** ** WP

    The index of a pre- and a postcondition, at the base and lifted start
    state by start state.  [wpUnder] is the least transformer that takes
    the postcondition into the precondition, [wpOver] the greatest one
    whose value at the postcondition is within the precondition. *)

Lemma wpUnder_mono {A} (pre : Prop) (post : A -> Prop) :
  wpure_mono (fun p : A -> Prop => pre /\ forall a, post a -> p a).
Proof.
  intros p q Hpq [Hpre Hsub]. split; [ exact Hpre |].
  intros a Ha. exact (Hpq a (Hsub a Ha)).
Qed.

Lemma wpOver_mono {A} (pre : Prop) (post : A -> Prop) :
  wpure_mono (fun p : A -> Prop => (forall a, p a -> post a) -> pre).
Proof.
  intros p q Hpq H Hsub. apply H. intros a Ha. exact (Hsub a (Hpq a Ha)).
Qed.

(** ** SP

    The index of a pre- and a postcondition, at any pair of indices, is the
    paper's embedding: [pp2asp_over] for ASP [Over], which accepts a result
    at [p] when [p] holds at a start point that is outside [pre] or from
    which the result is in [post]; [pp2dslp_under] for DSLP [Under], which
    accepts a result at [p] when [p] holds at every start point that is in
    [pre] whenever the result is in [post].  The three levels are this one
    statement at three pairs of indices.

    The other SP kinds are not typings in these orders: an ASP [Under]
    triple asks for some start point per result, while the order compares
    at every precondition. *)

Local Obligation Tactic := idtac.

#[program] Definition aspOver {X Y} (pre : X -> Prop) (post : Y -> Prop)
  : ASPArr X Y :=
  fun p r => exists s, p s /\ (pre s -> post r).
Next Obligation.
  intros X Y pre post. split; [| split ].
  - intros p q Hpq r [s [Hp Hs]]. exists s. exact (conj (Hpq s Hp) Hs).
  - intros r [s [[] _]].
  - intros I _ p r. split.
    + intros [s [[i Hi] Hs]]. exists i, s. exact (conj Hi Hs).
    + intros [i [s [Hi Hs]]]. exists s. split; [ exists i; exact Hi | exact Hs ].
Qed.

#[program] Definition dslpUnder {X Y} (pre : X -> Prop) (post : Y -> Prop)
  : DSLPArr X Y :=
  fun p r => forall s, (post r -> pre s) -> p s.
Next Obligation.
  intros X Y pre post. split; [| split ].
  - intros p q Hpq r H s Hs. exact (Hpq s (H s Hs)).
  - intros r s _. exact I.
  - intros I _ p r. split.
    + intros H i s Hs. exact (H s Hs i).
    + intros H s Hs i. exact (H i s Hs).
Qed.

(** From the triple to the typing, the start point is the index of an
    accepted member of a family that covers [p]: at [s] in [p], the
    predicate that is [pre] when [s] is in [pre]. *)
Lemma le_aspOver {X Y} (w : ASPArr X Y) (pre : X -> Prop) (post : Y -> Prop) :
  (forall r, getASPArr w pre r -> post r)
  <-> (forall p r, getASPArr w p r -> getASPArr (aspOver pre post) p r).
Proof.
  split.
  - intros H p r Hw.
    assert (Hj : getASPArr w (fun s => exists i : {x | p x}, pre (proj1_sig i) -> pre s) r).
    { revert Hw. apply getASPArr_mono. intros s Hs. exists (exist _ s Hs). exact (fun Hp => Hp). }
    destruct (proj1 (getASPArr_exists w (fun (i : {x | p x}) s => pre (proj1_sig i) -> pre s) r)
                Hj) as [[s Hs] Hi].
    exists s. split; [ exact Hs |]. intro Hp. apply H.
    revert Hi. apply getASPArr_mono. intros s' Hs'. exact (Hs' Hp).
  - intros H r Hw. destruct (H pre r Hw) as [s [Hp Hs]]. exact (Hs Hp).
Qed.

(** From the triple to the typing, [w] accepts the meet of [pre] over the
    proofs of [post r]. *)
Lemma le_dslpUnder {X Y} (w : DSLPArr X Y) (pre : X -> Prop) (post : Y -> Prop) :
  (forall r, post r -> getDSLPArr w pre r)
  <-> (forall p r, getDSLPArr (dslpUnder pre post) p r -> getDSLPArr w p r).
Proof.
  split.
  - intros H p r Hu.
    refine (getDSLPArr_mono w (fun s => post r -> pre s) p r Hu _).
    exact (proj2 (getDSLPArr_forall w (fun (_ : post r) s => pre s) r) (H r)).
  - intros H r Hr. apply (H pre r). intros s Hs. exact (Hs Hr).
Qed.

(* ================================================================= *)
(** * ASP [Under] and DSLP [Over] are not typings                     *)
(* ================================================================= *)

(** ** The indices one would like to use

    For ASP [Under], the transformer that accepts every result in [post]
    at every [p] that meets [pre]; for DSLP [Over], the one that accepts a
    result outside [post] only at a [p] that contains the complement of
    [pre].  No index has these triples as its typings
    ([no_asp_under_index], [no_dslp_over_index] in
    [DivNonDetSt/Typings.v]). *)

#[program] Definition aspUnder {X Y} (pre : X -> Prop) (post : Y -> Prop)
  : ASPArr X Y :=
  fun p r => exists s, p s /\ pre s /\ post r.
Next Obligation.
  intros X Y pre post. split; [| split ].
  - intros p q Hpq r [s [Hp Hs]]. exists s. exact (conj (Hpq s Hp) Hs).
  - intros r [s [[] _]].
  - intros I _ p r. split.
    + intros [s [[i Hi] Hs]]. exists i, s. exact (conj Hi Hs).
    + intros [i [s [Hi Hs]]]. exists s. split; [ exists i; exact Hi | exact Hs ].
Qed.

#[program] Definition dslpOver {X Y} (pre : X -> Prop) (post : Y -> Prop)
  : DSLPArr X Y :=
  fun p r => forall s, ~ pre s /\ ~ post r -> p s.
Next Obligation.
  intros X Y pre post. split; [| split ].
  - intros p q Hpq r H s Hs. exact (Hpq s (H s Hs)).
  - intros r s _. exact I.
  - intros I _ p r. split.
    + intros H i s Hs. exact (H s Hs i).
    + intros H s Hs i. exact (H i s Hs).
Qed.

(** A typing at these indices is the triple at more preconditions than
    [pre]: for ASP, every result in [post] is accepted at every
    precondition that meets [pre]; for DSLP, a result outside [post] is
    accepted only at preconditions that contain the complement of [pre]. *)
Lemma le_aspUnder {X Y} (w : ASPArr X Y) (pre : X -> Prop) (post : Y -> Prop) :
  (forall p r, getASPArr (aspUnder pre post) p r -> getASPArr w p r)
  <-> (forall p, (exists s, p s /\ pre s) -> forall r, post r -> getASPArr w p r).
Proof.
  split.
  - intros H p [s [Hp Hs]] r Hr. apply H. exists s. exact (conj Hp (conj Hs Hr)).
  - intros H p r [s [Hp [Hs Hr]]]. exact (H p (ex_intro _ s (conj Hp Hs)) r Hr).
Qed.

Lemma dslpOver_le {X Y} (w : DSLPArr X Y) (pre : X -> Prop) (post : Y -> Prop) :
  (forall p r, getDSLPArr w p r -> getDSLPArr (dslpOver pre post) p r)
  <-> (forall r, ~ post r -> forall p, getDSLPArr w p r -> forall s, ~ pre s -> p s).
Proof.
  split.
  - intros H r Hr p Hw s Hs. exact (H p r Hw s (conj Hs Hr)).
  - intros H p r Hw s [Hs Hr]. exact (H r Hr p Hw s Hs).
Qed.

(** That is more than the triple, which is the case [p = pre].  The typing
    gives the triple as soon as [pre] (for DSLP: its complement) is
    inhabited; the converse fails. *)
Lemma aspUnder_typing_triple {X Y} (w : ASPArr X Y)
  (pre : X -> Prop) (post : Y -> Prop) :
  (exists s, pre s) ->
  (forall p r, getASPArr (aspUnder pre post) p r -> getASPArr w p r) ->
  forall r, post r -> getASPArr w pre r.
Proof.
  intros [s Hs] H r Hr. apply H. exists s. exact (conj Hs (conj Hs Hr)).
Qed.

Lemma dslpOver_typing_triple {X Y} (w : DSLPArr X Y)
  (pre : X -> Prop) (post : Y -> Prop) :
  (exists s, ~ pre s) ->
  (forall p r, getDSLPArr w p r -> getDSLPArr (dslpOver pre post) p r) ->
  forall r, getDSLPArr w pre r -> post r.
Proof.
  intros [s Hs] H r Hw. apply NNPP. intro Hr. exact (Hs (H pre r Hw s (conj Hs Hr))).
Qed.

(** ** Without state the ASP [Under] triple is a typing

    At the input [unit] there is one start point, so a precondition that
    meets [pre] contains it, and is no smaller than [pre].  This is all the
    statement uses: it is about any ASP element at unit input, and it is
    what fails with state. *)
Lemma le_aspUnder_unit {Y} (w : ASPArr unit Y)
  (pre : unit -> Prop) (post : Y -> Prop) :
  pre tt ->
  ((forall r, post r -> getASPArr w pre r)
   <-> (forall p r, getASPArr (aspUnder pre post) p r -> getASPArr w p r)).
Proof.
  intro Hp. split.
  - intros H p r [[] [Hs [_ Hr]]].
    refine (getASPArr_mono w pre p r _ (H r Hr)). intros [] _. exact Hs.
  - intros H r Hr. apply (H pre r). exists tt. exact (conj Hp (conj Hp Hr)).
Qed.

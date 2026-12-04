(** * O'Hearn-style rewriting rules, for any ASP transformer

    The rewriting rules of O'Hearn's "Incorrectness Logic" over
    [aspHolds w k P Q]: [Under] is the incorrectness triple ([Q] is within
    [w P]) and [Over] the correctness one ([w P] is within [Q]).  Every ASP
    triple at every setting is such a judgement on the base reading of the
    computation's Kleisli arrow ([triple_aspPure], [triple_aspSt],
    [triple_aspStExc]), so each setting's [InCorrectnessPrinciples.v]
    instantiates these rules, and derives the demonic liberal WP variants
    through its Galois edge.  The rules of consequence and agreement use
    that [w] is monotone. *)

From Incorrectness.SP Require Import SPostArr.
From Incorrectness.Verification.Generic Require Import Triple.

Section IL2020Rules.
  Context {X Y : Type} (w : ASPArr X Y).

  Theorem first_symmetry_rule_1 (P : X -> Prop) (Q1 Q2 : Y -> Prop) :
    aspHolds w Under P Q1 /\ aspHolds w Under P Q2 ->
    aspHolds w Under P (fun y => Q1 y \/ Q2 y).
  Proof.
    intros [H1 H2] y [Hy | Hy]; [ exact (H1 y Hy) | exact (H2 y Hy) ].
  Qed.

  Theorem first_symmetry_rule_2 (P : X -> Prop) (Q1 Q2 : Y -> Prop) :
    aspHolds w Under P (fun y => Q1 y \/ Q2 y) ->
    aspHolds w Under P Q1 /\ aspHolds w Under P Q2.
  Proof.
    intros H. split; intros y Hy;
      [ exact (H y (or_introl Hy)) | exact (H y (or_intror Hy)) ].
  Qed.

  Theorem second_symmetry_rule_1 (P : X -> Prop) (Q1 Q2 : Y -> Prop) :
    aspHolds w Over P Q1 /\ aspHolds w Over P Q2 ->
    aspHolds w Over P (fun y => Q1 y /\ Q2 y).
  Proof.
    intros [H1 H2] y Hy. exact (conj (H1 y Hy) (H2 y Hy)).
  Qed.

  Theorem second_symmetry_rule_2 (P : X -> Prop) (Q1 Q2 : Y -> Prop) :
    aspHolds w Over P (fun y => Q1 y /\ Q2 y) ->
    aspHolds w Over P Q1 /\ aspHolds w Over P Q2.
  Proof.
    intros H. split; intros y Hy;
      [ exact (proj1 (H y Hy)) | exact (proj2 (H y Hy)) ].
  Qed.

  (** Rule of consequence, [Under]: WEAKEN the precondition and SHRINK the
      postcondition -- the opposite of the [Over] direction, because [Under]
      has the transformer's value in the conclusion. *)
  Theorem first_imp_symmetry_rule (P P' : X -> Prop) (Q Q' : Y -> Prop) :
    aspHolds w Under P Q /\ (forall x, P x -> P' x) /\ (forall y, Q' y -> Q y) ->
    aspHolds w Under P' Q'.
  Proof.
    intros [H [HP HQ]] y Hy. exact (getASPArr_mono w P P' y HP (H y (HQ y Hy))).
  Qed.

  Theorem second_imp_symmetry_rule (P P' : X -> Prop) (Q Q' : Y -> Prop) :
    aspHolds w Over P Q /\ (forall x, P' x -> P x) /\ (forall y, Q y -> Q' y) ->
    aspHolds w Over P' Q'.
  Proof.
    intros [H [HP HQ]] y Hy. exact (HQ y (H y (getASPArr_mono w P' P y HP Hy))).
  Qed.

  (** A result witnessed by the under-approximation is in [w U]; if [U]
      entails [O] it is in [w O], which the over-approximation bounds. *)
  Theorem principle_of_agreement (U O : X -> Prop) (U' O' : Y -> Prop) :
    aspHolds w Under U U' /\ aspHolds w Over O O' /\ (forall x, U x -> O x) ->
    forall y, U' y -> O' y.
  Proof.
    intros [Hinc [Hcor Himp]] y Hy.
    exact (Hcor y (getASPArr_mono w U O y Himp (Hinc y Hy))).
  Qed.

  Theorem principle_of_denial (U O : X -> Prop) (U' O' : Y -> Prop) :
    aspHolds w Under U U' /\ (forall x, U x -> O x) /\ ~ (forall y, U' y -> O' y) ->
    ~ aspHolds w Over O O'.
  Proof.
    intros [Hinc [Himp Hnot]] Hcor.
    exact (Hnot (principle_of_agreement U O U' O' (conj Hinc (conj Hcor Himp)))).
  Qed.
End IL2020Rules.

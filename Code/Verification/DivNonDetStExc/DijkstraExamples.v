(** * Programs typed in the Dijkstra monads

    The programs of [TriplesExamples.v], with state and exceptions.

    - One typed program for each of the eight WP Dijkstra monads, for ASP
      [Over] and for DSLP [Under].  Each is the triple proved in
      [TriplesExamples.v], read as a typing.

    - ASP [Under] and DSLP [Over], where triple and typing differ.  A typing
      at [aspUnder] says the [Under] triple holds for every precondition
      that meets the precondition ([le_aspUnder]), which is more than the
      triple says: [progA_Dasp_op] is such a typing.  And a triple need not
      be a typing: [progloom_harder] satisfies the ASP [Under] triple for the
      raise from a positive balance, since an even balance raises, but not
      the one from the balance [1], so it is not typed at [aspUnder]
      ([progloom_harder_not_Dasp_op]).  The DSLP [Over] examples are the
      same two at the complements.  The stateless case is in
      [DivNonDet/Typings.v]. *)

From Coq Require Import Lia PeanoNat Classical_Prop.
From ExtLib Require Import Monad MonadState StateMonad OptionMonad.
From ITree Require Import Basics.Monad.
From Incorrectness.WP Require Import
  WPure.
From Incorrectness.SP Require Import
  ASPMonad DSLPMonad.
From Incorrectness.Verification.Generic Require Import Triple.
From Incorrectness.Verification.Generic Require Import DijkstraMonad.
From Incorrectness.Verification.Generic Require Import Typings.
From Incorrectness.Verification.DivNonDetStExc Require Import Computation.
From Incorrectness.Verification.DivNonDetStExc Require Import Morphisms.
From Incorrectness.Verification.DivNonDetStExc Require Import TriplesExamples.
From Incorrectness.Verification.DivNonDetStExc Require Import DijkstraMonads.
From Incorrectness.Verification.DivNonDetStExc Require Import Typings.

(* ================================================================= *)
(** * WP: the eight Dijkstra monads                                   *)
(* ================================================================= *)

Definition progA_Ddwp :
  Ddwp (wpUnderStExc (fun _ : nat => True)
          (fun r : option (unit * nat) =>
             match r with Some (_, s) => s >= 42 | None => False end)) :=
  exist _ progA
    (proj1 (triple_under_wpStExc (@dwpStExc nat) progA _ _) progA_dwp_under).

Definition progRet_Ddwp_op : Ddwp_op (wpOverStExc preEq0 postEq0) :=
  exist _ progRet
    (proj1 (triple_over_wpStExc (@dwpStExc nat) progRet _ _) progRet_dwp_over).

Definition progB_Ddwlp :
  Ddwlp (wpUnderStExc (fun _ : nat => True)
           (fun r : option (unit * nat) =>
              match r with Some (_, s) => s = 42 | None => False end)) :=
  exist _ progB
    (proj1 (triple_under_wpStExc (@dwlpStExc nat) progB _ _) progB_dwlp_under).

Definition progRet_Ddwlp_op : Ddwlp_op (wpOverStExc preEq0 postEq0) :=
  exist _ progRet
    (proj1 (triple_over_wpStExc (@dwlpStExc nat) progRet _ _)
       progRet_dwlp_over).

Definition progA_Dawp :
  Dawp (wpUnderStExc (fun _ : nat => True)
          (fun r : option (unit * nat) => r = Some (tt, 42))) :=
  exist _ progA
    (proj1 (triple_under_wpStExc (@awpStExc nat) progA _ _) progA_awp_under).

Definition progA_Dawp_op :
  Dawp_op (wpOverStExc (fun _ : nat => False)
             (fun r : option (unit * nat) => r = Some (tt, 100))) :=
  exist _ progA
    (proj1 (triple_over_wpStExc (@awpStExc nat) progA _ _) progA_awp_over).

Definition progB_Dawlp :
  Dawlp (wpUnderStExc (fun _ : nat => True)
           (fun _ : option (unit * nat) => False)) :=
  exist _ progB
    (proj1 (triple_under_wpStExc (@awlpStExc nat) progB _ _) progB_awlp_under).

Definition progRet_Dawlp_op : Dawlp_op (wpOverStExc preEq0 postEq0) :=
  exist _ progRet
    (proj1 (triple_over_wpStExc (@awlpStExc nat) progRet _ _)
       progRet_awlp_over).

(** The operations type a program built by [ret] and [bind] at the index
    built the same way. *)
Definition ret_Ddwp : @Ddwp nat unit (ret tt) :=
  DM_ret (@dwpStExc nat) (@ordWStExc nat) tt.

Definition put_get_Dawp :
  @Dawp nat nat (bind (awpStExc (put 42)) (fun _ => awpStExc get)) :=
  DM_bind (@awpStExc nat) (@ordWStExc nat)
    (DM_lift (@awpStExc nat) (@ordWStExc nat) (put 42))
    (fun _ => DM_lift (@awpStExc nat) (@ordWStExc nat) get).

(* ================================================================= *)
(** * SP: ASP [Over] and DSLP [Under]                                 *)
(* ================================================================= *)

Definition progA_Dasp :
  Dasp (aspOver (fun _ : unit * nat => True)
          (fun r : option (unit * nat) =>
             match r with Some (_, s') => s' >= 42 | None => False end)) :=
  exist _ progA
    (proj1 (triple_over_aspStExc (@aspStExc nat) progA _ _) progA_asp_over).

Definition progEx_Ddslp_op :
  Ddslp_op (dslpUnder (fun us : unit * nat => preEq0 (snd us))
              (fun r : option (unit * nat) => r = Some (tt, 1))) :=
  exist _ progEx
    (proj1 (triple_under_dslpStExc (@dslpStExc nat) progEx _ _)
       progEx_dslp_under).

(* ================================================================= *)
(** * ASP [Under]                                                     *)
(* ================================================================= *)

(** Typed, and saying more than the triple [progA_asp_under]: [(tt, 42)]
    is in the ASP reading of every satisfiable precondition, since every
    start state reaches it. *)
Lemma progA_asp_under_typing :
  ordASPStExc
    (aspUnder (fun _ : unit * nat => True)
       (fun r : option (unit * nat) => r = Some (tt, 42)))
    (aspStExc progA).
Proof.
  intros P' y [us [Hp [_ Hy]]]. subst y.
  exists us, (Some (Some (tt, 42))). split; [| exact (conj Hp eq_refl) ].
  exact (proj2 (progA_out (snd us) (Some (Some (tt, 42)))) (or_introl eq_refl)).
Qed.

Definition progA_Dasp_op :
  Dasp_op (aspUnder (fun _ : unit * nat => True)
             (fun r : option (unit * nat) => r = Some (tt, 42))) :=
  exist _ progA progA_asp_under_typing.

(** A triple that is not a typing.  [progloom_harder_asp_under]
    ([TriplesExamples/Withdrawal.v]) is the triple: the raise is reached
    from some positive balance.  The precondition [balance = 1] meets the
    positive balances, but the raise is not in its ASP reading: it is not
    reached from the balance [1]. *)
Theorem progloom_harder_not_Dasp_op :
  ~ ordASPStExc
      (aspUnder (fun us : unit * nat => snd us > 0)
         (fun r : option (unit * nat) => r = None))
      (aspStExc progloom_harder).
Proof.
  intro H.
  destruct (H (fun us : unit * nat => snd us = 1) None
              (ex_intro _ (tt, 1) (conj eq_refl (conj (le_n 1) eq_refl))))
    as [us [o [Ho [Hp Hoy]]]].
  subst o. cbv beta in Hp.
  destruct (proj1 (progloom_harder_out (snd us) (Some None)) Ho) as [n Hn].
  rewrite Hp in Hn. cbn in Hn. discriminate Hn.
Qed.

(* ================================================================= *)
(** * DSLP [Over]                                                     *)
(* ================================================================= *)

(** Typed, and saying more than the triple [progA_dslp_over]: [(tt, 42)]
    is outside the DSLP reading of every precondition that misses a
    balance other than [0], since every start state reaches it. *)
Lemma progA_dslp_over_typing :
  ordDSLPStExc (dslpStExc progA)
    (dslpOver (fun us : unit * nat => preEq0 (snd us))
       (fun r : option (unit * nat) => r <> Some (tt, 42))).
Proof.
  intros P' y Hd us [_ Hy].
  apply NNPP in Hy. subst y.
  exact (Hd us (Some (Some (tt, 42)))
            (proj2 (progA_out (snd us) (Some (Some (tt, 42)))) (or_introl eq_refl))
            eq_refl).
Qed.

Definition progA_Ddslp :
  Ddslp (dslpOver (fun us : unit * nat => preEq0 (snd us))
           (fun r : option (unit * nat) => r <> Some (tt, 42))) :=
  exist _ progA progA_dslp_over_typing.

(** A triple that is not a typing: every result all of whose start states
    have balance [0] is a normal return, because the raise is reached from
    the balance [2]. *)
Theorem progloom_harder_dslp_over :
  triple (@dslpStExc nat) progloom_harder Over
    (fun balance => balance = 0) (fun r => r <> None).
Proof.
  intros r Hd E. subst r.
  assert (H2 : outStExc progloom_harder 2 (Some None)).
  { apply (proj2 (progloom_harder_out 2 _)). exists 0. reflexivity. }
  pose proof (Hd (tt, 2) (Some None) H2 eq_refl) as E2. cbn in E2. discriminate E2.
Qed.

(** But it is not a typing: the precondition [balance <> 1] misses a
    balance other than [0], and the raise is in its DSLP reading, since it
    is not reached from the balance [1]. *)
Theorem progloom_harder_not_Ddslp :
  ~ ordDSLPStExc (dslpStExc progloom_harder)
      (dslpOver (fun us : unit * nat => snd us = 0)
         (fun r : option (unit * nat) => r <> None)).
Proof.
  intro H.
  assert (Hd : getDSLPArr (dslpStExc progloom_harder)
                 (fun us : unit * nat => snd us <> 1) None).
  { intros us o Ho Hoy E. subst o.
    destruct (proj1 (progloom_harder_out (snd us) (Some None)) Ho) as [n Hn].
    rewrite E in Hn. cbn in Hn. discriminate Hn. }
  refine (H (fun us : unit * nat => snd us <> 1) None Hd (tt, 1) _ eq_refl).
  split.
  - intro E. cbn in E. discriminate E.
  - intro Hn. exact (Hn eq_refl).
Qed.

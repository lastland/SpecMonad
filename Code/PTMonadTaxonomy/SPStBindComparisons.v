(** State bind formulas and monotone SP transformer comparisons. *)

From ExtLib Require Import Monad.
From Incorrectness.SP Require Import
  ASPMonad DSLPMonad DSPMonad ASLPMonad RawSP.
From Incorrectness.PTMonadTaxonomy Require Import
  MonotoneSPSt.

Local Obligation Tactic := idtac.

(** Reading an [ASPSt] arrow as a monotone stateful predicate transformer
    identifies its bind with the angelic bind of [SPStMonotone]. *)
Section ASPStMonotoneBind.
  Context {S : Type}.

  #[program] Definition asSPStMon {A} (m : ASPSt S A) : SPStMonotone.SPStMon S A :=
    getASPSt m.
  Next Obligation.
    unfold SPStMonotone.SPStMonotone. intros; eapply getASPSt_mono; eassumption.
  Qed.

  Lemma bindASPSt_angelic {A B}
      (m : ASPSt S A) (k : A -> ASPSt S B) pre (r : B * S) :
    getASPSt (bindASPSt m k) pre r <->
    proj1_sig (SPStMonotone.AngelicMonotone.bindP
      (asSPStMon m) (fun a => asSPStMon (k a))) pre r.
  Proof.
    rewrite getASPSt_bind_formula.
    change (proj1_sig (SPStMonotone.AngelicMonotone.bindP
              (asSPStMon m) (fun a => asSPStMon (k a))) pre r)
      with (exists a si, getASPSt m pre (a, si) /\ getASPSt (k a) (fun s' => s' = si) r).
    split.
    - intros [a H].
      assert (Hj : getASPArr (k a)
                     (fun p => exists i : { s' | getASPSt m pre (a, s') }, snd p = proj1_sig i)
                     r).
      { revert H. apply getASPArr_mono. intros p Hp. exists (exist _ (snd p) Hp). reflexivity. }
      apply (getASPArr_exists (k a)
               (fun (i : { s' | getASPSt m pre (a, s') }) (p : unit * S) => snd p = proj1_sig i)
               r) in Hj.
      destruct Hj as [[s' Hs'] Hk]. exists a, s'. exact (conj Hs' Hk).
    - intros [a [s' [Hm Hk]]]. exists a.
      revert Hk. apply getASPSt_mono. intros s ->. exact Hm.
  Qed.
End ASPStMonotoneBind.

Section ASPStExcMonotoneBind.
  Context {S : Type}.

  #[program] Definition successASPStExc {A} (m : ASPStExc S A)
    : SPStMonotone.SPStMon S A :=
    fun pre r => getASPStExc m pre (Some r).
  Next Obligation.
    unfold SPStMonotone.SPStMonotone. intros; eapply getASPStExc_mono; eassumption.
  Qed.

  Lemma bindASPStExc_success_angelic {A B}
      (m : ASPStExc S A) (k : A -> ASPStExc S B) pre (r : B * S) :
    getASPStExc (bindASPStExc m k) pre (Some r) <->
    proj1_sig (SPStMonotone.AngelicMonotone.bindP
      (successASPStExc m) (fun a => successASPStExc (k a))) pre r.
  Proof.
    rewrite getASPStExc_bind_formula.
    change (proj1_sig (SPStMonotone.AngelicMonotone.bindP
              (successASPStExc m) (fun a => successASPStExc (k a))) pre r)
      with (exists a si, getASPStExc m pre (Some (a, si))
                         /\ getASPStExc (k a) (fun s' => s' = si) (Some r)).
    split.
    - intros [[a H] | [Hnone _]]; [| discriminate Hnone ].
      assert (Hj : getASPArr (k a)
                     (fun p => exists i : { s' | getASPStExc m pre (Some (a, s')) },
                                 snd p = proj1_sig i)
                     (Some r)).
      { revert H. apply getASPArr_mono. intros p Hp. exists (exist _ (snd p) Hp). reflexivity. }
      apply (getASPArr_exists (k a)
               (fun (i : { s' | getASPStExc m pre (Some (a, s')) }) (p : unit * S) =>
                  snd p = proj1_sig i)
               (Some r)) in Hj.
      destruct Hj as [[s' Hs'] Hk]. exists a, s'. exact (conj Hs' Hk).
    - intros [a [s' [Hm Hk]]]. left. exists a.
      revert Hk. apply getASPStExc_mono. intros s ->. exact Hm.
  Qed.
End ASPStExcMonotoneBind.

(** The universal [DSLPSt] reading gives the demonic monotone bind. *)
Section DSLPStMonotoneBind.
  Context {S : Type}.

  #[program] Definition asDSLPStMon {A} (m : DSLPSt S A)
    : SPStMonotone.SPStMon S A := getDSLPSt m.
  Next Obligation.
    unfold SPStMonotone.SPStMonotone. intros; eapply getDSLPSt_mono; eassumption.
  Qed.

  Definition bindDSLPSt_demonic_formula {A B}
      (m : DSLPSt S A) (k : A -> DSLPSt S B) : @RawSP.SPSt S B :=
    fun pre r =>
      forall a s',
        (forall prei, getDSLPSt (k a) prei r -> prei s') ->
        getDSLPSt m pre (a, s').

  Lemma bindDSLPSt_demonic_formula_spec {A B}
      (m : DSLPSt S A) (k : A -> DSLPSt S B) pre (r : B * S) :
    getDSLPSt (bindDSLPSt m k) pre r <->
    bindDSLPSt_demonic_formula m k pre r.
  Proof.
    rewrite getDSLPSt_bind_formula.
    unfold bindDSLPSt_demonic_formula. split.
    - intros H a s' Htest. exact (Htest _ (H a)).
    - intros H a.
      assert (Hm : getDSLPArr (k a)
                     (fun p => forall i : { prei | getDSLPSt (k a) prei r }, proj1_sig i (snd p))
                     r).
      { apply (proj2 (getDSLPArr_forall (k a)
                 (fun (i : { prei | getDSLPSt (k a) prei r }) (p : unit * S) =>
                    proj1_sig i (snd p)) r)).
        intros [prei Hprei]. exact Hprei. }
      change (getDSLPArr (k a) (fun p => getDSLPSt m pre (a, snd p)) r).
      revert Hm. apply getDSLPArr_mono. intros p Hp.
      apply H. intros prei Hprei. exact (Hp (exist _ prei Hprei)).
  Qed.

  Lemma bindDSLPSt_demonic {A B}
      (m : DSLPSt S A) (k : A -> DSLPSt S B) pre (r : B * S) :
    getDSLPSt (bindDSLPSt m k) pre r <->
    proj1_sig (SPStMonotone.DemonicMonotone.bindP
      (asDSLPStMon m) (fun a => asDSLPStMon (k a))) pre r.
  Proof.
    rewrite bindDSLPSt_demonic_formula_spec.
    reflexivity.
  Qed.
End DSLPStMonotoneBind.

(** [DSPSt] and [ASLPSt] bind through their components: the angelic bind of
    the [aspOf] components and the demonic bind of the [dslpOf] components,
    met for DSP and joined for ASLP. *)
Section DSPStBind.
  Context {S : Type}.

  Lemma bindDSPSt_SPStMonotone {A B}
      (m : DSPSt S A) (k : A -> DSPSt S B) pre (r : B * S) :
    getDSPSt (bind m k) pre r <->
    proj1_sig (SPStMonotone.AngelicMonotone.bindP
      (asSPStMon (aspOfDSP m)) (fun a => asSPStMon (aspOfDSP (k a)))) pre r /\
    proj1_sig (SPStMonotone.DemonicMonotone.bindP
      (asDSLPStMon (dslpOfDSP m)) (fun a => asDSLPStMon (dslpOfDSP (k a)))) pre r.
  Proof.
    rewrite getDSPSt_bind, bindASPSt_angelic, bindDSLPSt_demonic.
    reflexivity.
  Qed.
End DSPStBind.

Section ASLPStBind.
  Context {S : Type}.

  Lemma bindASLPSt_SPStMonotone {A B}
      (m : ASLPSt S A) (k : A -> ASLPSt S B) pre (r : B * S) :
    getASLPSt (bind m k) pre r <->
    proj1_sig (SPStMonotone.AngelicMonotone.bindP
      (asSPStMon (aspOfASLP m)) (fun a => asSPStMon (aspOfASLP (k a)))) pre r \/
    proj1_sig (SPStMonotone.DemonicMonotone.bindP
      (asDSLPStMon (dslpOfASLP m)) (fun a => asDSLPStMon (dslpOfASLP (k a)))) pre r.
  Proof.
    rewrite getASLPSt_bind, bindASPSt_angelic, bindDSLPSt_demonic.
    reflexivity.
  Qed.
End ASLPStBind.

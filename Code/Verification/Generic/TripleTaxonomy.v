(** * The four SP readings of one dual pair

    The SP edges of Verscht and Kaminski's diagram (POPL 2025, Figure 10)
    hold between an ASP and a DSLP transformer that are dual ([DualArr]),
    and a DSP and an ASLP transformer that are their meet and their join,
    at arbitrary indices.  The four SP readings of one computation are such
    transformers.  The diagram itself is proved for computations with state
    in [DivNonDetSt/TriplesTaxonomy.v] and with state and exceptions in
    [DivNonDetStExc/TriplesTaxonomy.v]. *)

From Coq Require Import Classical_Prop.
From ExtLib Require Import Monad StateMonad OptionMonad.
From ITree Require Import Basics.Monad.
From Incorrectness.SP Require Import SPostArr DSPASLPArr.
From Incorrectness.PTMonadTaxonomy Require Import TransformerRelations.
From Incorrectness.PTMonadTaxonomy Require Import
  Carriers.
From Incorrectness.Verification.Generic Require Import Triple.

(* ================================================================= *)
(** * The four SP readings of one dual pair                          *)
(* ================================================================= *)

Section DualPair.
  Context {X Y : Type} (a : ASPArr X Y) (d : DSLPArr X Y)
    (u : DSPArr X Y) (l : ASLPArr X Y).

  Hypothesis Hu : forall P y, getDSP u P y <-> getASPArr a P y /\ getDSLPArr d P y.
  Hypothesis Hl : forall P y, getASLP l P y <-> getASPArr a P y \/ getDSLPArr d P y.
  Hypothesis Hd : DualArr a d.

  Lemma dsp_incl_asp : pt_incl (Forward (getDSP u)) (Forward (getASPArr a)).
  Proof. intros P y H. exact (proj1 (proj1 (Hu P y) H)). Qed.

  Lemma dsp_incl_dslp : pt_incl (Forward (getDSP u)) (Forward (getDSLPArr d)).
  Proof. intros P y H. exact (proj2 (proj1 (Hu P y) H)). Qed.

  Lemma asp_incl_aslp : pt_incl (Forward (getASPArr a)) (Forward (getASLP l)).
  Proof. intros P y H. exact (proj2 (Hl P y) (or_introl H)). Qed.

  Lemma dslp_incl_aslp : pt_incl (Forward (getDSLPArr d)) (Forward (getASLP l)).
  Proof. intros P y H. exact (proj2 (Hl P y) (or_intror H)). Qed.

  (** The duality is the contrapositive from DSLP to ASP; the converse is
      classical, and so are the two between DSP and ASLP. *)
  Lemma dslp_contra_asp :
    pt_contra (Forward (getDSLPArr d)) (Forward (getASPArr a)).
  Proof. exact Hd. Qed.

  Lemma asp_contra_dslp :
    pt_contra (Forward (getASPArr a)) (Forward (getDSLPArr d)).
  Proof. exact (Contrapositive_sym (dslpMono d) (aspMono a) Hd). Qed.

  Lemma dsp_contra_aslp :
    pt_contra (Forward (getDSP u)) (Forward (getASLP l)).
  Proof.
    intros P y.
    rewrite (Hu P y), (Hl (fun x => ~ P x) y), (asp_contra_dslp P y), (Hd P y).
    split.
    - intros [Hnd Hna] [Ha | Hd']; [ exact (Hna Ha) | exact (Hnd Hd') ].
    - intro Hn. split; intro H; apply Hn; [ right | left ]; exact H.
  Qed.

  Lemma aslp_contra_dsp :
    pt_contra (Forward (getASLP l)) (Forward (getDSP u)).
  Proof.
    exact (Contrapositive_sym (dspMono u) (aslpMono l) dsp_contra_aslp).
  Qed.
End DualPair.

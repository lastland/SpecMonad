(** * The ASP specification monads

    Three specification monads, all at input [unit]:

      [ASP]        = [ASPArr unit]                          (* SP        *)
      [ASPSt S]    = [stateArrT S ASPArr unit]              (* SP^St     *)
      [ASPStExc S] = [stateArrT S (optionArrT ASPArr) unit] (* SP^StExc  *)

    Fixing the input at [unit] gives a SPECIFICATION MONAD in each case: a
    monad ([MonadLawsE]) whose refinement order is a preorder for which
    [bind] is monotone in both arguments ([OrderedMonad],
    [Lib/Monad/OrderedMonad.v]).

    The [MonadLawsE] instances are [MonadLawsE_Arrow] ([Lib/Arrow/ArrowMonad.v])
    at the arrow and at its two transformer stacks.  The orders are not
    generic -- [bind] monotonicity is proved below from the readings of
    [bind]: (ang), (ang-st), and the analogue of (ang-st) with exceptions.

    [SP/SPostArr.v] owns the binary carrier, operations and laws. This
    module re-exports that infrastructure and fixes the input for unary
    specifications, runners and refinement orders.

    The carriers of [stateT S ASP] and [ASPSt S] are isomorphic, and the
    isomorphism is one of ordered monads ([toArrowASPState_morphism],
    [fromArrowASPState_morphism], [ordASPStateT_toArrowASPState]).

    The last part of the file defines the stateless monad directly, with no
    arrow, as [ASPSP], and shows that it is [ASP]. It then connects Maillard's
    [SPM.SPost] to [ASP], proves its healthiness, and gives a counterexample
    to top preservation. *)

From Coq Require Import Morphisms RelationClasses Setoid.
From ExtLib Require Import Monad StateMonad.
From ITree Require Import Basics.Monad.
From Incorrectness.Lib.Arrow Require Import Arrow OptionArrowT StateArrowT.
From Incorrectness.Lib.Monad Require Import OrderedMonad TransformerLaws.
From Incorrectness.Lib.Arrow Require Import ArrowMonad.
From Incorrectness.SP Require Export SPostArr.
(* ================================================================= *)
(** ** [ASP = ASPArr unit]: a specification monad                *)
(* ================================================================= *)

(** [ret_arrow] / [bind_arrow] ([Lib/Arrow/ArrowMonad.v]) at input [unit], ordered by
    pointwise implication. *)

Section ASP.

  Definition ASP (A : Type) : Type := ASPArr unit A.

  Definition retASP {A} (a : A) : ASP A := @ret_arrow ASPArr _ unit A a.

  Definition bindASP {A B} (m : ASP A) (k : A -> ASP B) : ASP B :=
    @bind_arrow ASPArr _ _ unit A B m k.

  #[global] Instance Monad_ASP : Monad ASP :=
    {| ret := @retASP ; bind := @bindASP |}.

  #[global] Instance Eq1_ASP : Eq1 ASP := fun A => @ASPArr_eq unit A.

  #[global] Instance Eq1Equivalence_ASP : @Eq1Equivalence ASP _ Eq1_ASP :=
    fun A => ASPArr_eq_Equivalence.

  #[global] Instance MonadLawsE_ASP : @MonadLawsE ASP Eq1_ASP _ :=
    @MonadLawsE_Arrow ASPArr _ _ _ _ _ unit.

  (** Refinement: FORWARD pointwise implication, as for the SP monads. *)
  Definition ordASP {A} (m1 m2 : ASP A) : Prop :=
    forall P a, getASPArr m1 P a -> getASPArr m2 P a.

  #[global] Instance ordASP_PreOrder {A} : PreOrder (@ordASP A).
  Proof.
    constructor.
    - intros m P a H. exact H.
    - intros m1 m2 m3 H1 H2 P a H. exact (H2 P a (H1 P a H)).
  Qed.

End ASP.

(* ================================================================= *)
(** ** [ASPSt S]: the state stack, again a specification monad   *)
(* ================================================================= *)

Section ASPSt.
  Variable S : Type.

  Definition ASPSt (A : Type) : Type := stateArrT S ASPArr unit A.

  Definition retASPSt {A} (a : A) : ASPSt A :=
    @ret_arrow (stateArrT S ASPArr) _ unit A a.

  Definition bindASPSt {A B} (m : ASPSt A) (k : A -> ASPSt B) : ASPSt B :=
    @bind_arrow (stateArrT S ASPArr) _ _ unit A B m k.

  #[global] Instance Monad_ASPSt : Monad ASPSt :=
    {| ret := @retASPSt ; bind := @bindASPSt |}.

  #[global] Instance Eq1_ASPSt : Eq1 ASPSt := fun A => @ASPArr_eq (unit * S) (A * S).

  #[global] Instance Eq1Equivalence_ASPSt : @Eq1Equivalence ASPSt _ Eq1_ASPSt :=
    fun A => ASPArr_eq_Equivalence.

  #[global] Instance MonadLawsE_ASPSt : @MonadLawsE ASPSt Eq1_ASPSt _ :=
    @MonadLawsE_Arrow (stateArrT S ASPArr) _ _ _ _ _ unit.

  Definition ordASPSt {A} (m1 m2 : ASPSt A) : Prop :=
    forall P r, getASPArr m1 P r -> getASPArr m2 P r.

  #[global] Instance ordASPSt_PreOrder {A} : PreOrder (@ordASPSt A).
  Proof.
    constructor.
    - intros m P r H. exact H.
    - intros m1 m2 m3 H1 H2 P r H. exact (H2 P r (H1 P r H)).
  Qed.

End ASPSt.

(* ================================================================= *)
(** ** [ASPStExc S]: the state-and-exception stack               *)
(* ================================================================= *)

Section ASPStExc.
  Variable S : Type.

  Definition ASPStExc (A : Type) : Type := stateArrT S (optionArrT ASPArr) unit A.

  Definition retASPStExc {A} (a : A) : ASPStExc A :=
    @ret_arrow (stateArrT S (optionArrT ASPArr)) _ unit A a.

  Definition bindASPStExc {A B} (m : ASPStExc A) (k : A -> ASPStExc B)
    : ASPStExc B :=
    @bind_arrow (stateArrT S (optionArrT ASPArr)) _ _ unit A B m k.

  #[global] Instance Monad_ASPStExc : Monad ASPStExc :=
    {| ret := @retASPStExc ; bind := @bindASPStExc |}.

  #[global] Instance Eq1_ASPStExc : Eq1 ASPStExc :=
    fun A => @ASPArr_eq (unit * S) (option (A * S)).

  #[global] Instance Eq1Equivalence_ASPStExc
    : @Eq1Equivalence ASPStExc _ Eq1_ASPStExc :=
    fun A => ASPArr_eq_Equivalence.

  #[global] Instance MonadLawsE_ASPStExc
    : @MonadLawsE ASPStExc Eq1_ASPStExc _ :=
    @MonadLawsE_Arrow (stateArrT S (optionArrT ASPArr)) _ _ _ _ _ unit.

  Definition ordASPStExc {A} (m1 m2 : ASPStExc A) : Prop :=
    forall P o, getASPArr m1 P o -> getASPArr m2 P o.

  #[global] Instance ordASPStExc_PreOrder {A} : PreOrder (@ordASPStExc A).
  Proof.
    constructor.
    - intros m P o H. exact H.
    - intros m1 m2 m3 H1 H2 P o H. exact (H2 P o (H1 P o H)).
  Qed.

End ASPStExc.

(* ================================================================= *)
(** ** Reading the three monads at a SHARED precondition             *)
(* ================================================================= *)

(** The arrows take a precondition on their whole input, [unit] or
    [unit * S]; the SP monads of this directory take one on [S] alone.  The
    two agree, since [unit] has one element, and this section provides the
    monad-shaped interface: the reading [getASP*] at a shared precondition,
    the readings of [ret] and [bind], and the facts the carrier conditions
    supply -- congruence, monotonicity, strictness.  It is what a client of
    [ASPMonad.v] needs in order to use these monads instead. *)

Section Readings.

  Definition getASP {A} (w : ASP A) (p : Prop) (a : A) : Prop :=
    getASPArr w (fun _ => p) a.

  (** At input [unit] the precondition factors out as a conjunct:
      disjunctivity at the constant family indexed by the proofs of [p],
      which is empty exactly when [p] is false. *)
  Lemma getASP_singleton {A} (w : ASP A) p a : getASP w p a <-> p /\ getASP w True a.
  Proof.
    unfold getASP.
    transitivity (getASPArr w (fun _ => exists _ : p, True) a).
    - apply getASPArr_ext_iff. intros _.
      split; [ intro Hp; exists Hp; exact I | intros [Hp _]; exact Hp ].
    - rewrite (getASPArr_exists w (fun (_ : p) (_ : unit) => True) a). split.
      + intros [Hp H]. exact (conj Hp H).
      + intros [Hp H]. exists Hp. exact H.
  Qed.

  Lemma getASP_mono {A} (w : ASP A) (p q : Prop) a : (p -> q) -> getASP w p a -> getASP w q a.
  Proof. intro Hpq. unfold getASP. apply getASPArr_mono. intros _. exact Hpq. Qed.

  Lemma getASP_bot {A} (w : ASP A) a : ~ getASP w False a.
  Proof. exact (getASPArr_strict w a). Qed.

  Lemma getASP_ret {A} (x : A) p a : getASP (retASP x) p a <-> p /\ x = a.
  Proof.
    unfold getASP, retASP, ret_arrow. cbn.
    split; [ intros [_ H]; exact H | intro H; exists tt; exact H ].
  Qed.

  (** (ang): [bind] hands the postcondition of [m] to the continuation as
      its precondition. *)
  Lemma getASP_bind {A B} (m : ASP A) (k : A -> ASP B) p b :
    getASP (bindASP m k) p b <-> exists a, getASP (k a) (getASP m p a) b.
  Proof.
    unfold getASP.
    etransitivity; [ exact (@bind_arrow_unit ASPArr _ _ _ _ _ A B m k (fun _ => p) b) |].
    cbn. split.
    - intros (f & [] & (a & Hm & E) & Hf). injection E as <-.
      exists a. apply getASP_singleton. split; [ exact Hm |].
      revert Hf. apply getASPArr_mono. intros _ _. exact I.
    - intros [a H]. apply getASP_singleton in H. destruct H as [Hm Hk].
      exists (k a), tt. split; [ exists a; split; [ exact Hm | reflexivity ] |].
      revert Hk. apply getASPArr_mono. intros [] _. reflexivity.
  Qed.

  Lemma eq1_ASP_get {A} (m n : ASP A) :
    eq1 m n <-> (forall p a, getASP m p a <-> getASP n p a).
  Proof.
    split.
    - intros H p a. apply H.
    - intros H P a. unfold eq1, Eq1_ASP, ASPArr_eq.
      transitivity (getASP m (P tt) a); [ apply getASPArr_ext_iff; intros []; reflexivity |].
      rewrite H. apply getASPArr_ext_iff. intros []. reflexivity.
  Qed.

  Lemma ordASP_get {A} (m n : ASP A) :
    ordASP m n <-> (forall p a, getASP m p a -> getASP n p a).
  Proof.
    split.
    - intros H p a. apply H.
    - intros H P a HP.
      apply (getASPArr_ext n (fun _ => P tt) P a); [ intros []; reflexivity |].
      apply (H (P tt)). apply (getASPArr_ext m P (fun _ => P tt) a);
        [ intros []; reflexivity | exact HP ].
  Qed.

  (* ---- the state stack ---- *)

  Variable S : Type.

  Definition getASPSt {A} (w : ASPSt S A) (pre : S -> Prop) (r : A * S) : Prop :=
    getASPArr w (fun p => pre (snd p)) r.

  Lemma getASPSt_cong {A} (w : ASPSt S A) (P Q : S -> Prop) r :
    (forall s, P s <-> Q s) -> (getASPSt w P r <-> getASPSt w Q r).
  Proof.
    intro H. unfold getASPSt. apply getASPArr_ext_iff. intros [[] s]. apply H.
  Qed.

  Lemma getASPSt_mono {A} (w : ASPSt S A) (P Q : S -> Prop) r :
    (forall s, P s -> Q s) -> getASPSt w P r -> getASPSt w Q r.
  Proof. intro H. unfold getASPSt. apply getASPArr_mono. intro x. apply H. Qed.

  Lemma getASPSt_bot {A} (w : ASPSt S A) r : ~ getASPSt w (fun _ => False) r.
  Proof. exact (getASPArr_strict w r). Qed.

  Lemma getASPSt_ret {A} (x : A) pre r :
    getASPSt (retASPSt S x) pre r <-> exists s, pre s /\ r = (x, s).
  Proof.
    unfold getASPSt, retASPSt, ret_arrow. cbn. split.
    - intros [[u s] [Hp E]]. exists s. split; [ exact Hp | symmetry; exact E ].
    - intros [s [Hp ->]]. exists (tt, s). split; [ exact Hp | reflexivity ].
  Qed.

  (** (ang-st): the continuation's precondition is the postcondition [m]
      produces at [a], as a predicate on the intermediate state. *)
  Lemma getASPSt_bind_formula {A B} (m : ASPSt S A) (k : A -> ASPSt S B) pre r :
    getASPSt (bindASPSt S m k) pre r
    <-> exists a, getASPSt (k a) (fun s' => getASPSt m pre (a, s')) r.
  Proof.
    unfold getASPSt.
    etransitivity;
      [ exact (@bind_arrow_unit (stateArrT S ASPArr) _ _ _ _ _ A B m k
                 (fun p => pre (snd p)) r) |].
    cbn. split.
    - intros (f & [u s] & (((g & u') & s') & ((a & s'') & Hm & E1) & E0) & Hf).
      cbn in E0, E1. injection E1 as <- <- <-. injection E0 as <- <- <-.
      exists a. revert Hf. apply getASPArr_mono. intros x ->. exact Hm.
    - intros [a H].
      assert (Hx : getASPArr (k a)
                     (fun p => exists i : {s : S & getASPArr m (fun p0 => pre (snd p0)) (a, s)},
                        p = (tt, projT1 i)) r).
      { revert H. apply getASPArr_mono. intros [[] s] Hm. exists (existT _ s Hm). reflexivity. }
      apply (getASPArr_exists (k a) (fun i p => p = (tt, projT1 i)) r) in Hx.
      destruct Hx as [[s Hm] Hk]. cbn in Hk.
      exists (k a), (tt, s). split; [| exact Hk ].
      exists (k a, tt, s). split; [ exists (a, s); split; [ exact Hm | reflexivity ] | reflexivity ].
  Qed.

  Lemma eq1_ASPSt_get {A} (m n : ASPSt S A) :
    eq1 m n <-> (forall pre r, getASPSt m pre r <-> getASPSt n pre r).
  Proof.
    split.
    - intros H pre r. apply H.
    - intros H P r. unfold eq1, Eq1_ASPSt, ASPArr_eq.
      transitivity (getASPSt m (fun s => P (tt, s)) r);
        [ apply getASPArr_ext_iff; intros [[] s]; reflexivity |].
      rewrite H. apply getASPArr_ext_iff. intros [[] s]. reflexivity.
  Qed.

  Definition ordASPStAt {A} (pre : S -> Prop) (m n : ASPSt S A) : Prop :=
    forall r, getASPSt m pre r -> getASPSt n pre r.

  Lemma ordASPSt_get {A} (m n : ASPSt S A) :
    ordASPSt S m n <-> (forall pre r, getASPSt m pre r -> getASPSt n pre r).
  Proof.
    split.
    - intros H pre r. apply H.
    - intros H P r HP.
      apply (getASPArr_ext n (fun p => P (tt, snd p)) P r);
        [ intros [[] s]; reflexivity |].
      apply (H (fun s => P (tt, s))). apply (getASPArr_ext m P (fun p => P (tt, snd p)) r);
        [ intros [[] s]; reflexivity | exact HP ].
  Qed.

  (* ---- the state-and-exception stack ---- *)

  Definition getASPStExc {A} (w : ASPStExc S A) (pre : S -> Prop) (r : option (A * S))
    : Prop := getASPArr w (fun p => pre (snd p)) r.

  Lemma getASPStExc_cong {A} (w : ASPStExc S A) (P Q : S -> Prop) r :
    (forall s, P s <-> Q s) -> (getASPStExc w P r <-> getASPStExc w Q r).
  Proof.
    intro H. unfold getASPStExc. apply getASPArr_ext_iff. intros [[] s]. apply H.
  Qed.

  Lemma getASPStExc_mono {A} (w : ASPStExc S A) (P Q : S -> Prop) r :
    (forall s, P s -> Q s) -> getASPStExc w P r -> getASPStExc w Q r.
  Proof. intro H. unfold getASPStExc. apply getASPArr_mono. intro x. apply H. Qed.

  Lemma getASPStExc_bot {A} (w : ASPStExc S A) r : ~ getASPStExc w (fun _ => False) r.
  Proof. exact (getASPArr_strict w r). Qed.

  Lemma getASPStExc_ret {A} (x : A) pre r :
    getASPStExc (retASPStExc S x) pre r <-> exists s, pre s /\ r = Some (x, s).
  Proof.
    unfold getASPStExc, retASPStExc, ret_arrow. cbn. split.
    - intros [[u s] [Hp E]]. exists s. split; [ exact Hp | symmetry; exact E ].
    - intros [s [Hp ->]]. exists (tt, s). split; [ exact Hp | reflexivity ].
  Qed.

  (** The analogue of (ang-st) with exceptions: the continuation runs on the
      normal outcomes of [m], and an exception of [m] is passed on. *)
  Lemma getASPStExc_bind_formula {A B} (m : ASPStExc S A) (k : A -> ASPStExc S B) pre r :
    getASPStExc (bindASPStExc S m k) pre r <->
    (exists a, getASPStExc (k a) (fun s' => getASPStExc m pre (Some (a, s'))) r)
    \/ (r = None /\ getASPStExc m pre None).
  Proof.
    unfold getASPStExc.
    etransitivity;
      [ exact (@bind_arrow_unit (stateArrT S (optionArrT ASPArr)) _ _ _ _ _ A B m k
                 (fun p => pre (snd p)) r) |].
    cbn. split.
    - intros [[o | []] [H <-]]; cbn in H |- *.
      + destruct H as [[o' | []] [H <-]]; cbn in H |- *.
        * destruct H as [[o'' | []] [H <-]]; cbn in H |- *.
          -- left.
             destruct H as (g & z & (x0 & (x1 & (x2 & ([a s] & ([x4|] & Hm & E4) & E3) & E2)
                                         & E1) & E0) & Hg);
               cbn in E4; [| discriminate E4 ].
             injection E4 as ->. subst x2. cbn in E2. injection E2 as <-. subst x0. cbn in E0.
             injection E0 as <- <-. exists a. revert Hg. apply getASPArr_mono.
             intros p ->. exact Hm.
          -- destruct H as (x0 & (x1 & _ & <-) & E). discriminate E.
        * destruct H as (x0 & (x1 & _ & <-) & E). discriminate E.
      + right. destruct H as ([x|] & Hm & E); [ discriminate E | split; [ reflexivity | exact Hm ] ].
    - intros [[a H] | [-> Hm]].
      + assert (Hx : getASPArr (k a)
                       (fun p => exists i : {s : S & getASPArr m (fun p0 => pre (snd p0))
                                                       (Some (a, s))},
                          p = (tt, projT1 i)) r).
        { revert H. apply getASPArr_mono. intros [[] s] Hm. exists (existT _ s Hm). reflexivity. }
        apply (getASPArr_exists (k a) (fun i p => p = (tt, projT1 i)) r) in Hx.
        destruct Hx as [[s Hm] Hk]. cbn in Hk.
        exists (inl r). split; [| reflexivity ]. cbn.
        exists (inl r). split; [| reflexivity ]. cbn.
        exists (inl r). split; [| reflexivity ]. cbn.
        exists (k a), (tt, s). split; [| exact Hk ].
        exists (Some (k a, (tt, s))). split; [| reflexivity ].
        exists (k a, tt, s). split; [| reflexivity ].
        exists (Some (k a, tt, s)). split; [| reflexivity ].
        exists (a, s). split; [| reflexivity ].
        exists (Some (a, s)). split; [ exact Hm | reflexivity ].
      + exists (inr tt). split; [| reflexivity ]. cbn.
        exists None. split; [ exact Hm | reflexivity ].
  Qed.

  Lemma eq1_ASPStExc_get {A} (m n : ASPStExc S A) :
    eq1 m n <-> (forall pre r, getASPStExc m pre r <-> getASPStExc n pre r).
  Proof.
    split.
    - intros H pre r. apply H.
    - intros H P r. unfold eq1, Eq1_ASPStExc, ASPArr_eq.
      transitivity (getASPStExc m (fun s => P (tt, s)) r);
        [ apply getASPArr_ext_iff; intros [[] s]; reflexivity |].
      rewrite H. apply getASPArr_ext_iff. intros [[] s]. reflexivity.
  Qed.

  Definition ordASPStExcAt {A} (pre : S -> Prop) (m n : ASPStExc S A) : Prop :=
    forall r, getASPStExc m pre r -> getASPStExc n pre r.

  Lemma ordASPStExc_get {A} (m n : ASPStExc S A) :
    ordASPStExc S m n <-> (forall pre r, getASPStExc m pre r -> getASPStExc n pre r).
  Proof.
    split.
    - intros H pre r. apply H.
    - intros H P r HP.
      apply (getASPArr_ext n (fun p => P (tt, snd p)) P r);
        [ intros [[] s]; reflexivity |].
      apply (H (fun s => P (tt, s))). apply (getASPArr_ext m P (fun p => P (tt, snd p)) r);
        [ intros [[] s]; reflexivity | exact HP ].
  Qed.

End Readings.

Arguments getASPSt {S} {A}.
Arguments getASPStExc {S} {A}.
Arguments ordASPSt {S} {A}.
Arguments ordASPStExc {S} {A}.
Arguments ordASPStAt {S} {A}.
Arguments ordASPStExcAt {S} {A}.
Arguments retASPSt {S} {A}.
Arguments bindASPSt {S} {A} {B}.
Arguments retASPStExc {S} {A}.
Arguments bindASPStExc {S} {A} {B}.

(* ================================================================= *)
(** ** Refinement is monotone under [bind]                           *)
(* ================================================================= *)

(** By (ang), (ang-st) and the analogue of (ang-st) with exceptions, the
    prefix enters [bind] only through the continuation's precondition, and
    the continuation is monotone in its precondition. *)

#[global] Instance OrderedMonad_ASP : OrderedMonad ASP (@ordASP).
Proof.
  constructor.
  - intro A. exact ordASP_PreOrder.
  - intros A m1 m2 H P a. unfold eq1, Eq1_ASP, ASPArr_eq in H. apply H.
  - intros A B m1 m2 Hm k1 k2 Hk. apply ordASP_get. intros p b H.
    apply (proj1 (getASP_bind m1 k1 p b)) in H. destruct H as [a H].
    apply (proj2 (getASP_bind m2 k2 p b)). exists a.
    apply (proj1 (ordASP_get _ _) (Hk a)). revert H. apply getASP_mono.
    exact (proj1 (ordASP_get _ _) Hm p a).
Qed.

Section OrderedStacks.
  Variable S : Type.

  #[global] Instance OrderedMonad_ASPSt : OrderedMonad (ASPSt S) (@ordASPSt S).
  Proof.
    constructor.
    - intro A. exact (ordASPSt_PreOrder S).
    - intros A m1 m2 H P r. unfold eq1, Eq1_ASPSt, ASPArr_eq in H. apply H.
    - intros A B m1 m2 Hm k1 k2 Hk. apply ordASPSt_get. intros pre r H.
      apply (proj1 (getASPSt_bind_formula S m1 k1 pre r)) in H. destruct H as [a H].
      apply (proj2 (getASPSt_bind_formula S m2 k2 pre r)). exists a.
      apply (proj1 (ordASPSt_get S _ _) (Hk a)). revert H. apply getASPSt_mono.
      intro s'. exact (proj1 (ordASPSt_get S _ _) Hm pre (a, s')).
  Qed.

  #[global] Instance OrderedMonad_ASPStExc : OrderedMonad (ASPStExc S) (@ordASPStExc S).
  Proof.
    constructor.
    - intro A. exact (ordASPStExc_PreOrder S).
    - intros A m1 m2 H P o. unfold eq1, Eq1_ASPStExc, ASPArr_eq in H. apply H.
    - intros A B m1 m2 Hm k1 k2 Hk. apply ordASPStExc_get. intros pre r H.
      apply (proj1 (getASPStExc_bind_formula S m1 k1 pre r)) in H.
      apply (proj2 (getASPStExc_bind_formula S m2 k2 pre r)).
      destruct H as [[a H] | [E H]].
      + left. exists a.
        apply (proj1 (ordASPStExc_get S _ _) (Hk a)). revert H. apply getASPStExc_mono.
        intro s'. exact (proj1 (ordASPStExc_get S _ _) Hm pre (Some (a, s'))).
      + right. split; [ exact E | exact (proj1 (ordASPStExc_get S _ _) Hm pre None H) ].
  Qed.
End OrderedStacks.

(* ================================================================= *)
(** ** Readings through relations and singleton preconditions        *)
(* ================================================================= *)

Section RelationalReadings.
  Variable S : Type.

  Lemma aspRel_retASP {A} (x : A) i a : aspRel (retASP x) i a <-> x = a.
  Proof. apply aspRel_pure. Qed.

  Lemma aspRel_bindASP {A B} (m : ASP A) (k : A -> ASP B) i b :
    aspRel (bindASP m k) i b <-> exists a, aspRel m i a /\ aspRel (k a) i b.
  Proof. apply aspRel_bind. Qed.

  Definition aspOfRelSt {A} (R : S -> A * S -> Prop) : ASPSt S A :=
    ofRelASPArr (fun p r => R (snd p) r).

  Lemma getASPSt_of {A} (R : S -> A * S -> Prop) pre r :
    getASPSt (aspOfRelSt R) pre r <-> exists s, pre s /\ R s r.
  Proof.
    unfold getASPSt, aspOfRelSt, ofRelASPArr. cbn. split.
    - intros [[[] s] [Hp HR]]. exists s. exact (conj Hp HR).
    - intros [s [Hp HR]]. exists (tt, s). exact (conj Hp HR).
  Qed.

  Lemma getASPSt_singleton {A} (w : ASPSt S A) pre r :
    getASPSt w pre r <-> exists s0, pre s0 /\ getASPSt w (fun s => s = s0) r.
  Proof.
    unfold getASPSt. split.
    - intro H. apply (proj1 (get_aspRel _ _ _)) in H. destruct H as [[[] s0] [Hp Hr]].
      exists s0. split; [ exact Hp |]. apply (proj2 (get_aspRel _ _ _)).
      exists (tt, s0). cbn. auto.
    - intros [s0 [Hp H]]. apply (proj1 (get_aspRel _ _ _)) in H.
      destruct H as [[[] s] [Hs Hr]]. cbn in Hs. subst s.
      apply (proj2 (get_aspRel _ _ _)). exists (tt, s0). cbn. auto.
  Qed.

  Lemma getASPSt_bind {A B} (m : ASPSt S A) (k : A -> ASPSt S B) pre r :
    getASPSt (bindASPSt m k) pre r <->
    exists a s', getASPSt m pre (a, s') /\ getASPSt (k a) (fun t => t = s') r.
  Proof.
    unfold getASPSt in *. split.
    - intro H. apply (proj1 (get_aspRel _ _ _)) in H. destruct H as [[[] s] [Hp H]].
      apply aspRelS_bind in H. destruct H as [a [s' [Hm Hk]]].
      exists a, s'. split; apply (proj2 (get_aspRel _ _ _));
        [ exists (tt, s) | exists (tt, s') ]; cbn; auto.
    - intros [a [s' [Hm Hk]]].
      apply (proj1 (get_aspRel _ _ _)) in Hm. destruct Hm as [[[] s] [Hp Hm]].
      apply (proj1 (get_aspRel _ _ _)) in Hk. destruct Hk as [[[] s''] [Hs Hk]].
      cbn in Hs. subst s''. apply (proj2 (get_aspRel _ _ _)).
      exists (tt, s). split; [ exact Hp |]. apply aspRelS_bind. exists a, s'. auto.
  Qed.

  Lemma getASPStExc_bind {A B} (m : ASPStExc S A) (k : A -> ASPStExc S B) pre r :
    getASPStExc (bindASPStExc m k) pre r <->
    (exists a s', getASPStExc m pre (Some (a, s')) /\
                  getASPStExc (k a) (fun t => t = s') r)
    \/ (r = None /\ getASPStExc m pre None).
  Proof.
    unfold getASPStExc in *. split.
    - intro H. apply (proj1 (get_aspRel _ _ _)) in H. destruct H as [[[] s] [Hp H]].
      apply aspRelE_bind in H. destruct H as [[[a s']|] [Hm Hk]].
      + left. exists a, s'. split; apply (proj2 (get_aspRel _ _ _));
          [ exists (tt, s) | exists (tt, s') ]; cbn; auto.
      + right. split; [ exact Hk |]. apply (proj2 (get_aspRel _ _ _)).
        exists (tt, s). cbn. auto.
    - intros [[a [s' [Hm Hk]]] | [-> Hm]].
      + apply (proj1 (get_aspRel _ _ _)) in Hm. destruct Hm as [[[] s] [Hp Hm]].
        apply (proj1 (get_aspRel _ _ _)) in Hk. destruct Hk as [[[] s''] [Hs Hk]].
        cbn in Hs. subst s''. apply (proj2 (get_aspRel _ _ _)).
        exists (tt, s). split; [ exact Hp |].
        apply aspRelE_bind. exists (Some (a, s')). auto.
      + apply (proj1 (get_aspRel _ _ _)) in Hm. destruct Hm as [[[] s] [Hp Hm]].
        apply (proj2 (get_aspRel _ _ _)). exists (tt, s). split; [ exact Hp |].
        apply aspRelE_bind. exists None. auto.
  Qed.
End RelationalReadings.

Arguments aspOfRelSt {S} {A}.

(* ================================================================= *)
(** * The directly defined monad [ASPSP]                              *)
(* ================================================================= *)

(** [ASP] above comes from the arrow [ASPArr] at input [unit].  Without
    state the same monad can be written down directly, with no arrow.  A
    transformer takes one proposition as its precondition,

      [SPPure A = Prop -> A -> Prop]

    and the healthy ones factor that precondition out as a conjunct
    ([Singleton]).  At a [Prop] precondition this is the same as strict and
    disjunctive ([join_iff_singleton]), and as monotone with the
    precondition as codomain ([monotone_codomain_iff_singleton]).  [retASPSP] and
    [bindASPSP] are the forward transformer's: [bind] hands the
    postcondition of the prefix to the continuation as its precondition.

    [ASPSP] and [ASP] are the same monad: [aspsp_to_asp] and [asp_to_aspsp]
    are mutually inverse, preserve [ret] and [bind], and carry the orders to
    each other. *)

From Coq Require Import PropExtensionality Classical_Prop.
From Incorrectness.SP Require Import SPostMonad RawSP.

Section PureASPMonad.
  Definition JoinPreserving {A} (w : SPPure A) : Prop :=
    Strict w /\ Disjunctive w.

  Definition Singleton {A} (w : SPPure A) : Prop :=
    forall (p : Prop) (a : A), w p a <-> p /\ w True a.

  (** At [SPPure] the precondition is a [Prop], and under propositional
      extensionality there are only two of those up to equality.  So [Strict]
      already forces [Singleton]; [Disjunctive] is not needed here. *)
  Lemma join_to_singleton {A} (w : SPPure A) :
    JoinPreserving w -> Singleton w.
  Proof.
    intros [HS _] p a.
    assert (HT : p -> p = True).
    { intro Hp. apply propositional_extensionality.
      split; [ intros _; exact I | intros _; exact Hp ]. }
    split.
    - intro Hw.
      assert (Hp : p).
      { apply NNPP. intro Hnp.
        assert (HF : p = False)
          by (apply propositional_extensionality; split; [ exact Hnp | intros [] ]).
        rewrite HF in Hw. exact (HS a Hw). }
      split; [ exact Hp |]. rewrite (HT Hp) in Hw. exact Hw.
    - intros [Hp Hw]. rewrite (HT Hp). exact Hw.
  Qed.

  Lemma singleton_to_join {A} (w : SPPure A) :
    Singleton w -> JoinPreserving w.
  Proof.
    intro H. split.
    - intros a Hw. exact (proj1 (proj1 (H False a) Hw)).
    - intros I i0 p a. split.
      + intro Hw. destruct (proj1 (H (exists j, p j) a) Hw) as [[i Hpi] Htrue].
        exists i. exact (proj2 (H (p i) a) (conj Hpi Htrue)).
      + intros [i Hw]. destruct (proj1 (H (p i) a) Hw) as [Hpi Htrue].
        exact (proj2 (H (exists j, p j) a) (conj (ex_intro _ i Hpi) Htrue)).
  Qed.

  (** [join_to_singleton] uses only its [Strict] half, so [Strict] alone
      already forces [Singleton].  Stated separately because the DSP carrier
      pairs [Strict] with [Conjunctive] rather than [Disjunctive]. *)
  Lemma strict_to_singleton {A} (w : SPPure A) : Strict w -> Singleton w.
  Proof.
    intros HS p a. split.
    - intro Hw.
      assert (Hp : p).
      { apply NNPP. intro Hnp.
        assert (HF : p = False)
          by (apply propositional_extensionality; split; [ exact Hnp | intros [] ]).
        rewrite HF in Hw. exact (HS a Hw). }
      assert (HT : p = True)
        by (apply propositional_extensionality;
            split; [ intros _; exact I | intros _; exact Hp ]).
      rewrite HT in Hw. split; [ exact Hp | exact Hw ].
    - intros [Hp Hw].
      assert (HT : p = True)
        by (apply propositional_extensionality;
            split; [ intros _; exact I | intros _; exact Hp ]).
      rewrite HT. exact Hw.
  Qed.

  (** [Singleton] gives the OTHER connective too: an additive transformer
      preserves non-empty meets as well as non-empty joins. *)
  Lemma singleton_to_conjunctive {A} (w : SPPure A) :
    Singleton w -> Conjunctive w.
  Proof.
    intros H I i0 p a. rewrite (H (forall i, p i) a). split.
    - intros [Hall Ht] i. exact (proj2 (H (p i) a) (conj (Hall i) Ht)).
    - intro Hi. split.
      + intro i. exact (proj1 (proj1 (H (p i) a) (Hi i))).
      + exact (proj2 (proj1 (H (p i0) a) (Hi i0))).
  Qed.

  Theorem join_iff_singleton {A} (w : SPPure A) :
    JoinPreserving w <-> Singleton w.
  Proof. split; [apply join_to_singleton | apply singleton_to_join]. Qed.

  (** The carrier condition of [SPost] (Maillard et al., ICFP 2019). *)
  Theorem monotone_codomain_iff_singleton {A} (w : SPPure A) :
    (Monotone w /\ Codomain w) <-> Singleton w.
  Proof.
    split.
    - intros [Mon Cod] p a. split.
      + intro H. split.
        * exact (Cod p a H).
        * exact (Mon p True a (fun _ => I) H).
      + intros [hp hT].
        exact (Mon True p a (fun _ => hp) hT).
    - intro H. split.
      + intros p q a hpq hw.
        apply H. apply H in hw. destruct hw as [hp hT].
        exact (conj (hpq hp) hT).
      + intros p a hw. apply H in hw. exact (proj1 hw).
  Qed.

  Definition ASPSP (A : Type) : Type := { w : SPPure A | Singleton w }.

  Definition getASPSP {A} (w : ASPSP A) : SPPure A := proj1_sig w.

  Lemma getASPSP_singleton {A} (w : ASPSP A) (p : Prop) (a : A) :
    getASPSP w p a <-> (p /\ getASPSP w True a).
  Proof. exact (proj2_sig w p a). Qed.

  (** Directed forms, used instead of [rewrite]: the pattern [getSP ?w ?p ?a]
      is maximally general, so setoid-rewriting with it inside subset terms is
      catastrophically slow (minutes vs. tenths of a second). *)
  Definition getASPSP_split {A} (w : ASPSP A) (p : Prop) (a : A)
    : getASPSP w p a -> (p /\ getASPSP w True a) := proj1 (getASPSP_singleton w p a).
  Definition getASPSP_merge {A} (w : ASPSP A) (p : Prop) (a : A)
    : (p /\ getASPSP w True a) -> getASPSP w p a := proj2 (getASPSP_singleton w p a).

  #[program] Definition retASPSP {A} (v : A) : ASPSP A :=
    fun p a => p /\ a = v.
  Next Obligation.
  Proof. intros p a. tauto. Qed.

  #[program] Definition bindASPSP {A B} (m : ASPSP A) (k : A -> ASPSP B) : ASPSP B :=
    fun p b => exists a, (k a) (m p a) b.
  Next Obligation.
  Proof.
    intros p b. split.
    - (* pull [p] out through [k a], then through [m], and rebuild at [True] *)
      intros [a H].
      destruct (proj1 (proj2_sig (k a) (proj1_sig m p a) b) H) as [Hmp Hk].
      destruct (proj1 (proj2_sig m p a) Hmp) as [Hp HmT].
      split; [ exact Hp |]. exists a.
      exact (proj2 (proj2_sig (k a) (proj1_sig m True a) b) (conj HmT Hk)).
    - intros [Hp [a H]].
      destruct (proj1 (proj2_sig (k a) (proj1_sig m True a) b) H) as [HmT Hk].
      exists a.
      exact (proj2 (proj2_sig (k a) (proj1_sig m p a) b)
               (conj (proj2 (proj2_sig m p a) (conj Hp HmT)) Hk)).
  Qed.

  #[global] Instance Monad_ASPSP : Monad ASPSP :=
    {| ret := fun _ => retASPSP ;
      bind := fun _ _ => bindASPSP |}.

  #[global] Instance Eq1_ASPSP : Eq1 ASPSP :=
    fun A m n => forall p a, getASPSP m p a <-> getASPSP n p a.

  #[global] Instance Eq1Equivalence_ASPSP
    : @Eq1Equivalence ASPSP _ Eq1_ASPSP.
  Proof.
    intro A. constructor.
    - intros x p a. tauto.
    - intros x y H p a. specialize (H p a). tauto.
    - intros x y z H1 H2 p a. specialize (H1 p a). specialize (H2 p a). tauto.
  Qed.

  #[global] Instance MonadLawsE_ASPSP
    : @MonadLawsE ASPSP Eq1_ASPSP _.
  Proof.
    constructor.
    - (* bind_ret_l *)
      intros A B f x. unfold eq1, Eq1_ASPSP. intros p b. split.
      + intros [a H]. destruct (getASPSP_split (f a) _ b H) as [[Hp Heq] Hk].
        subst a. apply getASPSP_merge. split; assumption.
      + intro H. destruct (getASPSP_split (f x) p b H) as [Hp Hk].
        exists x. apply getASPSP_merge.
        split; [split; [exact Hp | reflexivity] | exact Hk].
    - (* bind_ret_r *)
      intros A x. unfold eq1, Eq1_ASPSP. intros p a. split.
      + intros [a0 [Hm Heq]]. subst a. exact Hm.
      + intro H. exists a. split; [exact H | reflexivity].
    - (* bind_bind *)
      intros A B C x f g. unfold eq1, Eq1_ASPSP. intros p c. split.
      + intros [b H]. destruct (getASPSP_split (g b) _ c H) as [[a Ha] Hg].
        exists a, b. apply getASPSP_merge. split; [exact Ha | exact Hg].
      + intros [a [b H]]. destruct (getASPSP_split (g b) _ c H) as [Hk Hg].
        exists b. apply getASPSP_merge. split; [exists a; exact Hk | exact Hg].
    - (* Proper_bind *)
      intros A B x y Hxy f g Hfg. unfold eq1, Eq1_ASPSP in *. intros p b.
      split; intros [a H]; exists a;
        destruct (getASPSP_split _ _ b H) as [Hm Hk]; apply getASPSP_merge; split.
      + apply Hxy. exact Hm.
      + apply Hfg. exact Hk.
      + apply Hxy. exact Hm.
      + apply Hfg. exact Hk.
  Qed.
End PureASPMonad.

(* ================================================================= *)
(** ** State transformer / state arrow transformer carrier isomorphism *)
(* ================================================================= *)

(** Applying [stateT] to the ASP monad gives functions
    [S -> ASP (A * S)].  Applying [stateArrT] to [ASPArr] and fixing the
    input at [unit] gives [ASPSt S A].  The two carriers are isomorphic:
    [toArrowASPState] joins over the initial states, and
    [fromArrowASPState] reads the arrow at a precondition that pins the
    initial state.  Disjunctivity over arbitrary families makes the two
    maps mutually inverse. *)
Section ASPStateCarrierIso.
  Context {S A : Type}.

  Definition ASPStateT : Type := stateT S ASP A.

  #[program] Definition toArrowASPState (m : ASPStateT) : ASPSt S A :=
    fun (pre : unit * S -> Prop) (r : A * S) =>
      exists s, getASP (runStateT m s) (pre (tt, s)) r.
  Next Obligation.
    split; [| split ].
    - intros P Q H r [s Hs]. exists s. revert Hs. apply getASP_mono. apply H.
    - intros r [s Hs]. exact (getASP_bot _ r Hs).
    - intros I _ p r. split.
      + intros [s Hs].
        destruct (proj1 (getASPArr_exists (runStateT m s) (fun i (_ : unit) => p i (tt, s)) r) Hs)
          as [i Hi].
        exists i, s. exact Hi.
      + intros [i [s Hs]]. exists s. revert Hs. apply getASP_mono. intro H. exists i. exact H.
  Qed.

  #[program] Definition fromArrowASPState (g : ASPSt S A) : ASPStateT :=
    mkStateT (fun s =>
      (fun (P : unit -> Prop) (r : A * S) => getASPSt g (fun t => P tt /\ t = s) r)
      : ASP (A * S)).
  Next Obligation.
    split; [| split ].
    - intros P Q H r. apply getASPSt_mono. intros t [Hp E]. exact (conj (H tt Hp) E).
    - intros r Hg. apply (getASPSt_bot S g r). revert Hg. apply getASPSt_mono. intros t [[] _].
    - intros I _ p r. unfold getASPSt.
      transitivity (getASPArr g (fun x => exists i, p i tt /\ snd x = s) r).
      + apply getASPArr_ext_iff. intro x. split.
        * intros [[i Hi] E]. exists i. exact (conj Hi E).
        * intros [i [Hi E]]. exact (conj (ex_intro _ i Hi) E).
      + exact (getASPArr_exists g (fun i x => p i tt /\ snd x = s) r).
  Qed.

  Lemma toArrowASPState_formula (m : ASPStateT) pre r :
    getASPSt (toArrowASPState m) pre r <->
    exists s, getASP (runStateT m s) (pre s) r.
  Proof. reflexivity. Qed.

  Lemma fromArrowASPState_formula (g : ASPSt S A) s p r :
    getASP (runStateT (fromArrowASPState g) s) p r <->
    getASPSt g (fun t => p /\ t = s) r.
  Proof. reflexivity. Qed.

  Lemma fromArrowASPState_toArrowASPState (m : ASPStateT) s p r :
    getASP
      (runStateT (fromArrowASPState (toArrowASPState m)) s) p r <->
    getASP (runStateT m s) p r.
  Proof.
    rewrite fromArrowASPState_formula, toArrowASPState_formula. split.
    - intros [t Ht].
      assert (Hx : getASP (runStateT m t) (exists _ : t = s, p) r).
      { revert Ht. apply getASP_mono. intros [Hp E]. exists E. exact Hp. }
      apply (getASPArr_exists (runStateT m t) (fun (_ : t = s) (_ : unit) => p) r) in Hx.
      destruct Hx as [E Hx]. subst t. exact Hx.
    - intro H. exists s. revert H. apply getASP_mono. intro Hp. exact (conj Hp eq_refl).
  Qed.

  Lemma toArrowASPState_fromArrowASPState (g : ASPSt S A) :
    eq1 (toArrowASPState (fromArrowASPState g)) g.
  Proof.
    apply eq1_ASPSt_get. intros pre r.
    rewrite toArrowASPState_formula. unfold getASPSt.
    transitivity (getASPArr g (fun x => exists s, pre s /\ snd x = s) r).
    - symmetry. exact (getASPArr_exists g (fun s x => pre s /\ snd x = s) r).
    - apply getASPArr_ext_iff. intro x. split.
      + intros [s [Hp E]]. rewrite E. exact Hp.
      + intro Hp. exists (snd x). exact (conj Hp eq_refl).
  Qed.
End ASPStateCarrierIso.

(* ================================================================= *)
(** ** The carrier isomorphism is a monad isomorphism                 *)
(* ================================================================= *)

(** Both maps above are monad morphisms that preserve and reflect
    refinement.  The transformer's [bind] is (ang) at [ASP], run from an
    initial state; the arrow's [bind] is (ang-st).  They agree by
    disjunctivity over the intermediate states. *)
Section ASPStateMonadIso.
  Variable S : Type.

  (** [Monad_stateT] is not a global instance. *)
  Local Notation Monad_StASP := (@Monad_stateT S ASP Monad_ASP).
  Local Notation Eq1_StASP := (@Eq1_stateT S ASP Eq1_ASP).
  Local Notation ordStASP := (@le_stateT S ASP (@ordASP)).

  Lemma eq1_ASPStateT_get {A} (m n : stateT S ASP A) :
    Eq1_StASP A m n <->
    (forall s p r, getASP (runStateT m s) p r <-> getASP (runStateT n s) p r).
  Proof.
    split.
    - intros H s. apply (proj1 (eq1_ASP_get _ _) (H s)).
    - intros H s. apply (proj2 (eq1_ASP_get _ _)). exact (H s).
  Qed.

  Lemma getASPStateT_ret {A} (x : A) s p r :
    getASP (runStateT (@ret (stateT S ASP) Monad_StASP A x) s) p r <-> p /\ (x, s) = r.
  Proof. exact (getASP_ret (x, s) p r). Qed.

  Lemma getASPStateT_bind {A B} (m : stateT S ASP A) (k : A -> stateT S ASP B) s p r :
    getASP (runStateT (@bind (stateT S ASP) Monad_StASP A B m k) s) p r <->
    exists a s', getASP (runStateT (k a) s') (getASP (runStateT m s) p (a, s')) r.
  Proof.
    etransitivity;
      [ exact (getASP_bind (runStateT m s)
                 (fun vs => let (v, s0) := vs in runStateT (k v) s0) p r) |].
    split.
    - intros [[a s'] H]. exists a, s'. exact H.
    - intros [a [s' H]]. exists (a, s'). exact H.
  Qed.

  Theorem toArrowASPState_morphism :
    @MonadMorphism (stateT S ASP) (ASPSt S) Monad_StASP (Monad_ASPSt S)
      Eq1_StASP (Eq1_ASPSt S) (fun A => @toArrowASPState S A).
  Proof.
    constructor.
    - intros A m n H. apply eq1_ASPSt_get. intros pre r.
      rewrite !toArrowASPState_formula.
      pose proof (proj1 (eq1_ASPStateT_get m n) H) as H'.
      split; intros [s Hs]; exists s; apply (H' s); exact Hs.
    - intros A x. apply eq1_ASPSt_get. intros pre r.
      rewrite toArrowASPState_formula.
      cbn [ret Monad_ASPSt]. rewrite getASPSt_ret. split.
      + intros [s Hs]. apply getASPStateT_ret in Hs. destruct Hs as [Hp E].
        exists s. split; [ exact Hp | symmetry; exact E ].
      + intros [s [Hp E]]. exists s. apply getASPStateT_ret.
        split; [ exact Hp | symmetry; exact E ].
    - intros A B m k. apply eq1_ASPSt_get. intros pre r.
      rewrite toArrowASPState_formula.
      cbn [bind Monad_ASPSt]. rewrite getASPSt_bind_formula. split.
      + intros [s Hs]. apply getASPStateT_bind in Hs. destruct Hs as (a & s' & Hk).
        exists a. apply toArrowASPState_formula. exists s'.
        revert Hk. apply getASP_mono. intro Hm.
        apply toArrowASPState_formula. exists s. exact Hm.
      + intros [a Hk]. apply toArrowASPState_formula in Hk. destruct Hk as [s' Hk].
        destruct (proj1 (getASPArr_exists (runStateT (k a) s')
                           (fun s (_ : unit) => getASP (runStateT m s) (pre s) (a, s')) r) Hk)
          as [s Hx].
        exists s. apply getASPStateT_bind. exists a, s'. exact Hx.
  Qed.

  Theorem fromArrowASPState_morphism :
    @MonadMorphism (ASPSt S) (stateT S ASP) (Monad_ASPSt S) Monad_StASP
      (Eq1_ASPSt S) Eq1_StASP (fun A => @fromArrowASPState S A).
  Proof.
    constructor.
    - intros A g h H. apply eq1_ASPStateT_get. intros s p r.
      rewrite !fromArrowASPState_formula.
      exact (proj1 (eq1_ASPSt_get S g h) H _ r).
    - intros A x. apply eq1_ASPStateT_get. intros s p r.
      rewrite fromArrowASPState_formula, getASPStateT_ret.
      cbn [ret Monad_ASPSt]. rewrite getASPSt_ret. split.
      + intros [t [[Hp Ht] E]]. subst t. split; [ exact Hp | symmetry; exact E ].
      + intros [Hp E]. exists s. split; [ exact (conj Hp eq_refl) | symmetry; exact E ].
    - intros A B g k. apply eq1_ASPStateT_get. intros s p r.
      rewrite fromArrowASPState_formula, getASPStateT_bind.
      cbn [bind Monad_ASPSt]. rewrite getASPSt_bind_formula. split.
      + intros [a Hk]. exists a.
        assert (Hx : getASPArr (k a)
                       (fun x => exists s', getASPSt g (fun t => p /\ t = s) (a, s')
                                            /\ snd x = s') r).
        { unfold getASPSt in Hk. revert Hk. apply getASPArr_mono. intros x Hq.
          exists (snd x). exact (conj Hq eq_refl). }
        exact (proj1 (getASPArr_exists (k a)
                        (fun s' x => getASPSt g (fun t => p /\ t = s) (a, s') /\ snd x = s') r)
                 Hx).
      + intros (a & s' & Hk). exists a.
        apply (getASPArr_mono (k a)
                 (fun x => getASPSt g (fun t => p /\ t = s) (a, s') /\ snd x = s')).
        * intros x [Hq E]. subst s'. exact Hq.
        * exact Hk.
  Qed.

  Lemma ordASPStateT_toArrowASPState {A} (m n : stateT S ASP A) :
    ordStASP A m n <-> ordASPSt (@toArrowASPState S A m) (@toArrowASPState S A n).
  Proof.
    rewrite ordASPSt_get. split.
    - intros H pre r Hm. apply toArrowASPState_formula in Hm. destruct Hm as [s Hm].
      apply toArrowASPState_formula. exists s.
      exact (proj1 (ordASP_get _ _) (H s) (pre s) r Hm).
    - intros H s. apply ordASP_get. intros p r Hm.
      assert (Hto : getASPSt (toArrowASPState n) (fun t => p /\ t = s) r).
      { apply H, toArrowASPState_formula. exists s.
        revert Hm. apply getASP_mono. intro Hp. exact (conj Hp eq_refl). }
      apply toArrowASPState_formula in Hto. destruct Hto as [t Hn].
      assert (Hx : getASP (runStateT n t) (exists _ : t = s, p) r).
      { revert Hn. apply getASP_mono. intros [Hp E]. exists E. exact Hp. }
      apply (getASPArr_exists (runStateT n t) (fun (_ : t = s) (_ : unit) => p) r) in Hx.
      destruct Hx as [E Hx]. subst t. exact Hx.
  Qed.

  Lemma ordASPSt_fromArrowASPState {A} (g h : ASPSt S A) :
    ordASPSt g h <-> ordStASP A (fromArrowASPState g) (fromArrowASPState h).
  Proof.
    rewrite ordASPStateT_toArrowASPState.
    pose proof (@om_eq1 _ _ _ _ (OrderedMonad_ASPSt S) A) as E.
    pose proof (toArrowASPState_fromArrowASPState g) as Hg.
    pose proof (toArrowASPState_fromArrowASPState h) as Hh.
    destruct (Eq1Equivalence_ASPSt S A) as [_ Hs _].
    split; intro H; etransitivity; [ apply E, Hg | etransitivity; [ exact H | apply E, Hs, Hh ] |
                                    apply E, Hs, Hg | etransitivity; [ exact H | apply E, Hh ] ].
  Qed.
End ASPStateMonadIso.

(* ================================================================= *)
(** ** Orders on the pure variant                                     *)
(* ================================================================= *)

Section PureASPOrders.
  Definition ordASPSP {A} (m1 m2 : ASPSP A) : Prop :=
    forall p a, getASPSP m1 p a -> getASPSP m2 p a.
  Definition ordASPSPAt {A} (pre : Prop) (m1 m2 : ASPSP A) : Prop :=
    forall a, getASPSP m1 pre a -> getASPSP m2 pre a.

  (** The degeneracy that forces the side condition on the [Under]
      characterization: [Singleton] makes every ASP false at [False]. *)
  Lemma asp_bot_pure {A} (w : ASPSP A) (a : A) : ~ getASPSP w False a.
  Proof. intro Hc. exact (proj1 (getASPSP_split w False a Hc)). Qed.
End PureASPOrders.

(* ================================================================= *)
(** ** [ASPSP] is [ASP]                                               *)
(* ================================================================= *)

(** A proposition is a predicate on [unit]: a transformer on [Prop]
    preconditions is one on [unit -> Prop] preconditions, read at [tt]. *)

#[program] Definition aspsp_to_asp {A} (w : ASPSP A) : ASP A :=
  fun (P : unit -> Prop) (a : A) => getASPSP w (P tt) a.
Next Obligation.
  split; [| split ].
  - intros P Q H a Hw. destruct (getASPSP_split w _ a Hw) as [Hp Ht].
    apply getASPSP_merge. split; [ exact (H tt Hp) | exact Ht ].
  - intros a Hw. exact (proj1 (getASPSP_split w False a Hw)).
  - intros I _ p a. split.
    + intro Hw. destruct (getASPSP_split w _ a Hw) as [[i Hi] Ht].
      exists i. apply getASPSP_merge. split; [ exact Hi | exact Ht ].
    + intros [i Hw]. destruct (getASPSP_split w _ a Hw) as [Hi Ht].
      apply getASPSP_merge. split; [ exists i; exact Hi | exact Ht ].
Qed.

#[program] Definition asp_to_aspsp {A} (m : ASP A) : ASPSP A := getASP m.
Next Obligation. exact (getASP_singleton m). Qed.

Lemma get_aspsp_to_asp {A} (w : ASPSP A) P a :
  getASPArr (aspsp_to_asp w) P a <-> getASPSP w (P tt) a.
Proof. reflexivity. Qed.

Lemma get_asp_to_aspsp {A} (m : ASP A) p a :
  getASPSP (asp_to_aspsp m) p a <-> getASP m p a.
Proof. reflexivity. Qed.

(** The two maps are mutually inverse. *)

Lemma aspsp_to_asp_to_aspsp {A} (w : ASPSP A) :
  @eq1 ASPSP Eq1_ASPSP A (asp_to_aspsp (aspsp_to_asp w)) w.
Proof. intros p a. reflexivity. Qed.

Lemma asp_to_aspsp_to_asp {A} (m : ASP A) :
  @eq1 ASP Eq1_ASP A (aspsp_to_asp (asp_to_aspsp m)) m.
Proof.
  intros P a. apply (getASPArr_ext_iff m (fun _ => P tt) P a).
  intros []. reflexivity.
Qed.

(** Both preserve [ret] and [bind]. *)

Theorem asp_to_aspsp_morphism :
  @MonadMorphism ASP ASPSP Monad_ASP Monad_ASPSP Eq1_ASP Eq1_ASPSP
    (fun A => @asp_to_aspsp A).
Proof.
  constructor.
  - intros A x y H p a. exact (H (fun _ => p) a).
  - intros A x p a. etransitivity; [ exact (getASP_ret x p a) |].
    split; intros [Hp E]; (split; [ exact Hp | symmetry; exact E ]).
  - intros A B m k p b. exact (getASP_bind m k p b).
Qed.

Theorem aspsp_to_asp_morphism :
  @MonadMorphism ASPSP ASP Monad_ASPSP Monad_ASP Eq1_ASPSP Eq1_ASP
    (fun A => @aspsp_to_asp A).
Proof.
  constructor.
  - intros A x y H P a. exact (H (P tt) a).
  - intros A x. apply (proj2 (eq1_ASP_get _ _)). intros p a.
    etransitivity; [| symmetry; exact (getASP_ret x p a) ].
    split; intros [Hp E]; (split; [ exact Hp | symmetry; exact E ]).
  - intros A B w k. apply (proj2 (eq1_ASP_get _ _)). intros p b.
    symmetry. exact (getASP_bind (aspsp_to_asp w) (fun a => aspsp_to_asp (k a)) p b).
Qed.

(** Both preserve and reflect the order. *)

Lemma ordASPSP_aspsp_to_asp {A} (w w' : ASPSP A) :
  ordASPSP w w' <-> ordASP (aspsp_to_asp w) (aspsp_to_asp w').
Proof.
  split.
  - intros H P a. exact (H (P tt) a).
  - intros H p a. exact (H (fun _ => p) a).
Qed.

Lemma ordASP_asp_to_aspsp {A} (m m' : ASP A) :
  ordASP m m' <-> ordASPSP (asp_to_aspsp m) (asp_to_aspsp m').
Proof. exact (ordASP_get m m'). Qed.

(** So [ASPSP] is a specification monad, by [ASP]'s proof. *)

Theorem OrderedMonad_ASPSP :
  @OrderedMonad ASPSP Monad_ASPSP Eq1_ASPSP (@ordASPSP).
Proof.
  refine (OrderedMonad_iff _ (@ordASPSP) _
            (OrderedMonad_pullback (fun A => @aspsp_to_asp A) (@ordASP)
               aspsp_to_asp_morphism OrderedMonad_ASP)).
  intros A x y. symmetry. exact (ordASPSP_aspsp_to_asp x y).
Qed.

(** ** Maillard's existential SP monad

    [SPM.SPost] is equivalent to [ASP]. This equivalence specializes the
    healthy arrows to input [unit], identifying a proposition with a
    predicate on [unit]. The maps preserve readings, [ret], and [bind],
    and preserve and reflect refinement order. They are inverse up to
    pointwise logical equivalence of readings.

    Maillard et al. present the existential construction in "Dijkstra Monads
    for All", PACMPL 3 (ICFP 2019), Article 104, section 4.1
    (https://doi.org/10.1145/3341708).

    All existential/ASP results and the top counterexample are closed under
    the global context, as checked with [Print Assumptions]. *)

(** *** Connecting [SPM.SPost] to [ASPSP]

    Monotonicity and [SPM.Over] give the [Singleton] form
    [SPM.app w p a <-> p /\ SPM.app w True a]. The maps through [ASPSP]
    reuse its equivalence with [ASP]. *)

Lemma dm4all_singleton {A} (w : SPM.SPost A) :
  Singleton (SPM.app w).
Proof.
  apply (proj1 (monotone_codomain_iff_singleton _)).
  split; [exact (SPM.app_mono w) | exact (SPM.app_over w)].
Qed.

#[program] Definition dm4all_to_aspsp {A} (w : SPM.SPost A) : ASPSP A :=
  SPM.app w.
Next Obligation. exact (dm4all_singleton w). Qed.

#[program] Definition aspsp_to_dm4all {A} (w : ASPSP A) : SPM.SPost A :=
  fun p a => SPM.mkOver (getASPSP w p a) _.
Next Obligation.
  exact (proj1 (getASPSP_split w p a H)).
Qed.
Next Obligation.
  exact (proj1 (proj2 (monotone_codomain_iff_singleton _) (proj2_sig w))).
Qed.

Theorem dm4all_to_aspsp_morphism :
  @MonadMorphism SPM.SPost ASPSP SPM.Monad_SPost Monad_ASPSP
    SPM.Eq1_SPost Eq1_ASPSP (fun A => @dm4all_to_aspsp A).
Proof.
  constructor.
  - intros A x y H. exact H.
  - intros A x p a. cbn.
    split; intros [Hp E]; split;
      [exact Hp | symmetry; exact E | exact Hp | symmetry; exact E].
  - intros A B m k p b. reflexivity.
Qed.

Theorem aspsp_to_dm4all_morphism :
  @MonadMorphism ASPSP SPM.SPost Monad_ASPSP SPM.Monad_SPost
    Eq1_ASPSP SPM.Eq1_SPost (fun A => @aspsp_to_dm4all A).
Proof.
  constructor.
  - intros A x y H. exact H.
  - intros A x p a. cbn.
    split; intros [Hp E]; split;
      [exact Hp | symmetry; exact E | exact Hp | symmetry; exact E].
  - intros A B m k p b. reflexivity.
Qed.

Definition dm4all_to_asp {A} (w : SPM.SPost A) : ASP A :=
  aspsp_to_asp (dm4all_to_aspsp w).

Definition asp_to_dm4all {A} (w : ASP A) : SPM.SPost A :=
  aspsp_to_dm4all (asp_to_aspsp w).

(** *** ASP healthiness and nonempty meet preservation

    At input [unit], each original transformer is monotone, strict, and
    preserves arbitrary nonempty joins and meets. The original monad need
    not preserve top: [SPM.retSP true] rejects output [false] even with
    precondition [True]. *)

Theorem dm4all_healthiness {A} (w : SPM.SPost A) :
  sp_monotone (fun (P : unit -> Prop) a => SPM.app w (P tt) a) /\
  sp_strict (fun (P : unit -> Prop) a => SPM.app w (P tt) a) /\
  sp_disjunctive (fun (P : unit -> Prop) a => SPM.app w (P tt) a) /\
  sp_conjunctive (fun (P : unit -> Prop) a => SPM.app w (P tt) a).
Proof.
  destruct (proj2_sig (dm4all_to_asp w)) as [Hm [Hs Hd]].
  split; [exact Hm | split; [exact Hs | split; [exact Hd |]]].
  intros I [i0] P a.
  exact (singleton_to_conjunctive _ (dm4all_singleton w)
    I i0 (fun i => P i tt) a).
Qed.

Lemma dm4all_ret_true_not_top : ~ SPM.app (SPM.retSP true) True false.
Proof. intros [_ E]. discriminate E. Qed.

Theorem dm4all_not_dslp_healthy :
  ~ sp_terminating (fun (P : unit -> Prop) a => SPM.app (SPM.retSP true) (P tt) a).
Proof. intro H. exact (dm4all_ret_true_not_top (H false)). Qed.

(** *** Ordered-monad equivalence with [ASP] at input [unit] *)

Lemma dm4all_to_asp_reading {A} (w : SPM.SPost A) P a :
  getASPArr (dm4all_to_asp w) P a <-> SPM.app w (P tt) a.
Proof. reflexivity. Qed.

Lemma asp_to_dm4all_reading {A} (w : ASP A) p a :
  SPM.app (asp_to_dm4all w) p a <-> getASP w p a.
Proof. reflexivity. Qed.

Lemma dm4all_round_trip {A} (w : SPM.SPost A) :
  @eq1 SPM.SPost SPM.Eq1_SPost A (asp_to_dm4all (dm4all_to_asp w)) w.
Proof. intros p a. reflexivity. Qed.

Lemma asp_dm4all_round_trip {A} (w : ASP A) :
  @eq1 ASP Eq1_ASP A (dm4all_to_asp (asp_to_dm4all w)) w.
Proof. exact (asp_to_aspsp_to_asp w). Qed.

Theorem dm4all_to_asp_morphism :
  @MonadMorphism SPM.SPost ASP SPM.Monad_SPost Monad_ASP
    SPM.Eq1_SPost Eq1_ASP (fun A => @dm4all_to_asp A).
Proof.
  exact (@MonadMorphism_comp SPM.SPost ASPSP ASP
    SPM.Monad_SPost Monad_ASPSP Monad_ASP
    SPM.Eq1_SPost Eq1_ASPSP Eq1_ASP Eq1Equivalence_ASP
    (fun A => @dm4all_to_aspsp A) (fun A => @aspsp_to_asp A)
    dm4all_to_aspsp_morphism aspsp_to_asp_morphism).
Qed.

Theorem asp_to_dm4all_morphism :
  @MonadMorphism ASP SPM.SPost Monad_ASP SPM.Monad_SPost
    Eq1_ASP SPM.Eq1_SPost (fun A => @asp_to_dm4all A).
Proof.
  exact (@MonadMorphism_comp ASP ASPSP SPM.SPost
    Monad_ASP Monad_ASPSP SPM.Monad_SPost
    Eq1_ASP Eq1_ASPSP SPM.Eq1_SPost SPMFacts.Eq1Equivalence_SPost
    (fun A => @asp_to_aspsp A) (fun A => @aspsp_to_dm4all A)
    asp_to_aspsp_morphism aspsp_to_dm4all_morphism).
Qed.

Lemma dm4all_to_asp_order {A} (w w' : SPM.SPost A) :
  SP_le w w' <-> ordASP (dm4all_to_asp w) (dm4all_to_asp w').
Proof.
  exact (ordASPSP_aspsp_to_asp
    (dm4all_to_aspsp w) (dm4all_to_aspsp w')).
Qed.

Lemma asp_to_dm4all_order {A} (w w' : ASP A) :
  ordASP w w' <-> SP_le (asp_to_dm4all w) (asp_to_dm4all w').
Proof. exact (ordASP_get w w'). Qed.

(** * Generic [Eq1] and [MonadLawsE] for ExtLib's monad transformers

    [optionT], [stateT], [readerT], [writerT] and [eitherT] — every
    transformer ExtLib gives a [MonadT] instance for except [contT] —
    each proved once, parametrically in the base monad: every section
    takes [Monad] / [Eq1] / [Eq1Equivalence] / [MonadLawsE] for [M] as a
    [Context] and produces the corresponding instances for the transformed
    monad.  Nothing here mentions a particular computation or specification
    monad.

    [writerT] additionally needs [MonoidLaws]: its [bind] appends the two
    outputs, so the monad laws are the monoid laws transported.  It is also
    the only one whose [bind] uses the base [bind] twice.

    [contT] is deliberately absent.  Its [bind] never calls the base
    [bind] — [bind c1 c2 := mkContT (fun c => runContT c1 (fun a =>
    runContT (c2 a) c))] — so none of these proofs has anything to apply.

    Every stack in the development chains through these — the computation
    monads, [WPure]'s [WSt] / [WStExc], and [PredMonad]'s [ProgWPred]. *)

From ITree Require Import Basics.Monad.
From ExtLib Require Import StateMonad OptionMonad ReaderMonad WriterMonad
  EitherMonad Monoid BinOps PPair.

(* ================================================================= *)
(** ** Generic [Eq1] and [MonadLawsE] for ExtLib's [optionT]         *)
(* ================================================================= *)

Section OptionT.

  Variable M : Type -> Type.
  Context {MonadM : Monad M}.
  Context {Eq1M : Eq1 M}.
  Context {Eq1EquivM : @Eq1Equivalence M MonadM Eq1M}.
  Context {MLM : @MonadLawsE M Eq1M MonadM}.

  (** Two [optionT M A] values are equivalent when their
      underlying [M (option A)] values are [eq1]-equivalent.
      For [M = itree void1] this is [eutt eq] at type [option A]. *)
  #[global]
  Instance Eq1_optionT : Eq1 (optionT M) :=
    fun A x y => eq1 (unOptionT x) (unOptionT y).

  #[global]
  Instance Eq1Equivalence_optionT
    : @Eq1Equivalence (optionT M) _ Eq1_optionT.
  Proof.
    constructor;
      repeat intro; unfold eq1, Eq1_optionT in *.
    - reflexivity.
    - symmetry; auto.
    - etransitivity; eauto.
  Qed.

  #[global]
  Instance MonadLawsE_optionT
    : @MonadLawsE (optionT M) Eq1_optionT _.
  Proof.
    constructor.
    - (* bind_ret_l *)
      intros T U f x. unfold eq1, Eq1_optionT. cbn.
      rewrite bind_ret_l.
      destruct (f x); reflexivity.
    - (* bind_ret_r *)
      intros T x. unfold eq1, Eq1_optionT. cbn.
      transitivity (bind (unOptionT x) (fun y => ret y)).
      + apply Proper_bind. reflexivity.
        repeat red; intros. destruct a; reflexivity.
      + apply bind_ret_r.
    - (* bind_bind *)
      intros T U V x f g. unfold eq1, Eq1_optionT. cbn.
      rewrite bind_bind.
      apply Proper_bind. reflexivity.
      intros. repeat red. destruct a.
      + reflexivity.
      + rewrite bind_ret_l. reflexivity.
    - (* Proper_bind *)
      repeat intro. unfold eq1, Eq1_optionT in *. cbn.
      apply Proper_bind.
      + exact H.
      + repeat red. intros. destruct a.
        * apply H0.
        * reflexivity.
  Qed.

End OptionT.

(* ================================================================= *)
(** ** Generic order lifting for ExtLib's [optionT]                  *)
(* ================================================================= *)

(** The base order [leM] is an EXPLICIT parameter rather than a
    typeclass: stacking [optionT] layers can never trigger recursive
    instance search.  Reflexivity and simultaneous bind monotonicity lift
    once, parametrically in the base monad; a double-[optionT] stack
    instantiates the result at each layer. *)

Section OptionTOrder.

  Variable M : Type -> Type.
  Context {MonadM : Monad M}.
  Variable leM : forall A, M A -> M A -> Prop.
  Hypothesis leM_refl : forall A (m : M A), leM A m m.
  Hypothesis bind_mono : forall A B (m n : M A) (f g : A -> M B),
    leM A m n -> (forall a, leM B (f a) (g a)) ->
    leM B (bind m f) (bind n g).

  Definition ord_optionT {A} (m n : optionT M A) : Prop :=
    leM (option A) (unOptionT m) (unOptionT n).

  Lemma ord_optionT_refl {A} (m : optionT M A) : ord_optionT m m.
  Proof. apply leM_refl. Qed.

  Lemma bind_optionT_mono {A B} (m n : optionT M A) (f g : A -> optionT M B) :
    ord_optionT m n -> (forall a, ord_optionT (f a) (g a)) ->
    ord_optionT (bind m f) (bind n g).
  Proof.
    intros Hmn Hfg. unfold ord_optionT in *.
    cbn. apply bind_mono.
    - exact Hmn.
    - intros [a|]; [ apply Hfg | apply leM_refl ].
  Qed.

End OptionTOrder.

(* ================================================================= *)
(** ** Generic [Eq1] and [MonadLawsE] for ExtLib's [stateT]          *)
(* ================================================================= *)

Section StateT.

  Variable St : Type.
  Variable M : Type -> Type.
  Context {MonadM : Monad M}.
  Context {Eq1M : Eq1 M}.
  Context {Eq1EquivM : @Eq1Equivalence M MonadM Eq1M}.
  Context {MLM : @MonadLawsE M Eq1M MonadM}.

  #[local] Existing Instance Monad_stateT.

  (** Two [stateT St M A] values are equivalent when, for every
      initial state [s], their underlying [M (A * St)] values are
      [eq1]-equivalent. *)
  #[global]
  Instance Eq1_stateT : Eq1 (stateT St M) :=
    fun T x y => forall s, eq1 (runStateT x s) (runStateT y s).

  #[global]
  Instance Eq1Equivalence_stateT
    : @Eq1Equivalence (stateT St M) _ Eq1_stateT.
  Proof.
    constructor.
    - repeat intro; unfold eq1, Eq1_stateT in *.
      reflexivity.
    - repeat intro; unfold eq1, Eq1_stateT in *.
      symmetry. apply H.
    - repeat intro; unfold eq1, Eq1_stateT in *.
      etransitivity.
      + apply H.
      + apply H0.
  Qed.

  #[global]
  Instance MonadLawsE_stateT
    : @MonadLawsE (stateT St M) Eq1_stateT _.
  Proof.
    constructor.
    - (* bind_ret_l *)
      intros T U f x s. cbn.
      rewrite bind_ret_l. reflexivity.
    - (* bind_ret_r *)
      intros T x s. cbn.
      transitivity (bind (runStateT x s) (fun y => ret y)).
      + apply Proper_bind. reflexivity.
        repeat red; intros. destruct a; reflexivity.
      + apply bind_ret_r.
    - (* bind_bind *)
      intros T U V x f g s. cbn.
      rewrite bind_bind.
      apply Proper_bind. reflexivity.
      repeat red; intros. destruct a. reflexivity.
    - (* Proper_bind *)
      repeat intro. cbn.
      apply Proper_bind.
      + apply H.
      + repeat red. intros. destruct a.
        apply H0.
  Qed.

End StateT.

(* ================================================================= *)
(** ** Generic [Eq1] and [MonadLawsE] for ExtLib's [readerT]         *)
(* ================================================================= *)

Section ReaderT.

  Variable Env : Type.
  Variable M : Type -> Type.
  Context {MonadM : Monad M}.
  Context {Eq1M : Eq1 M}.
  Context {Eq1EquivM : @Eq1Equivalence M MonadM Eq1M}.
  Context {MLM : @MonadLawsE M Eq1M MonadM}.

  #[local] Existing Instance Monad_readerT.

  (** Two [readerT Env M A] values are equivalent when, for every
      environment [e], their underlying [M A] values are
      [eq1]-equivalent.  The environment is not threaded, so every law is
      the base law at a fixed [e]. *)
  #[global]
  Instance Eq1_readerT : Eq1 (readerT Env M) :=
    fun T x y => forall e, eq1 (runReaderT x e) (runReaderT y e).

  #[global]
  Instance Eq1Equivalence_readerT
    : @Eq1Equivalence (readerT Env M) _ Eq1_readerT.
  Proof.
    constructor.
    - repeat intro; unfold eq1, Eq1_readerT in *.
      reflexivity.
    - repeat intro; unfold eq1, Eq1_readerT in *.
      symmetry. apply H.
    - repeat intro; unfold eq1, Eq1_readerT in *.
      etransitivity.
      + apply H.
      + apply H0.
  Qed.

  #[global]
  Instance MonadLawsE_readerT
    : @MonadLawsE (readerT Env M) Eq1_readerT _.
  Proof.
    constructor.
    - (* bind_ret_l *)
      intros T U f x e. cbn.
      rewrite bind_ret_l. reflexivity.
    - (* bind_ret_r *)
      intros T x e. cbn.
      apply bind_ret_r.
    - (* bind_bind *)
      intros T U V x f g e. cbn.
      rewrite bind_bind. reflexivity.
    - (* Proper_bind *)
      repeat intro. cbn.
      apply Proper_bind.
      + apply H.
      + repeat red. intros. apply H0.
  Qed.

End ReaderT.

(* ================================================================= *)
(** ** Generic [Eq1] and [MonadLawsE] for ExtLib's [eitherT]         *)
(* ================================================================= *)

Section EitherT.

  Variable T : Type.
  Variable M : Type -> Type.
  Context {MonadM : Monad M}.
  Context {Eq1M : Eq1 M}.
  Context {Eq1EquivM : @Eq1Equivalence M MonadM Eq1M}.
  Context {MLM : @MonadLawsE M Eq1M MonadM}.

  #[local] Existing Instance Monad_eitherT.

  (** As [optionT], with the failure branch carrying a [T].  The [inl]
      branch is a [ret], so it needs nothing of the continuation. *)
  #[global]
  Instance Eq1_eitherT : Eq1 (eitherT T M) :=
    fun A x y => eq1 (unEitherT x) (unEitherT y).

  #[global]
  Instance Eq1Equivalence_eitherT
    : @Eq1Equivalence (eitherT T M) _ Eq1_eitherT.
  Proof.
    constructor;
      repeat intro; unfold eq1, Eq1_eitherT in *.
    - reflexivity.
    - symmetry; auto.
    - etransitivity; eauto.
  Qed.

  #[global]
  Instance MonadLawsE_eitherT
    : @MonadLawsE (eitherT T M) Eq1_eitherT _.
  Proof.
    constructor.
    - (* bind_ret_l *)
      intros A B f x. unfold eq1, Eq1_eitherT. cbn.
      rewrite bind_ret_l.
      destruct (f x); reflexivity.
    - (* bind_ret_r *)
      intros A x. unfold eq1, Eq1_eitherT. cbn.
      transitivity (bind (unEitherT x) (fun y => ret y)).
      + apply Proper_bind. reflexivity.
        repeat red; intros. destruct a; reflexivity.
      + apply bind_ret_r.
    - (* bind_bind *)
      intros A B C x f g. unfold eq1, Eq1_eitherT. cbn.
      rewrite bind_bind.
      apply Proper_bind. reflexivity.
      intros. repeat red. destruct a.
      + rewrite bind_ret_l. reflexivity.
      + reflexivity.
    - (* Proper_bind *)
      repeat intro. unfold eq1, Eq1_eitherT in *. cbn.
      apply Proper_bind.
      + exact H.
      + repeat red. intros. destruct a.
        * reflexivity.
        * apply H0.
  Qed.

End EitherT.

(* ================================================================= *)
(** ** Generic [Eq1] and [MonadLawsE] for ExtLib's [writerT]         *)
(* ================================================================= *)

(** The only transformer here whose [bind] calls the base [bind] twice,
    and the only one needing laws of its own parameter: the two outputs
    are appended, so [bind_ret_l] is the monoid's left unit,
    [bind_ret_r] its right unit, and [bind_bind] its associativity. *)

Section WriterT.

  Variable W : Type.
  Variable Mon : Monoid W.
  Context {MonLaws : MonoidLaws Mon}.
  Variable M : Type -> Type.
  Context {MonadM : Monad M}.
  Context {Eq1M : Eq1 M}.
  Context {Eq1EquivM : @Eq1Equivalence M MonadM Eq1M}.
  Context {MLM : @MonadLawsE M Eq1M MonadM}.

  #[local] Existing Instance Monad_writerT.

  (** [LeftUnit] / [RightUnit] / [Associative] carry their equivalence as a
      parameter, which defeats the rewrite machinery.  These three fix it to
      [eq] once, and only they are used below. *)
  Lemma writer_lunit (a : W) : monoid_plus Mon (monoid_unit Mon) a = a.
  Proof. apply monoid_lunit. Qed.

  Lemma writer_runit (a : W) : monoid_plus Mon a (monoid_unit Mon) = a.
  Proof. apply monoid_runit. Qed.

  Lemma writer_assoc (a b c : W) :
    monoid_plus Mon (monoid_plus Mon a b) c
    = monoid_plus Mon a (monoid_plus Mon b c).
  Proof. apply monoid_assoc. Qed.

  #[global]
  Instance Eq1_writerT : Eq1 (writerT Mon M) :=
    fun A x y => eq1 (runWriterT x) (runWriterT y).

  #[global]
  Instance Eq1Equivalence_writerT
    : @Eq1Equivalence (writerT Mon M) _ Eq1_writerT.
  Proof.
    constructor;
      repeat intro; unfold eq1, Eq1_writerT in *.
    - reflexivity.
    - symmetry; auto.
    - etransitivity; eauto.
  Qed.

  #[global]
  Instance MonadLawsE_writerT
    : @MonadLawsE (writerT Mon M) Eq1_writerT _.
  Proof.
    constructor.
    - (* bind_ret_l: the monoid's left unit *)
      intros A B f x. unfold eq1, Eq1_writerT. cbn.
      rewrite bind_ret_l. cbn.
      transitivity (bind (runWriterT (f x)) (fun y => ret y)).
      + apply Proper_bind. reflexivity.
        repeat red; intros v. destruct v as [a w]. cbn.
        rewrite writer_lunit. reflexivity.
      + apply bind_ret_r.
    - (* bind_ret_r: the monoid's right unit *)
      intros A x. unfold eq1, Eq1_writerT. cbn.
      transitivity (bind (runWriterT x) (fun y => ret y)).
      + apply Proper_bind. reflexivity.
        repeat red; intros v. destruct v as [a w]. cbn.
        rewrite bind_ret_l. cbn.
        rewrite writer_runit. reflexivity.
      + apply bind_ret_r.
    - (* bind_bind: the monoid's associativity *)
      intros A B C x f g. unfold eq1, Eq1_writerT. cbn.
      rewrite bind_bind.
      apply Proper_bind. reflexivity.
      repeat red; intros u.
      rewrite bind_bind, bind_bind.
      apply Proper_bind. reflexivity.
      repeat red; intros v.
      rewrite bind_ret_l. cbn.
      rewrite bind_bind.
      apply Proper_bind. reflexivity.
      repeat red; intros z.
      rewrite bind_ret_l. cbn.
      rewrite writer_assoc. reflexivity.
    - (* Proper_bind *)
      repeat intro. unfold eq1, Eq1_writerT in *. cbn.
      apply Proper_bind.
      + exact H.
      + repeat red; intros v.
        apply Proper_bind.
        * apply H0.
        * repeat red; intros z. reflexivity.
  Qed.

End WriterT.

(* ================================================================= *)
(** ** Ordered lifts, for [Lib/Monad/OrderedMonad.v]                   *)
(* ================================================================= *)

(** Each transformer lifts an ordered monad pointwise.  Theorems, not
    instances: they are recursive in the base monad. *)

From Coq Require Import Relation_Definitions.
From Incorrectness.Lib.Monad Require Import OrderedMonad.

Section OrderedOptionT.
  Context {M : Type -> Type} {MonadM : Monad M} {Eq1M : Eq1 M}.
  Context (le : forall A, relation (M A)).

  Definition le_optionT : forall A, relation (optionT M A) :=
    fun A x y => le (option A) (unOptionT x) (unOptionT y).

  Theorem OrderedMonad_optionT :
    OrderedMonad M le ->
    @OrderedMonad (optionT M) _ (@Eq1_optionT M Eq1M) le_optionT.
  Proof.
    intros [Hpre Heq Hbind]. constructor.
    - intro A. destruct (Hpre (option A)) as [Hr Ht]. constructor.
      + intro x. apply Hr.
      + intros x y z. apply Ht.
    - intros A x y H. exact (Heq _ _ _ H).
    - intros A B m1 m2 Hm k1 k2 Hk. unfold le_optionT. cbn.
      apply Hbind; [ exact Hm |].
      intros [a|]; [ exact (Hk a) | apply (Hpre (option B)) ].
  Qed.
End OrderedOptionT.

Section OrderedStateT.
  Context {St : Type} {M : Type -> Type} {MonadM : Monad M} {Eq1M : Eq1 M}.
  Context (le : forall A, relation (M A)).

  #[local] Existing Instance Monad_stateT.

  Definition le_stateT : forall A, relation (stateT St M A) :=
    fun A x y => forall s, le (A * St)%type (runStateT x s) (runStateT y s).

  Theorem OrderedMonad_stateT :
    OrderedMonad M le ->
    @OrderedMonad (stateT St M) _ (@Eq1_stateT St M Eq1M) le_stateT.
  Proof.
    intros [Hpre Heq Hbind]. constructor.
    - intro A. destruct (Hpre (A * St)%type) as [Hr Ht]. constructor.
      + intros x s. apply Hr.
      + intros x y z H1 H2 s. exact (Ht _ _ _ (H1 s) (H2 s)).
    - intros A x y H s. exact (Heq _ _ _ (H s)).
    - intros A B m1 m2 Hm k1 k2 Hk s. cbn.
      apply Hbind; [ exact (Hm s) |].
      intros [a s']. exact (Hk a s').
  Qed.
End OrderedStateT.

Section OrderedReaderT.
  Context {Env : Type} {M : Type -> Type} {MonadM : Monad M} {Eq1M : Eq1 M}.
  Context (le : forall A, relation (M A)).

  #[local] Existing Instance Monad_readerT.

  Definition le_readerT : forall A, relation (readerT Env M A) :=
    fun A x y => forall e, le A (runReaderT x e) (runReaderT y e).

  Theorem OrderedMonad_readerT :
    OrderedMonad M le ->
    @OrderedMonad (readerT Env M) _ (@Eq1_readerT Env M Eq1M) le_readerT.
  Proof.
    intros [Hpre Heq Hbind]. constructor.
    - intro A. destruct (Hpre A) as [Hr Ht]. constructor.
      + intros x e. apply Hr.
      + intros x y z H1 H2 e. exact (Ht _ _ _ (H1 e) (H2 e)).
    - intros A x y H e. exact (Heq _ _ _ (H e)).
    - intros A B m1 m2 Hm k1 k2 Hk e. cbn.
      apply Hbind; [ exact (Hm e) | intro a; exact (Hk a e) ].
  Qed.
End OrderedReaderT.

Section OrderedEitherT.
  Context {T : Type} {M : Type -> Type} {MonadM : Monad M} {Eq1M : Eq1 M}.
  Context (le : forall A, relation (M A)).

  #[local] Existing Instance Monad_eitherT.

  Definition le_eitherT : forall A, relation (eitherT T M A) :=
    fun A x y => le (T + A)%type (unEitherT x) (unEitherT y).

  Theorem OrderedMonad_eitherT :
    OrderedMonad M le ->
    @OrderedMonad (eitherT T M) _ (@Eq1_eitherT T M Eq1M) le_eitherT.
  Proof.
    intros [Hpre Heq Hbind]. constructor.
    - intro A. destruct (Hpre (T + A)%type) as [Hr Ht]. constructor.
      + intro x. apply Hr.
      + intros x y z. apply Ht.
    - intros A x y H. exact (Heq _ _ _ H).
    - intros A B m1 m2 Hm k1 k2 Hk. unfold le_eitherT. cbn.
      apply Hbind; [ exact Hm |].
      intros [t|a]; [ apply (Hpre (T + B)%type) | exact (Hk a) ].
  Qed.
End OrderedEitherT.

Section OrderedWriterT.
  Context {Out : Type} (Mon : Monoid Out).
  Context {M : Type -> Type} {MonadM : Monad M} {Eq1M : Eq1 M}.
  Context (le : forall A, relation (M A)).

  #[local] Existing Instance Monad_writerT.

  Definition le_writerT : forall A, relation (writerT Mon M A) :=
    fun A x y => le (pprod A Out) (runWriterT x) (runWriterT y).

  (** The appended output is a [ret] in the innermost position, so the
      monoid laws are not needed here — only reflexivity at that [ret]. *)
  Theorem OrderedMonad_writerT :
    OrderedMonad M le ->
    @OrderedMonad (writerT Mon M) _ (@Eq1_writerT Out Mon M Eq1M) le_writerT.
  Proof.
    intros [Hpre Heq Hbind]. constructor.
    - intro A. destruct (Hpre (pprod A Out)) as [Hr Ht]. constructor.
      + intro x. apply Hr.
      + intros x y z. apply Ht.
    - intros A x y H. exact (Heq _ _ _ H).
    - intros A B m1 m2 Hm k1 k2 Hk. unfold le_writerT. cbn.
      apply Hbind; [ exact Hm |].
      intro v. apply Hbind; [ exact (Hk (pfst v)) |].
      intro z. apply (Hpre (pprod B Out)).
  Qed.
End OrderedWriterT.


(* ================================================================= *)
(** ** Monad-morphism lifts, for [Lib/Monad/OrderedMonad.v]            *)
(* ================================================================= *)

(** Each transformer acts on monad morphisms: a morphism between two base
    monads, applied under the transformer, is a morphism between the
    transformed monads.  Theorems, not instances: they are recursive in the
    base monad. *)

Section MorphismLifts.
  Context {M W : Type -> Type} {MonadM : Monad M} {MonadW : Monad W}
          {Eq1M : Eq1 M} {Eq1W : Eq1 W}
          {EqW : @Eq1Equivalence W MonadW Eq1W}
          {LawsW : @MonadLawsE W Eq1W MonadW}.

  #[local] Existing Instance Monad_stateT.

  Definition optionT_map (σ : forall A, M A -> W A)
    : forall A, optionT M A -> optionT W A :=
    fun A m => mkOptionT (σ (option A) (unOptionT m)).

  Theorem MonadMorphism_optionT (σ : forall A, M A -> W A) :
    @MonadMorphism M W MonadM MonadW Eq1M Eq1W σ ->
    @MonadMorphism (optionT M) (optionT W)
      (@Monad_optionT M MonadM) (@Monad_optionT W MonadW)
      (@Eq1_optionT M Eq1M) (@Eq1_optionT W Eq1W) (optionT_map σ).
  Proof.
    intro Hσ. constructor.
    - intros A x y Hxy. exact (mm_proper Hσ _ _ Hxy).
    - intros A a. exact (mm_ret Hσ (Some a)).
    - intros A B x k.
      change (eq1
                (σ (option B)
                   (bind (unOptionT x)
                      (fun o => match o with
                                | None => ret None
                                | Some a => unOptionT (k a)
                                end)))
                (bind (σ (option A) (unOptionT x))
                   (fun o => match o with
                             | None => ret None
                             | Some a => σ (option B) (unOptionT (k a))
                             end))).
      etransitivity; [ apply (mm_bind Hσ) |].
      apply Proper_bind; [ reflexivity |].
      intros [a|]; [ reflexivity | exact (mm_ret Hσ None) ].
  Qed.

  Definition stateT_map (St : Type) (σ : forall A, M A -> W A)
    : forall A, stateT St M A -> stateT St W A :=
    fun A m => mkStateT (fun s => σ (A * St)%type (runStateT m s)).

  Theorem MonadMorphism_stateT (St : Type) (σ : forall A, M A -> W A) :
    @MonadMorphism M W MonadM MonadW Eq1M Eq1W σ ->
    @MonadMorphism (stateT St M) (stateT St W)
      (@Monad_stateT St M MonadM) (@Monad_stateT St W MonadW)
      (@Eq1_stateT St M Eq1M) (@Eq1_stateT St W Eq1W) (stateT_map St σ).
  Proof.
    intro Hσ. constructor.
    - intros A x y Hxy s. exact (mm_proper Hσ _ _ (Hxy s)).
    - intros A a s. exact (mm_ret Hσ (a, s)).
    - intros A B x k s.
      etransitivity;
        [ exact (mm_bind Hσ (runStateT x s)
                   (fun vs => let (v, s') := vs in runStateT (k v) s')) |].
      apply Proper_bind; [ reflexivity | intros [v s']; reflexivity ].
  Qed.

  Definition readerT_map (Env : Type) (σ : forall A, M A -> W A)
    : forall A, readerT Env M A -> readerT Env W A :=
    fun A m => mkReaderT (fun e => σ A (runReaderT m e)).

  Theorem MonadMorphism_readerT (Env : Type) (σ : forall A, M A -> W A) :
    @MonadMorphism M W MonadM MonadW Eq1M Eq1W σ ->
    @MonadMorphism (readerT Env M) (readerT Env W)
      (@Monad_readerT Env M MonadM) (@Monad_readerT Env W MonadW)
      (@Eq1_readerT Env M Eq1M) (@Eq1_readerT Env W Eq1W) (readerT_map Env σ).
  Proof.
    intro Hσ. constructor.
    - intros A x y Hxy e. exact (mm_proper Hσ _ _ (Hxy e)).
    - intros A a e. exact (mm_ret Hσ a).
    - intros A B x k e.
      etransitivity;
        [ exact (mm_bind Hσ (runReaderT x e) (fun v => runReaderT (k v) e)) |].
      apply Proper_bind; [ reflexivity | intro v; reflexivity ].
  Qed.

  Definition eitherT_map (T : Type) (σ : forall A, M A -> W A)
    : forall A, eitherT T M A -> eitherT T W A :=
    fun A m => mkEitherT (σ (T + A)%type (unEitherT m)).

  Theorem MonadMorphism_eitherT (T : Type) (σ : forall A, M A -> W A) :
    @MonadMorphism M W MonadM MonadW Eq1M Eq1W σ ->
    @MonadMorphism (eitherT T M) (eitherT T W)
      (@Monad_eitherT T M MonadM) (@Monad_eitherT T W MonadW)
      (@Eq1_eitherT T M Eq1M) (@Eq1_eitherT T W Eq1W) (eitherT_map T σ).
  Proof.
    intro Hσ. constructor.
    - intros A x y Hxy. exact (mm_proper Hσ _ _ Hxy).
    - intros A a. exact (mm_ret Hσ (inr a)).
    - intros A B x k.
      change (eq1
                (σ (T + B)%type
                   (bind (unEitherT x)
                      (fun e => match e with
                                | inl t => ret (inl t)
                                | inr a => unEitherT (k a)
                                end)))
                (bind (σ (T + A)%type (unEitherT x))
                   (fun e => match e with
                             | inl t => ret (inl t)
                             | inr a => σ (T + B)%type (unEitherT (k a))
                             end))).
      etransitivity; [ apply (mm_bind Hσ) |].
      apply Proper_bind; [ reflexivity |].
      intros [t|a]; [ exact (mm_ret Hσ (inl t)) | reflexivity ].
  Qed.

  (** The output append is a [ret], so it needs [mm_ret]; everything else
      is [mm_bind] twice.  The monoid laws play no part. *)
  Definition writerT_map (Out : Type) (Mon : Monoid Out)
    (σ : forall A, M A -> W A)
    : forall A, writerT Mon M A -> writerT Mon W A :=
    fun A m => mkWriterT _ (σ (pprod A Out) (runWriterT m)).

  Theorem MonadMorphism_writerT (Out : Type) (Mon : Monoid Out)
    (σ : forall A, M A -> W A) :
    @MonadMorphism M W MonadM MonadW Eq1M Eq1W σ ->
    @MonadMorphism (writerT Mon M) (writerT Mon W)
      (@Monad_writerT Out Mon M MonadM) (@Monad_writerT Out Mon W MonadW)
      (@Eq1_writerT Out Mon M Eq1M) (@Eq1_writerT Out Mon W Eq1W)
      (writerT_map Out Mon σ).
  Proof.
    intro Hσ. constructor.
    - intros A x y Hxy. exact (mm_proper Hσ _ _ Hxy).
    - intros A a. exact (mm_ret Hσ (ppair a (monoid_unit Mon))).
    - intros A B x k. unfold eq1, Eq1_writerT, writerT_map. cbn.
      etransitivity; [ apply (mm_bind Hσ) |].
      apply Proper_bind; [ reflexivity |].
      repeat red; intros v.
      etransitivity; [ apply (mm_bind Hσ) |].
      apply Proper_bind; [ reflexivity |].
      repeat red; intros z.
      exact (mm_ret Hσ (ppair (pfst z) (monoid_plus Mon (psnd v) (psnd z)))).
  Qed.
End MorphismLifts.

(** An ordered isomorphism lifts through [stateT], pointwise in the
    initial state. *)
Definition OrderedMonadIso_stateT (St : Type) {M N : Type -> Type}
  {MonadM : Monad M} {MonadN : Monad N} {Eq1M : Eq1 M} {Eq1N : Eq1 N}
  {EqM : @Eq1Equivalence M MonadM Eq1M} {EqN : @Eq1Equivalence N MonadN Eq1N}
  {LawsM : @MonadLawsE M Eq1M MonadM} {LawsN : @MonadLawsE N Eq1N MonadN}
  {leM : forall A, relation (M A)} {leN : forall A, relation (N A)}
  (I : @OrderedMonadIso M N MonadM MonadN Eq1M Eq1N leM leN) :
  @OrderedMonadIso (stateT St M) (stateT St N)
    (@Monad_stateT St M MonadM) (@Monad_stateT St N MonadN)
    (@Eq1_stateT St M Eq1M) (@Eq1_stateT St N Eq1N)
    (@le_stateT St M leM) (@le_stateT St N leN) :=
  {| omi_to := stateT_map St (omi_to I) ;
     omi_from := stateT_map St (omi_from I) ;
     omi_to_morphism := MonadMorphism_stateT St (omi_to I) (omi_to_morphism I) ;
     omi_from_morphism := MonadMorphism_stateT St (omi_from I) (omi_from_morphism I) ;
     omi_from_to := fun A m s => omi_from_to I (A * St)%type (runStateT m s) ;
     omi_to_from := fun A n s => omi_to_from I (A * St)%type (runStateT n s) ;
     omi_to_order := fun A x y =>
       conj (fun H s => proj1 (omi_to_order I (A * St)%type _ _) (H s))
            (fun H s => proj2 (omi_to_order I (A * St)%type (runStateT x s) (runStateT y s))
                          (H s)) ;
     omi_from_order := fun A x y =>
       conj (fun H s => proj1 (omi_from_order I (A * St)%type _ _) (H s))
            (fun H s => proj2 (omi_from_order I (A * St)%type (runStateT x s) (runStateT y s))
                          (H s)) |}.

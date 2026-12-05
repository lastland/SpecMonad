(** * Relations between two monads: the monadic relations of DM4All

    DM4All (Def. 3; [theories/sprop/SPropMonadicStructures.v],
    [MonadRelation]) calls a family of relations [R A] between [M A] and
    [W A] a monadic relation when it holds at [ret] and is preserved by
    [bind].  There [M] is a computational monad, [W] a specification monad,
    and the graph of a monad morphism is the first example.  Here the same
    criterion is stated for any two monads.  It is for a pair of monads
    what monotonicity of [bind] is for one: the order of an ordered monad is
    a monad relation from the monad to itself
    ([MonadRelation_OrderedMonad]).

    Monad morphisms pull a monad relation back ([MonadRelation_pullback]).

    The criterion is modular in the two ways a monad of this development is
    built.

    A monad relation lifts through each monad transformer
    ([MonadRelation_stateT], [MonadRelation_optionT],
    [MonadRelation_readerT], [MonadRelation_eitherT],
    [MonadRelation_writerT]), pointwise, as an order does
    ([Lib/Monad/TransformerLaws.v]).  That is every transformer ExtLib
    gives a [MonadT] instance for except [contT], whose [bind] never calls
    the base [bind] and so leaves [mr_bind] nothing to apply; relating two
    continuation monads needs the relation to quantify over RELATED
    continuations, which is a different construction, not this one. *)

From Coq Require Import Morphisms RelationClasses Relation_Definitions.
From ExtLib Require Import Monad StateMonad OptionMonad ReaderMonad WriterMonad
  EitherMonad Monoid PPair.
From ITree Require Import Basics.Monad.
From Incorrectness.Lib.Monad Require Import OrderedMonad.

Class MonadRelation (M N : Type -> Type) {MonadM : Monad M} {MonadN : Monad N}
  (R : forall A, M A -> N A -> Prop) : Prop := {
  mr_ret : forall A (a : A), R A (ret a) (ret a);
  mr_bind : forall A B (m : M A) (n : N A) (k : A -> M B) (k' : A -> N B),
    R A m n -> (forall a, R B (k a) (k' a)) -> R B (bind m k) (bind n k')
}.

Section Generic.
  Context {M N : Type -> Type} {MonadM : Monad M} {MonadN : Monad N}.

  (** The criterion does not see which monad is written first. *)
  Theorem MonadRelation_flip (R : forall A, M A -> N A -> Prop) :
    @MonadRelation M N MonadM MonadN R ->
    @MonadRelation N M MonadN MonadM (fun A n m => R A m n).
  Proof.
    intros [Hret Hbind]. constructor.
    - exact Hret.
    - intros A B n m k' k. exact (Hbind A B m n k k').
  Qed.

  (** Transport along a pointwise-equivalent relation. *)
  Theorem MonadRelation_iff (R R' : forall A, M A -> N A -> Prop) :
    (forall A m n, R A m n <-> R' A m n) ->
    @MonadRelation M N MonadM MonadN R -> @MonadRelation M N MonadM MonadN R'.
  Proof.
    intros E [Hret Hbind]. constructor.
    - intros A a. apply E. exact (Hret A a).
    - intros A B m n k k' Hm Hk. apply E.
      apply Hbind; [ apply E; exact Hm | intro a; apply E; exact (Hk a) ].
  Qed.

  (** Two monad relations hold together. *)
  Theorem MonadRelation_conj (R R' : forall A, M A -> N A -> Prop) :
    @MonadRelation M N MonadM MonadN R -> @MonadRelation M N MonadM MonadN R' ->
    @MonadRelation M N MonadM MonadN (fun A m n => R A m n /\ R' A m n).
  Proof.
    intros [Hret Hbind] [Hret' Hbind']. constructor.
    - intros A a. exact (conj (Hret A a) (Hret' A a)).
    - intros A B m n k k' [Hm Hm'] Hk. split.
      + exact (Hbind A B m n k k' Hm (fun a => proj1 (Hk a))).
      + exact (Hbind' A B m n k k' Hm' (fun a => proj2 (Hk a))).
  Qed.

  (** Monad morphisms pull a monad relation back, provided the relation does
      not tell apart what the morphism laws identify. *)
  Theorem MonadRelation_pullback {M' N' : Type -> Type}
    {MonadM' : Monad M'} {MonadN' : Monad N'}
    (R : forall A, M' A -> N' A -> Prop)
    (eqM : forall A, relation (M' A)) (eqN : forall A, relation (N' A))
    (f : forall A, M A -> M' A) (g : forall A, N A -> N' A) :
    (forall A x x' y y', eqM A x x' -> eqN A y y' -> R A x' y' -> R A x y) ->
    (forall A (a : A), eqM A (f A (ret a)) (ret a)) ->
    (forall A B (m : M A) (k : A -> M B),
        eqM B (f B (bind m k)) (bind (f A m) (fun a => f B (k a)))) ->
    (forall A (a : A), eqN A (g A (ret a)) (ret a)) ->
    (forall A B (n : N A) (k : A -> N B),
        eqN B (g B (bind n k)) (bind (g A n) (fun a => g B (k a)))) ->
    @MonadRelation M' N' MonadM' MonadN' R ->
    @MonadRelation M N MonadM MonadN (fun A m n => R A (f A m) (g A n)).
  Proof.
    intros Hresp Hfr Hfb Hgr Hgb [Hret Hbind]. constructor.
    - intros A a. exact (Hresp A _ _ _ _ (Hfr A a) (Hgr A a) (Hret A a)).
    - intros A B m n k k' Hm Hk.
      exact (Hresp B _ _ _ _ (Hfb A B m k) (Hgb A B n k')
               (Hbind A B (f A m) (g A n) (fun a => f B (k a)) (fun a => g B (k' a))
                  Hm Hk)).
  Qed.
End Generic.

Theorem MonadRelation_OrderedMonad {W : Type -> Type} {MonadW : Monad W} {Eq1W : Eq1 W}
  (le : forall A, relation (W A)) :
  OrderedMonad W le -> @MonadRelation W W MonadW MonadW le.
Proof.
  intros [Hpre _ Hbind]. constructor.
  - intros A a. destruct (Hpre A) as [Hr _]. apply Hr.
  - intros A B m n k k' Hm Hk. exact (Hbind A B m n Hm k k' Hk).
Qed.

(* ================================================================= *)
(** ** Monad transformers                                            *)
(* ================================================================= *)

(** Each transformer lifts a monad relation pointwise: in the start state,
    at the result type [option A], in the environment. *)

Section Transformers.
  Context {M N : Type -> Type} {MonadM : Monad M} {MonadN : Monad N}.
  Context (R : forall A, M A -> N A -> Prop).

  Theorem MonadRelation_stateT (St : Type) :
    @MonadRelation M N MonadM MonadN R ->
    @MonadRelation (stateT St M) (stateT St N)
      (@Monad_stateT St M MonadM) (@Monad_stateT St N MonadN)
      (fun A m n => forall s, R (A * St)%type (runStateT m s) (runStateT n s)).
  Proof.
    intros [Hret Hbind]. constructor.
    - intros A a s. cbn. apply Hret.
    - intros A B m n k k' Hm Hk s. cbn.
      apply Hbind; [ exact (Hm s) |].
      intros [a s']. exact (Hk a s').
  Qed.

  Theorem MonadRelation_optionT :
    @MonadRelation M N MonadM MonadN R ->
    @MonadRelation (optionT M) (optionT N)
      (@Monad_optionT M MonadM) (@Monad_optionT N MonadN)
      (fun A m n => R (option A) (unOptionT m) (unOptionT n)).
  Proof.
    intros [Hret Hbind]. constructor.
    - intros A a. cbn. apply Hret.
    - intros A B m n k k' Hm Hk. cbn.
      apply Hbind; [ exact Hm |].
      intros [a|]; [ exact (Hk a) | apply Hret ].
  Qed.

  (** The environment is not threaded, so this is the base relation at a
      fixed [e]. *)
  Theorem MonadRelation_readerT (Env : Type) :
    @MonadRelation M N MonadM MonadN R ->
    @MonadRelation (readerT Env M) (readerT Env N)
      (@Monad_readerT Env M MonadM) (@Monad_readerT Env N MonadN)
      (fun A m n => forall e, R A (runReaderT m e) (runReaderT n e)).
  Proof.
    intros [Hret Hbind]. constructor.
    - intros A a e. cbn. apply Hret.
    - intros A B m n k k' Hm Hk e. cbn.
      apply Hbind; [ exact (Hm e) | intro a; exact (Hk a e) ].
  Qed.

  (** As [optionT]: the failure branch is a [ret], so it is covered by
      [mr_ret] rather than by the continuations. *)
  Theorem MonadRelation_eitherT (T : Type) :
    @MonadRelation M N MonadM MonadN R ->
    @MonadRelation (eitherT T M) (eitherT T N)
      (@Monad_eitherT T M MonadM) (@Monad_eitherT T N MonadN)
      (fun A m n => R (T + A)%type (unEitherT m) (unEitherT n)).
  Proof.
    intros [Hret Hbind]. constructor.
    - intros A a. cbn. apply Hret.
    - intros A B m n k k' Hm Hk. cbn.
      apply Hbind; [ exact Hm |].
      intros [t|a]; [ apply Hret | exact (Hk a) ].
  Qed.

  (** The only one whose [bind] calls the base [bind] twice.  The appended
      output sits under a [ret], so [mr_ret] closes it and the monoid laws
      are not needed. *)
  Theorem MonadRelation_writerT (Out : Type) (Mon : Monoid Out) :
    @MonadRelation M N MonadM MonadN R ->
    @MonadRelation (writerT Mon M) (writerT Mon N)
      (@Monad_writerT Out Mon M MonadM) (@Monad_writerT Out Mon N MonadN)
      (fun A m n => R (pprod A Out) (runWriterT m) (runWriterT n)).
  Proof.
    intros [Hret Hbind]. constructor.
    - intros A a. cbn. apply Hret.
    - intros A B m n k k' Hm Hk. cbn.
      apply Hbind; [ exact Hm |].
      intro v. apply Hbind; [ exact (Hk (pfst v)) |].
      intro z. apply Hret.
  Qed.
End Transformers.

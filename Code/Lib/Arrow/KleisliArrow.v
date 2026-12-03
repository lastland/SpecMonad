(** * The Kleisli arrow of a monad.

    The carrier is ITree's [Kleisli M A B], that is [A -> M B], with its
    [pure] and its composition [cat].  [arr_first] and [arr_left] return
    the untouched component, and [arr_app] applies the stored arrow.  Two
    arrows are equal when they agree at every input up to [eq1], which is
    ITree's [eq2] on [Kleisli].  The laws follow from [MonadLawsE].

    The dictionaries are definitions, not instances: [Kleisli M A B]
    unfolds to a function type, so an instance keyed on it would also
    answer for other arrows during typeclass search.

    With state, and with state and failure, the monad of the transformed
    arrow at the unit input is [stateT S M], and [stateT S (optionT M)]:
    [toStateKleisli] and [toStateExcKleisli] are monad morphisms with
    two-sided inverses. *)

From Coq Require Import Morphisms RelationClasses RelationPairs.
From ExtLib Require Import Monad StateMonad OptionMonad.
From ITree Require Import Basics.Monad.
From ITree Require Basics.CategoryOps Basics.CategoryKleisli Basics.CategoryKleisliFacts.
From Incorrectness.Lib.Arrow Require Import
  Arrow ArrowMonad OptionArrowT StateArrowT.
From Incorrectness.Lib.Monad Require Import OrderedMonad TransformerLaws.

(** Expose the binds and returns of Kleisli [pure] and [cat]. *)
Local Ltac kunfold :=
  unfold CategoryKleisli.pure, CategoryOps.cat, CategoryKleisli.Cat_Kleisli in *; cbn in *.

(** Reassociate binds and cancel returns, under binders too. *)
Local Ltac monad_norm :=
  kunfold; repeat (cbn; first [ setoid_rewrite bind_bind | setoid_rewrite bind_ret_l ]).

Section KleisliArrow.
  Context {M : Type -> Type} {MM : Monad M} {EM : Eq1 M}
    {EQM : @Eq1Equivalence M MM EM}.

  Local Notation K := (CategoryKleisli.Kleisli M).

  Definition Arrow_Kleisli : Arrow K :=
    {| arr_pure := fun A B (f : A -> B) => @CategoryKleisli.pure M MM A B f;
       arr_comp := fun A B C (f : K A B) (g : K B C) => CategoryOps.cat f g;
       arr_first := fun A B C (f : K A B) (p : A * C) =>
         let '(a, c) := p in bind (f a) (fun b => ret (b, c)) |}.

  Definition ArrowChoice_Kleisli : @ArrowChoice K Arrow_Kleisli :=
    {| arr_left := fun A B C (f : K A B) (x : A + C) =>
         match x with
         | inl a => bind (f a) (fun b => ret (inl b))
         | inr c => ret (inr c)
         end |}.

  Definition ArrowApply_Kleisli : @ArrowApply K Arrow_Kleisli :=
    {| arr_app := fun A B (p : K A B * A) => let '(f, a) := p in f a |}.

  Definition ArrowEq_Kleisli : ArrowEq K :=
    {| arrow_eq := fun A B (f g : K A B) => CategoryOps.eq2 f g;
       arrow_eq_equiv := fun A B => CategoryKleisliFacts.Equivalence_Kleisli_eq2 |}.
End KleisliArrow.

Section KleisliArrowLaws.
  Context {M : Type -> Type} {MM : Monad M} {EM : Eq1 M}
    {EQM : @Eq1Equivalence M MM EM} {LM : @MonadLawsE M EM MM}.

  Local Notation K := (CategoryKleisli.Kleisli M).
  Local Notation KA := (@Arrow_Kleisli M MM).
  Local Notation KC := (@ArrowChoice_Kleisli M MM).
  Local Notation KX := (@ArrowApply_Kleisli M MM).
  Local Notation KE := (@ArrowEq_Kleisli M MM EM EQM).

  Lemma ArrowLaws_Kleisli : @ArrowLaws K KA KE.
  Proof.
    constructor; cbn.
    - intros A B f. exact (@CategoryKleisliFacts.CatIdL_Kleisli M EM MM EQM LM A B f).
    - intros A B f. exact (@CategoryKleisliFacts.CatIdR_Kleisli M EM MM EQM LM A B f).
    - intros A B C D f g h.
      exact (@CategoryKleisliFacts.CatAssoc_Kleisli M EM MM EQM LM A B C D f g h).
    - intros A B C f g. exact (@CategoryKleisliFacts.compose_pure M EM MM EQM LM A B C f g).
    - intros A B C f [a c]. kunfold. rewrite bind_ret_l. reflexivity.
    - intros A B C D f g [a c]. monad_norm. reflexivity.
    - intros A B C f [a c]. monad_norm. cbn. apply bind_ret_r.
    - intros A B C D f [[a c] d]. monad_norm. reflexivity.
    - intros X Y Z f f' Hf g g' Hg a. kunfold.
      apply Proper_bind; [ apply Hf | intro b; apply Hg ].
    - intros X Y Z f f' Hf [a c]. kunfold.
      apply Proper_bind; [ apply Hf | intro b; reflexivity ].
    - intros A B C D f g [a c]. monad_norm. reflexivity.
    - intros X Y f g H a. kunfold. rewrite (H a). reflexivity.
  Qed.

  Lemma ArrowChoiceLaws_Kleisli : @ArrowChoiceLaws K KA KC KE.
  Proof.
    constructor; cbn.
    - intros A B C f [a | c]; monad_norm; reflexivity.
    - intros A B C D f g [a | d]; monad_norm; reflexivity.
    - intros A B C f a. monad_norm. reflexivity.
    - intros A B C D f [[a | c] | d]; monad_norm; reflexivity.
    - intros A B C D f g [a | c]; monad_norm; reflexivity.
    - intros A B C D f [[a | c] d]; monad_norm; reflexivity.
    - intros A B C f g H [a | c]; kunfold.
      + apply Proper_bind; [ apply H | intro b; reflexivity ].
      + reflexivity.
  Qed.

  Lemma ArrowApplyLaws_Kleisli : @ArrowApplyLaws K KA KX KE.
  Proof.
    constructor; cbn.
    - intros A B f a. kunfold. rewrite bind_ret_l. reflexivity.
    - intros A B [x y]. monad_norm. reflexivity.
    - intros A B C g [f a]. monad_norm. reflexivity.
    - intros A B C h [f a]. monad_norm. reflexivity.
    - intros X A B u v H x. kunfold. rewrite !bind_ret_l.
      destruct (H x) as [Hf Ha].
      destruct (u x) as [f a], (v x) as [g b].
      unfold RelCompFun in Hf, Ha. cbn in Hf, Ha. subst b.
      apply Hf.
  Qed.
End KleisliArrowLaws.

(** ** The monads of the state and state-and-failure Kleisli arrows *)

Section StateKleisli.
  Context {M : Type -> Type} {MM : Monad M} {EM : Eq1 M}
    {EQM : @Eq1Equivalence M MM EM} {LM : @MonadLawsE M EM MM}.
  Variable S : Type.

  Local Notation K := (CategoryKleisli.Kleisli M).
  Local Notation KA := (@Arrow_Kleisli M MM).
  Local Notation KC := (@ArrowChoice_Kleisli M MM).
  Local Notation KX := (@ArrowApply_Kleisli M MM).
  Local Notation KE := (@ArrowEq_Kleisli M MM EM EQM).
  Local Notation KL := (@ArrowLaws_Kleisli M MM EM EQM LM).
  Local Notation KCL := (@ArrowChoiceLaws_Kleisli M MM EM EQM LM).
  Local Notation KXL := (@ArrowApplyLaws_Kleisli M MM EM EQM LM).

  Local Notation StK := (stateArrT S K).
  Local Notation StKA := (@Arrow_stateArrT S K KA).
  Local Notation StKX := (@ArrowApply_stateArrT S K KA KX).
  Local Notation StKE := (@ArrowEq_stateArrT S K KE).

  Definition toStateKleisli {A} (m : stateT S M A) : StK unit A :=
    fun p => runStateT m (snd p).

  Definition fromStateKleisli {A} (f : StK unit A) : stateT S M A :=
    mkStateT (fun s => f (tt, s)).

  Lemma fromStateKleisli_toStateKleisli {A} (m : stateT S M A) :
    @eq1 (stateT S M) (@Eq1_stateT S M EM) A (fromStateKleisli (toStateKleisli m)) m.
  Proof. intro s. reflexivity. Qed.

  Lemma toStateKleisli_fromStateKleisli {A} (f : StK unit A) :
    @arrow_eq StK StKE unit A (toStateKleisli (fromStateKleisli f)) f.
  Proof. intros [[] s]. reflexivity. Qed.

  Theorem toStateKleisli_morphism :
    @MonadMorphism (stateT S M) (StK unit)
      (@Monad_stateT S M MM) (@Monad_Arrow StK StKA StKX unit)
      (@Eq1_stateT S M EM) (@Eq1_Arrow StK StKE unit)
      (@toStateKleisli).
  Proof.
    constructor.
    - intros A x y H [u s]. exact (H s).
    - intros A a [u s]. reflexivity.
    - intros A B x k. symmetry.
      etransitivity.
      { exact (bind_arrow_unit
                 (HL := @ArrowLaws_stateArrT S K KA KE KL)
                 (HAL := @ArrowApplyLaws_stateArrT S K KA KX KE KL KXL)
                 (toStateKleisli x) (fun a => toStateKleisli (k a))). }
      intros [u s]. kunfold.
      apply Proper_bind; [ reflexivity |].
      intros [a s']. monad_norm. reflexivity.
  Qed.

  Local Notation OK := (optionArrT K).
  Local Notation OKA := (@Arrow_optionArrT K KA KC).
  Local Notation OKC := (@ArrowChoice_optionArrT K KA KC).
  Local Notation OKX := (@ArrowApply_optionArrT K KA KC KX).
  Local Notation OKE := (@ArrowEq_optionArrT K KE).
  Local Notation StOK := (stateArrT S OK).
  Local Notation StOKA := (@Arrow_stateArrT S OK OKA).
  Local Notation StOKX := (@ArrowApply_stateArrT S OK OKA OKX).
  Local Notation StOKE := (@ArrowEq_stateArrT S OK OKE).

  Definition toStateExcKleisli {A} (m : stateT S (optionT M) A) : StOK unit A :=
    fun p => unOptionT (runStateT m (snd p)).

  Definition fromStateExcKleisli {A} (f : StOK unit A) : stateT S (optionT M) A :=
    mkStateT (fun s => mkOptionT (f (tt, s))).

  Lemma fromStateExcKleisli_toStateExcKleisli {A} (m : stateT S (optionT M) A) :
    @eq1 (stateT S (optionT M)) (@Eq1_stateT S (optionT M) (@Eq1_optionT M EM)) A
      (fromStateExcKleisli (toStateExcKleisli m)) m.
  Proof.
    intro s. change (eq1 (unOptionT (runStateT m s)) (unOptionT (runStateT m s))).
    reflexivity.
  Qed.

  Lemma toStateExcKleisli_fromStateExcKleisli {A} (f : StOK unit A) :
    @arrow_eq StOK StOKE unit A (toStateExcKleisli (fromStateExcKleisli f)) f.
  Proof. intros [[] s]. reflexivity. Qed.

  Theorem toStateExcKleisli_morphism :
    @MonadMorphism (stateT S (optionT M)) (StOK unit)
      (@Monad_stateT S (optionT M) (@Monad_optionT M MM))
      (@Monad_Arrow StOK StOKA StOKX unit)
      (@Eq1_stateT S (optionT M) (@Eq1_optionT M EM)) (@Eq1_Arrow StOK StOKE unit)
      (@toStateExcKleisli).
  Proof.
    constructor.
    - intros A x y H [u s]. exact (H s).
    - intros A a [u s]. reflexivity.
    - intros A B x k. symmetry.
      etransitivity.
      { exact (bind_arrow_unit
                 (HL := @ArrowLaws_stateArrT S OK OKA OKE
                          (@ArrowLaws_optionArrT K KA KC KE KL KCL))
                 (HAL := @ArrowApplyLaws_stateArrT S OK OKA OKX OKE
                           (@ArrowLaws_optionArrT K KA KC KE KL KCL)
                           (@ArrowApplyLaws_optionArrT K KA KC KX KE KL KCL KXL))
                 (toStateExcKleisli x) (fun a => toStateExcKleisli (k a))). }
      intros [u s]. kunfold.
      apply Proper_bind; [ reflexivity |].
      intros [[a s'] |]; monad_norm.
      + apply bind_ret_r.
      + reflexivity.
  Qed.
End StateKleisli.

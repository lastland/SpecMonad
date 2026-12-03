(** * Arrow laws and morphisms through a faithful arrow morphism.

    An arrow morphism [map] is faithful when [map f ≈ map g] implies
    [f ≈ g].  A faithful morphism into a lawful arrow reflects every law:
    [ArrowLaws], [ArrowChoiceLaws], and [ArrowApplyLaws] of the target give
    the same laws in the source.  If [G] is a faithful arrow morphism into
    a lawful arrow and [G ∘ F] is an arrow morphism, then [F] is an arrow
    morphism ([factor_ArrowMorphism]).  For composition, [G (F (f >>> g))]
    and [G (F f >>> F g)] are both equivalent to [G (F f) >>> G (F g)], so
    [F (f >>> g) ≈ F f >>> F g] because [G] is faithful; the other
    operations work the same way.  A map pointwise equivalent to an arrow
    morphism into a lawful arrow is an arrow morphism ([ArrowMorphism_ext]).
    All dictionaries are explicit. *)

From Coq Require Import Morphisms RelationClasses RelationPairs.
From Incorrectness.Lib.Arrow Require Import Arrow ArrowMorphism.

Definition ArrowFaithful {src dst : Type -> Type -> Type}
  (SE : ArrowEq src) (DE : ArrowEq dst)
  (map : forall A B, src A B -> dst A B) : Prop :=
  forall A B (f g : src A B),
    @arrow_eq dst DE A B (map A B f) (map A B g) -> @arrow_eq src SE A B f g.

(** ** Naturality of [arr_second] in the untouched component *)

Section SecondNatural.
  Context {arr : Type -> Type -> Type}
    {HA : Arrow arr} {HE : ArrowEq arr} {HL : @ArrowLaws arr HA HE}.

  Local Notation "f >>> g" := (@arr_comp arr HA _ _ _ f g)
    (at level 50, left associativity).
  Local Notation pure := (@arr_pure arr HA _ _).
  Local Notation first := (@arr_first arr HA _ _ _).
  Local Notation eqA := (@arrow_eq arr HE _ _).
  Local Notation cassoc := (@comp_assoc arr HA HE HL).
  Local Notation cprop := (@comp_proper arr HA HE HL).
  Local Notation pcomp := (@pure_comp arr HA HE HL).

  Lemma second_natural {A B X Y} (g : arr A B) (k : X -> Y) :
    eqA (pure (fun p : X * A => let '(x, a) := p in (k x, a)) >>> arr_second g)
        (arr_second g >>> pure (fun p : X * B => let '(x, b) := p in (k x, b))).
  Proof.
    unfold arr_second.
    transitivity
      (pure swap >>>
       (pure (fun p : A * X => let '(a, x) := p in (a, k x)) >>>
        (first g >>> pure swap))).
    { etransitivity. { symmetry. apply cassoc. }
      etransitivity. 2: { apply cassoc. }
      apply cprop. 2: reflexivity.
      etransitivity. { apply pcomp. }
      symmetry. etransitivity. { apply pcomp. }
      apply (@pure_proper arr HA HE HL). intros [x a]. reflexivity. }
    transitivity
      (pure swap >>>
       (first g >>>
        (pure (fun p : B * X => let '(b, x) := p in (b, k x)) >>> pure swap))).
    { apply cprop. 1: reflexivity.
      etransitivity. { symmetry. apply cassoc. }
      etransitivity. 2: { apply cassoc. }
      apply cprop. 2: reflexivity.
      symmetry. apply (@first_natural arr HA HE HL). }
    symmetry.
    etransitivity. { apply cassoc. }
    apply cprop. 1: reflexivity.
    etransitivity. { apply cassoc. }
    apply cprop. 1: reflexivity.
    etransitivity. { apply pcomp. }
    symmetry. etransitivity. { apply pcomp. }
    apply (@pure_proper arr HA HE HL). intros [b x]. reflexivity.
  Qed.
End SecondNatural.

(** ** Reflection of the laws *)

Section Reflection.
  Context {src dst : Type -> Type -> Type}
    {SA : Arrow src} {SC : @ArrowChoice src SA} {SX : @ArrowApply src SA}
    {SE : ArrowEq src}
    {DA : Arrow dst} {DC : @ArrowChoice dst DA} {DX : @ArrowApply dst DA}
    {DE : ArrowEq dst}.
  Variable map : forall A B, src A B -> dst A B.
  Variable M : ArrowMorphism SA SC SX SE DA DC DX DE map.
  Hypothesis faithful : ArrowFaithful SE DE map.
  Variable DL : @ArrowLaws dst DA DE.
  Local Existing Instance DL.

  Local Notation dcomp := (@arr_comp dst DA _ _ _).
  Local Notation dpure := (@arr_pure dst DA _ _).
  Local Notation dapp := (@arr_app dst DA DX _ _).

  Theorem reflect_ArrowLaws : @ArrowLaws src SA SE.
  Proof.
    constructor; intros; try apply faithful; unfold arr_id.
    - rewrite (morphism_comp M), (morphism_pure M). apply comp_id_l.
    - rewrite (morphism_comp M), (morphism_pure M). apply comp_id_r.
    - rewrite !(morphism_comp M). apply comp_assoc.
    - rewrite (morphism_comp M), !(morphism_pure M). apply pure_comp.
    - rewrite (morphism_first M), !(morphism_pure M). apply first_pure.
    - rewrite (morphism_first M), !(morphism_comp M), !(morphism_first M).
      apply first_comp.
    - rewrite !(morphism_comp M), (morphism_first M), !(morphism_pure M).
      apply first_fst.
    - rewrite !(morphism_comp M), !(morphism_first M), !(morphism_pure M).
      apply first_assoc.
    - intros f f' Hf g g' Hg. apply faithful.
      rewrite !(morphism_comp M).
      apply comp_proper; apply (morphism_proper M); assumption.
    - intros f f' Hf. apply faithful.
      rewrite !(morphism_first M).
      apply first_proper. apply (morphism_proper M). exact Hf.
    - rewrite !(morphism_comp M), !(morphism_first M), !(morphism_pure M).
      apply first_natural.
    - intros f g H. apply faithful.
      rewrite !(morphism_pure M). apply pure_proper. exact H.
  Qed.

  Variable DCL : @ArrowChoiceLaws dst DA DC DE.
  Local Instance reflect_left_proper A B C :
    Proper (@arrow_eq dst DE A B ==> @arrow_eq dst DE (A + C)%type (B + C)%type)
      (@arr_left dst DA DC A B C) := @left_proper dst DA DC DE DCL A B C.

  Theorem reflect_ArrowChoiceLaws : @ArrowChoiceLaws src SA SC SE.
  Proof.
    constructor; intros; try apply faithful.
    - rewrite (morphism_left M), !(morphism_pure M). apply left_pure.
    - rewrite (morphism_left M), !(morphism_comp M), !(morphism_left M).
      apply left_comp.
    - rewrite !(morphism_comp M), (morphism_left M), !(morphism_pure M).
      apply left_inl.
    - rewrite !(morphism_comp M), !(morphism_left M), !(morphism_pure M).
      apply left_assoc.
    - rewrite !(morphism_comp M), !(morphism_left M), !(morphism_pure M).
      apply left_natural.
    - rewrite !(morphism_comp M), (morphism_first M), !(morphism_left M),
        (morphism_first M), !(morphism_pure M).
      apply first_left_dist.
    - intros f g H. apply faithful.
      rewrite !(morphism_left M).
      apply reflect_left_proper. apply (morphism_proper M). exact H.
  Qed.

  Variable DXL : @ArrowApplyLaws dst DA DX DE.

  (** Source application, read in the target, applies the image of the
      stored arrow. *)
  Local Lemma map_pure_app {X A B} (u : X -> (src A B * A)%type) :
    @arrow_eq dst DE X B
      (map X B (@arr_comp src SA _ _ _ (@arr_pure src SA _ _ u) (@arr_app src SA SX A B)))
      (dcomp (dpure (fun x => (map A B (fst (u x)), snd (u x)))) dapp).
  Proof.
    rewrite (morphism_comp M), (morphism_pure M), (morphism_app M).
    rewrite <- comp_assoc, pure_comp.
    apply comp_proper; [| reflexivity ].
    apply pure_proper. intro x. destruct (u x) as [f a]. reflexivity.
  Qed.

  Local Lemma map_first_pure_app {X A B} (k : X -> src A B) :
    @arrow_eq dst DE (X * A)%type B
      (map _ _ (@arr_comp src SA _ _ _
                  (@arr_first src SA _ _ A (@arr_pure src SA _ _ k))
                  (@arr_app src SA SX A B)))
      (dcomp (dpure (fun p : X * A => let '(x, a) := p in (map A B (k x), a))) dapp).
  Proof.
    rewrite (morphism_comp M), (morphism_first M), (morphism_pure M), (morphism_app M).
    rewrite first_pure, <- comp_assoc, pure_comp.
    apply comp_proper; [| reflexivity ].
    apply pure_proper. intros [x a]. reflexivity.
  Qed.

  Local Lemma map_second {A B C} (g : src A B) :
    @arrow_eq dst DE _ _ (map _ _ (@arr_second src SA A B C g))
      (@arr_second dst DA A B C (map A B g)).
  Proof.
    unfold arr_second.
    rewrite !(morphism_comp M), (morphism_first M), !(morphism_pure M).
    reflexivity.
  Qed.

  Theorem reflect_ArrowApplyLaws : @ArrowApplyLaws src SA SX SE.
  Proof.
    constructor; intros.
    - (* app_law *)
      apply faithful.
      rewrite map_pure_app. cbn [fst snd]. apply app_law.
    - (* app_unit *)
      apply faithful. unfold arr_id.
      rewrite map_first_pure_app, (morphism_pure M).
      etransitivity; [| apply (@app_unit dst DA DX DE DXL A B) ].
      rewrite first_pure.
      apply (@app_ext dst DA DX DE DXL). intros [x y]. split; [| reflexivity ].
      cbn. apply (morphism_pure M).
    - (* app_precompose *)
      apply faithful.
      transitivity
        (dcomp (dpure (fun p : src B C * A => let '(f, a) := p in (map B C f, a)))
           (dcomp (@arr_second dst DA _ _ _ (map A B g)) dapp)).
      + rewrite map_first_pure_app.
        rewrite <- (@app_precompose dst DA DX DE DXL), first_pure, <- comp_assoc, pure_comp.
        apply (@app_ext dst DA DX DE DXL). intros [f a]. split; [| reflexivity ].
        cbn. apply (morphism_comp M).
      + symmetry.
        rewrite (morphism_comp M (arr_second g) arr_app), map_second, (morphism_app M).
        etransitivity; [ symmetry; apply comp_assoc |].
        etransitivity; [| apply comp_assoc ].
        apply comp_proper; [| reflexivity ].
        symmetry. apply (@second_natural dst DA DE DL).
    - (* app_postcompose *)
      apply faithful.
      transitivity
        (dcomp (dpure (fun p : src A B * A => let '(f, a) := p in (map A B f, a)))
           (dcomp dapp (map B C h))).
      + rewrite map_first_pure_app.
        rewrite <- (@app_postcompose dst DA DX DE DXL), first_pure, <- comp_assoc, pure_comp.
        apply (@app_ext dst DA DX DE DXL). intros [f a]. split; [| reflexivity ].
        cbn. apply (morphism_comp M).
      + symmetry.
        rewrite (morphism_comp M arr_app h), (morphism_app M).
        apply comp_assoc.
    - (* app_ext *)
      intros u v H. cbv beta. apply faithful.
      rewrite !map_pure_app.
      apply (@app_ext dst DA DX DE DXL).
      intro x. destruct (H x) as [Hf Ha]. split; cbn [fst snd].
      + apply (morphism_proper M). exact Hf.
      + exact Ha.
  Qed.
End Reflection.

(** ** Factoring a morphism through a faithful one *)

Section Factor.
  Context {src mid dst : Type -> Type -> Type}
    {SA : Arrow src} {SC : @ArrowChoice src SA} {SX : @ArrowApply src SA}
    {SE : ArrowEq src}
    {MA : Arrow mid} {MC : @ArrowChoice mid MA} {MX : @ArrowApply mid MA}
    {ME : ArrowEq mid}
    {DA : Arrow dst} {DC : @ArrowChoice dst DA} {DX : @ArrowApply dst DA}
    {DE : ArrowEq dst}.
  Variables (F : forall A B, src A B -> mid A B)
    (G : forall A B, mid A B -> dst A B).
  Variable MG : ArrowMorphism MA MC MX ME DA DC DX DE G.
  Hypothesis G_faithful : ArrowFaithful ME DE G.
  Variable MGF : ArrowMorphism SA SC SX SE DA DC DX DE (fun A B f => G A B (F A B f)).
  Variable DL : @ArrowLaws dst DA DE.
  Local Existing Instance DL.

  Theorem factor_ArrowMorphism : ArrowMorphism SA SC SX SE MA MC MX ME F.
  Proof.
    constructor; intros.
    - intros f g H. apply G_faithful. exact (morphism_proper MGF _ _ H).
    - apply G_faithful.
      transitivity (@arr_pure dst DA A B h).
      + exact (morphism_pure MGF h).
      + symmetry. exact (morphism_pure MG h).
    - apply G_faithful.
      transitivity (@arr_comp dst DA _ _ _ (G _ _ (F _ _ f)) (G _ _ (F _ _ g))).
      + exact (morphism_comp MGF f g).
      + symmetry. exact (morphism_comp MG (F _ _ f) (F _ _ g)).
    - apply G_faithful.
      transitivity (@arr_first dst DA _ _ C (G _ _ (F _ _ f))).
      + exact (morphism_first MGF f).
      + symmetry. exact (morphism_first MG (F _ _ f)).
    - apply G_faithful.
      transitivity (@arr_left dst DA DC _ _ C (G _ _ (F _ _ f))).
      + exact (morphism_left MGF f).
      + symmetry. exact (morphism_left MG (F _ _ f)).
    - apply G_faithful.
      transitivity
        (@arr_comp dst DA _ _ _
           (@arr_pure dst DA _ _
              (fun p : src A B * A => let '(f, a) := p in (G A B (F A B f), a)))
           (@arr_app dst DA DX A B)).
      + exact (morphism_app MGF).
      + symmetry.
        rewrite (morphism_comp MG), (morphism_pure MG), (morphism_app MG).
        rewrite <- comp_assoc, pure_comp.
        apply comp_proper; [| reflexivity ].
        apply pure_proper. intros [f a]. reflexivity.
  Qed.
End Factor.

(** ** Pointwise equivalent maps *)

Section MorphismExt.
  Context {src dst : Type -> Type -> Type}
    {SA : Arrow src} {SC : @ArrowChoice src SA} {SX : @ArrowApply src SA}
    {SE : ArrowEq src}
    {DA : Arrow dst} {DC : @ArrowChoice dst DA} {DX : @ArrowApply dst DA}
    {DE : ArrowEq dst}.
  Variables (map map' : forall A B, src A B -> dst A B).
  Hypothesis E : forall A B (f : src A B),
    @arrow_eq dst DE A B (map A B f) (map' A B f).
  Variable M' : ArrowMorphism SA SC SX SE DA DC DX DE map'.
  Variable DL : @ArrowLaws dst DA DE.
  Variable DCL : @ArrowChoiceLaws dst DA DC DE.
  Variable DXL : @ArrowApplyLaws dst DA DX DE.
  Local Existing Instance DL.
  Local Instance ext_left_proper A B C :
    Proper (@arrow_eq dst DE A B ==> @arrow_eq dst DE (A + C)%type (B + C)%type)
      (@arr_left dst DA DC A B C) := @left_proper dst DA DC DE DCL A B C.

  Theorem ArrowMorphism_ext : ArrowMorphism SA SC SX SE DA DC DX DE map.
  Proof.
    constructor; intros.
    - intros f g H. rewrite !E. exact (morphism_proper M' _ _ H).
    - rewrite E. apply (morphism_pure M').
    - rewrite !E. apply (morphism_comp M').
    - rewrite !E. apply (morphism_first M').
    - rewrite !E. apply (morphism_left M').
    - rewrite E, (morphism_app M').
      apply (@app_ext dst DA DX DE DXL). intros [f a]. cbn.
      split; [ exact (symmetry (E A B f)) | reflexivity ].
  Qed.
End MorphismExt.

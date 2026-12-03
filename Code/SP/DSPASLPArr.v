(** * Property-only strongest-postcondition arrows: DSP and ASLP.

    A DSP or ASLP arrow has an ASP and a DSLP component, given by the
    paper's formulas.  A DSP arrow is the meet of its components and an
    ASLP arrow their join.  Each operation applies the ASP operation to
    the ASP components and the DSLP operation to the DSLP components, and
    conjoins (DSP) or disjoins (ASLP) the results.  The components of an
    arrow are dual, and the ASP and DSLP operations preserve duality, so
    the components of an operation's result are the operations on the
    components: taking a component is an arrow morphism.  The ASP
    component determines the arrow, so the laws of [ASPArr] carry over to
    [DSPArr] and [ASLPArr].  The file ends with the separation of the four
    healthiness classes. *)

From Coq Require Import FunctionalExtensionality PropExtensionality RelationClasses
  Morphisms Setoid Classical_Prop.
From Hammer Require Import Tactics.
From Incorrectness.Lib.Arrow Require Export ArrowMonad.
From Incorrectness.Lib.Arrow Require Import Arrow OptionArrowT StateArrowT
  ArrowMorphism ArrowLawReflection RelArrowCoherence.
From Incorrectness.Relational Require Import Rel RelSPostArr.
From Incorrectness.SP Require Export PredicateTransformerProperties.
From Incorrectness.SP Require Import SPostArr.

Local Obligation Tactic := idtac.

(** ** Dual ASP and DSLP arrows
    A DSLP arrow is dual to an ASP arrow when it accepts [y] at [P]
    exactly when the ASP arrow does not accept [y] at the complement of
    [P].  The ASP and DSLP operations preserve duality.  Classical. *)

Section DualArrows.

  (** An ASP arrow that accepts [y] at the true predicate accepts it at
      [P] or at the complement of [P]. *)
  Lemma getASPArr_split {X Y} (a : ASPArr X Y) (P : X -> Prop) y :
    a (fun _ => True) y -> a P y \/ a (fun x => ~ P x) y.
  Proof.
    intro H.
    assert (Hb : a (fun x => exists b : bool, if b then P x else ~ P x) y).
    { revert H. apply getASPArr_mono. intros x _.
      destruct (classic (P x)) as [Hp | Hn]; [ exists true | exists false ]; assumption. }
    destruct (proj1 (getASPArr_exists a (fun (b : bool) x => if b then P x else ~ P x) y) Hb)
      as [[|] H']; [ left | right ]; exact H'.
  Qed.

  Definition DualArr {X Y} (a : ASPArr X Y) (d : DSLPArr X Y) : Prop :=
    forall P y, d P y <-> ~ a (fun x => ~ P x) y.

  (** A dual DSLP arrow accepts [y] only at predicates that hold at [x]
      exactly when the ASP arrow accepts [y] at [x]: the two readings of
      "the arrow can produce [y] from [x]" in the paper's applications. *)
  Lemma dual_accepts {X Y} (a : ASPArr X Y) (d : DSLPArr X Y) x y :
    DualArr a d -> (forall Q, d Q y -> Q x) <-> a (fun z => z = x) y.
  Proof.
    intro Hd. split.
    - intro H.
      apply (getASPArr_mono a (fun z => ~ z <> x) (fun z => z = x) y (fun z Hz => NNPP _ Hz)).
      apply NNPP. intro Hn. exact (H (fun z => z <> x) (proj2 (Hd _ y) Hn) eq_refl).
    - intros Ha Q HQ. apply NNPP. intro Hn. apply (proj1 (Hd Q y) HQ).
      revert Ha. apply getASPArr_mono. intros z ->. exact Hn.
  Qed.

  Lemma dual_pure {X Y} (h : X -> Y) : DualArr (pureASP h) (pureDSLP h).
  Proof.
    intros P y. change ((forall x, h x = y -> P x) <-> ~ exists x, ~ P x /\ h x = y). split.
    - intros H [x [Hn Hx]]. exact (Hn (H x Hx)).
    - intros H x Hx. apply NNPP. intro Hn. exact (H (ex_intro _ x (conj Hn Hx))).
  Qed.

  Lemma dual_comp {X Y Z} (a1 : ASPArr X Y) (d1 : DSLPArr X Y)
    (a2 : ASPArr Y Z) (d2 : DSLPArr Y Z) :
    DualArr a1 d1 -> DualArr a2 d2 -> DualArr (compASP a1 a2) (compDSLP d1 d2).
  Proof.
    intros H1 H2 P z.
    change (d2 (d1 P) z <-> ~ a2 (a1 (fun x => ~ P x)) z).
    assert (E : forall y, ~ d1 P y <-> a1 (fun x => ~ P x) y).
    { intro y. rewrite (H1 P y). split; [ exact (NNPP _) | intros H Hn; exact (Hn H) ]. }
    rewrite (H2 (d1 P) z), (getASPArr_ext_iff a2 _ _ z E). reflexivity.
  Qed.

  Lemma dual_first {X Y C} (a : ASPArr X Y) (d : DSLPArr X Y) :
    DualArr a d -> DualArr (@firstASP X Y C a) (@firstDSLP X Y C d).
  Proof. intros H P q. exact (H (fun x => P (x, snd q)) (fst q)). Qed.

  Lemma dual_left {X Y C} (a : ASPArr X Y) (d : DSLPArr X Y) :
    DualArr a d -> DualArr (@leftASP X Y C a) (@leftDSLP X Y C d).
  Proof.
    intros H P [y | c].
    - exact (H (fun x => P (inl x)) y).
    - change (P (inr c) <-> ~ ~ P (inr c)).
      split; [ intros Hp Hn; exact (Hn Hp) | exact (NNPP _) ].
  Qed.

  (** Application of stored arrows read through a dual pair of maps
      [α] and [δ] into ASP and DSLP arrows. *)
  Lemma app_asp_reading {F A B} (α : F -> ASPArr A B) (P : F * A -> Prop) b :
    compASP (pureASP (fun '(f, a) => (α f, a))) appASP P b
    <-> exists f a, P (f, a) /\ α f (fun x => x = a) b.
  Proof.
    split.
    - intros [g [a [[[f a'] [Hp E]] Hg]]]. cbn in E. injection E as <- <-.
      exists f, a'. split; [ exact Hp | exact Hg ].
    - intros [f [a [Hp Hf]]]. exists (α f), a.
      split; [ exists (f, a); split; [ exact Hp | reflexivity ] | exact Hf ].
  Qed.

  Lemma app_dslp_reading {F A B} (α : F -> ASPArr A B) (δ : F -> DSLPArr A B) :
    (forall f, DualArr (α f) (δ f)) -> forall (P : F * A -> Prop) b,
    compDSLP (pureDSLP (fun '(f, a) => (δ f, a))) appDSLP P b
    <-> forall f a, α f (fun x => x = a) b -> P (f, a).
  Proof.
    intros Hd P b. split.
    - intros H f a Hf. apply (H (δ f) a); [| reflexivity ].
      exact (proj2 (dual_accepts (α f) (δ f) a b (Hd f)) Hf).
    - intros H g a Hg [f a'] E. cbn in E. injection E as <- <-.
      exact (H f a' (proj1 (dual_accepts (α f) (δ f) a' b (Hd f)) Hg)).
  Qed.

  Lemma dual_app {F A B} (α : F -> ASPArr A B) (δ : F -> DSLPArr A B) :
    (forall f, DualArr (α f) (δ f)) ->
    DualArr (compASP (pureASP (fun '(f, a) => (α f, a))) appASP)
            (compDSLP (pureDSLP (fun '(f, a) => (δ f, a))) appDSLP).
  Proof.
    intros Hd P b.
    rewrite (app_dslp_reading α δ Hd P b), (app_asp_reading α (fun p => ~ P p) b). split.
    - intros H [f [a [Hn Hf]]]. exact (Hn (H f a Hf)).
    - intros H f a Hf. apply NNPP. intro Hn. apply H. exists f, a. exact (conj Hn Hf).
  Qed.

End DualArrows.

(** ** Canonical DSP arrows
    Each operation conjoins the ASP operation on the ASP components and
    the DSLP operation on the DSLP components.  Composing the DSP
    transformers directly would break [pure f >>> pure g ≈ pure (g ∘ f)]
    whenever [g] maps an output of [f] and a value [f] never produces to
    the same output. *)

Section DSPImplementation.

  (** *** Carrier and equality *)

  Definition DSPArr (X Y : Type) : Type :=
    { w : SPArrT X Y | sp_monotone w /\ sp_strict w /\ sp_conjunctive w }.

  Definition getDSP {X Y} (w : DSPArr X Y) : (X -> Prop) -> Y -> Prop := proj1_sig w.

  Definition DSPArr_eq {X Y} (w v : DSPArr X Y) : Prop :=
    forall P y, getDSP w P y <-> getDSP v P y.

  Lemma getDSP_mono {X Y} (w : DSPArr X Y) (P Q : X -> Prop) y :
    (forall x, P x -> Q x) -> getDSP w P y -> getDSP w Q y.
  Proof. intro H. exact (proj1 (proj2_sig w) P Q H y). Qed.

  Lemma getDSP_cong {X Y} (w : DSPArr X Y) (P Q : X -> Prop) y :
    (forall x, P x <-> Q x) -> (getDSP w P y <-> getDSP w Q y).
  Proof. intro H. split; apply getDSP_mono; intro x; apply H. Qed.

  (** *** Components
      The ASP component accepts [y] at [P] when the arrow accepts [y] at
      the true predicate and not at the complement of [P].  The DSLP
      component accepts [y] at [P] when the arrow does, or when it does
      not accept [y] at the true predicate. *)

  #[program] Definition aspOfDSP {X Y} (w : DSPArr X Y) : ASPArr X Y :=
    fun P y => getDSP w (fun _ => True) y /\ ~ getDSP w (fun x => ~ P x) y.
  Next Obligation.
    intros X Y w. split; [| split ].
    - intros P Q HPQ y [Ht Hn]. split; [ exact Ht |]. intro HQ. apply Hn.
      revert HQ. apply getDSP_mono. intros x HnQ HP. exact (HnQ (HPQ x HP)).
    - intros y [Ht Hn]. apply Hn. revert Ht. apply getDSP_mono. intros x _ Hf. exact Hf.
    - intros J HJ p y. split.
      + intros [Ht Hn]. apply NNPP. intro Hno. apply Hn.
        assert (Hall : forall j, getDSP w (fun x => ~ p j x) y).
        { intro j. apply NNPP. intro Hj. apply Hno. exists j. exact (conj Ht Hj). }
        apply (proj2 (proj2 (proj2 (proj2_sig w)) J HJ (fun j x => ~ p j x) y)) in Hall.
        revert Hall. apply getDSP_mono. intros x Hx [j Hj]. exact (Hx j Hj).
      + intros [j [Ht Hn]]. split; [ exact Ht |]. intro H. apply Hn.
        revert H. apply getDSP_mono. intros x Hx Hp. exact (Hx (ex_intro _ j Hp)).
  Qed.

  #[program] Definition dslpOfDSP {X Y} (w : DSPArr X Y) : DSLPArr X Y :=
    fun P y => getDSP w P y \/ ~ getDSP w (fun _ => True) y.
  Next Obligation.
    intros X Y w. split; [| split ].
    - intros P Q HPQ y [H | H]; [ left; exact (getDSP_mono w P Q y HPQ H) | right; exact H ].
    - intro y. exact (classic (getDSP w (fun _ => True) y)).
    - intros J [j0] p y. split.
      + intros [H | H] j.
        * left. revert H. apply getDSP_mono. intros x Hx. exact (Hx j).
        * right. exact H.
      + intro H. destruct (classic (getDSP w (fun _ => True) y)) as [Ht | Hn];
          [ left | right; exact Hn ].
        apply (proj2 (proj2 (proj2 (proj2_sig w)) J (inhabits j0) p y)).
        intro j. destruct (H j) as [Hj | Hj]; [ exact Hj | exact (False_ind _ (Hj Ht)) ].
  Qed.

  (** Every DSP arrow admits the same outputs as the meet of its
      components.  Constructive. *)
  Theorem dsp_split {X Y} (w : DSPArr X Y) P y :
    getDSP w P y <-> aspOfDSP w P y /\ dslpOfDSP w P y.
  Proof.
    split.
    - intro H. split; [ split | left; exact H ].
      + revert H. apply getDSP_mono. intros _ _. exact I.
      + intro Hn. apply (proj1 (proj2 (proj2_sig w)) y).
        refine (getDSP_mono w (fun x => forall b : bool, if b then P x else ~ P x)
                  (fun _ => False) y (fun x Hx => Hx false (Hx true)) _).
        apply (proj2 (proj2 (proj2 (proj2_sig w)) bool (inhabits true)
                        (fun b x => if b then P x else ~ P x) y)).
        intros [|]; [ exact H | exact Hn ].
    - intros [[Ht _] [H | H]]; [ exact H | exact (False_ind _ (H Ht)) ].
  Qed.

  Lemma dsp_dual {X Y} (w : DSPArr X Y) : DualArr (aspOfDSP w) (dslpOfDSP w).
  Proof.
    intros P y.
    change ((getDSP w P y \/ ~ getDSP w (fun _ => True) y)
            <-> ~ (getDSP w (fun _ => True) y /\ ~ getDSP w (fun x => ~ ~ P x) y)).
    split.
    - intros [H | H] [Ht Hn].
      + apply Hn. revert H. apply getDSP_mono. intros x Hp Hn'. exact (Hn' Hp).
      + exact (H Ht).
    - intro H. destruct (classic (getDSP w (fun _ => True) y)) as [Ht | Hn];
        [ left | right; exact Hn ].
      apply (getDSP_mono w (fun x => ~ ~ P x) P y (fun x => NNPP (P x))).
      apply NNPP. intro Hn. exact (H (conj Ht Hn)).
  Qed.

  Lemma dsp_asp_dual {X Y} (w : DSPArr X Y) P y :
    getDSP w P y <-> aspOfDSP w P y /\ ~ aspOfDSP w (fun x => ~ P x) y.
  Proof. rewrite (dsp_split w P y), (dsp_dual w P y). reflexivity. Qed.

  (** The meet of a dual pair is a DSP transformer, and its components
      are that pair. *)
  Lemma dsp_meet_healthy {X Y} (a : ASPArr X Y) (d : DSLPArr X Y) :
    DualArr a d ->
    sp_monotone (fun P y => a P y /\ d P y) /\ sp_strict (fun P y => a P y /\ d P y)
    /\ sp_conjunctive (fun P y => a P y /\ d P y).
  Proof.
    intro Hd. split; [| split ].
    - intros P Q HPQ y [Ha Hd']. split;
        [ exact (getASPArr_mono a P Q y HPQ Ha) | exact (getDSLPArr_mono d P Q y HPQ Hd') ].
    - intros y [Ha _]. exact (getASPArr_strict a y Ha).
    - intros J [j0] p y. split.
      + intros [Ha Hd'] j. split.
        * revert Ha. apply getASPArr_mono. intros x Hx. exact (Hx j).
        * revert Hd'. apply getDSLPArr_mono. intros x Hx. exact (Hx j).
      + intro H.
        assert (Hm : d (fun x => forall j, p j x) y).
        { apply (proj2 (getDSLPArr_forall d p y)). intro j. exact (proj2 (H j)). }
        split; [| exact Hm ].
        assert (Ht : a (fun _ => True) y).
        { destruct (H j0) as [Ha _]. revert Ha. apply getASPArr_mono. intros _ _. exact I. }
        destruct (getASPArr_split a (fun x => forall j, p j x) y Ht) as [Hp | Hc];
          [ exact Hp | exact (False_ind _ (proj1 (Hd _ y) Hm Hc)) ].
  Qed.

  Lemma dsp_components_unique {X Y} (u : DSPArr X Y) (a : ASPArr X Y) (d : DSLPArr X Y) :
    DualArr a d -> (forall P y, getDSP u P y <-> a P y /\ d P y) ->
    ASPArr_eq (aspOfDSP u) a /\ DSLPArr_eq (dslpOfDSP u) d.
  Proof.
    intros Hdual Hu.
    assert (Hdt : forall y, d (fun _ => True) y).
    { intro y. apply (proj2 (Hdual (fun _ => True) y)). intro H.
      apply (getASPArr_strict a y). revert H. apply getASPArr_mono. intros _ Hn. exact (Hn I). }
    assert (Hut : forall y, getDSP u (fun _ => True) y <-> a (fun _ => True) y).
    { intro y. split.
      - intro H. exact (proj1 (proj1 (Hu _ y) H)).
      - intro H. exact (proj2 (Hu _ y) (conj H (Hdt y))). }
    split.
    - intros P y. split.
      + intros [Ht Hn].
        destruct (getASPArr_split a P y (proj1 (Hut y) Ht)) as [Hp | Hc]; [ exact Hp |].
        apply (getASPArr_mono a (fun x => ~ ~ P x) P y (fun x => NNPP (P x))).
        apply NNPP. intro Hnn. apply Hn. apply (proj2 (Hu (fun x => ~ P x) y)).
        split; [ exact Hc | exact (proj2 (Hdual (fun x => ~ P x) y) Hnn) ].
      + intro Hp. split.
        * apply (proj2 (Hut y)). revert Hp. apply getASPArr_mono. intros _ _. exact I.
        * intro Hc. destruct (proj1 (Hu (fun x => ~ P x) y) Hc) as [_ Hd].
          apply (proj1 (Hdual (fun x => ~ P x) y) Hd).
          revert Hp. apply getASPArr_mono. intros x Hx Hn. exact (Hn Hx).
    - intros P y. split.
      + intros [H | H].
        * exact (proj2 (proj1 (Hu P y) H)).
        * apply (proj2 (Hdual P y)). intro Hc. apply H. apply (proj2 (Hut y)).
          revert Hc. apply getASPArr_mono. intros _ _. exact I.
      + intro Hd. destruct (classic (getDSP u (fun _ => True) y)) as [Ht | Hn];
          [ left | right; exact Hn ].
        apply (proj2 (Hu P y)). split; [| exact Hd ].
        destruct (getASPArr_split a P y (proj1 (Hut y) Ht)) as [Hp | Hc]; [ exact Hp |].
        exact (False_ind _ (proj1 (Hdual P y) Hd Hc)).
  Qed.

  (** *** Operations and instances *)

  #[program] Definition pure_DSP {X Y} (h : X -> Y) : DSPArr X Y :=
    fun P y => pureASP h P y /\ pureDSLP h P y.
  Next Obligation. intros X Y h. exact (dsp_meet_healthy _ _ (dual_pure h)). Qed.

  #[program] Definition comp_DSP {X Y Z} (w : DSPArr X Y) (v : DSPArr Y Z) : DSPArr X Z :=
    fun P z => compASP (aspOfDSP w) (aspOfDSP v) P z
               /\ compDSLP (dslpOfDSP w) (dslpOfDSP v) P z.
  Next Obligation.
    intros X Y Z w v. exact (dsp_meet_healthy _ _ (dual_comp _ _ _ _ (dsp_dual w) (dsp_dual v))).
  Qed.

  #[program] Definition first_DSP {X Y C} (w : DSPArr X Y) : DSPArr (X * C) (Y * C) :=
    fun P q => @firstASP _ _ C (aspOfDSP w) P q /\ @firstDSLP _ _ C (dslpOfDSP w) P q.
  Next Obligation.
    intros X Y C w. exact (dsp_meet_healthy _ _ (@dual_first X Y C _ _ (dsp_dual w))).
  Qed.

  #[global] Instance Arrow_DSPArr : Arrow DSPArr := {
    arr_pure := @pure_DSP; arr_comp := @comp_DSP; arr_first := @first_DSP
  }.

  #[global] Instance DSPArr_eq_Equivalence {X Y} : Equivalence (@DSPArr_eq X Y).
  Proof.
    constructor.
    - intros w P y. reflexivity.
    - intros w v H P y. symmetry. exact (H P y).
    - intros u w v H1 H2 P y. exact (iff_trans (H1 P y) (H2 P y)).
  Qed.

  #[global] Instance ArrowEq_DSPArr : ArrowEq DSPArr := {
    arrow_eq := @DSPArr_eq; arrow_eq_equiv := @DSPArr_eq_Equivalence
  }.

  #[program] Definition left_DSP {X Y C} (w : DSPArr X Y) : DSPArr (X + C) (Y + C) :=
    fun P y => @leftASP _ _ C (aspOfDSP w) P y /\ @leftDSLP _ _ C (dslpOfDSP w) P y.
  Next Obligation.
    intros X Y C w. exact (dsp_meet_healthy _ _ (@dual_left X Y C _ _ (dsp_dual w))).
  Qed.

  #[global] Instance ArrowChoice_DSPArr : ArrowChoice DSPArr := { arr_left := @left_DSP }.

  (** Application accepts [b] at [P] when some stored pair [(f, a)] in [P]
      has [f] produce [b] from [a], and every such pair is in [P]. *)
  #[program] Definition app_DSP {A B} : DSPArr (DSPArr A B * A) B :=
    fun P b => (exists f a, P (f, a) /\ aspOfDSP f (fun x => x = a) b)
               /\ (forall f a, aspOfDSP f (fun x => x = a) b -> P (f, a)).
  Next Obligation.
    intros A B. split; [| split ].
    - intros P Q HPQ b [[f [a [Hp Hf]]] Hall]. split.
      + exists f, a. split; [ exact (HPQ _ Hp) | exact Hf ].
      + intros f' a' Hf'. exact (HPQ _ (Hall f' a' Hf')).
    - intros b [[f [a [[] _]]] _].
    - intros J [j0] p b. split.
      + intros [[f [a [Hp Hf]]] Hall] j. split.
        * exists f, a. split; [ exact (Hp j) | exact Hf ].
        * intros f' a' Hf'. exact (Hall f' a' Hf' j).
      + intro H. destruct (H j0) as [[f [a [_ Hf]]] _]. split.
        * exists f, a. split; [ intro j; exact (proj2 (H j) f a Hf) | exact Hf ].
        * intros f' a' Hf' j. exact (proj2 (H j) f' a' Hf').
  Qed.

  #[global] Instance ArrowApply_DSPArr : ArrowApply DSPArr := { arr_app := @app_DSP }.

  (** *** The components are arrow morphisms; the laws *)

  Lemma getDSP_app_split {A B} (P : DSPArr A B * A -> Prop) b :
    getDSP (@app_DSP A B) P b
    <-> compASP (pureASP (fun '(f, a) => (aspOfDSP f, a))) appASP P b
        /\ compDSLP (pureDSLP (fun '(f, a) => (dslpOfDSP f, a))) appDSLP P b.
  Proof.
    rewrite (app_asp_reading (@aspOfDSP A B) P b),
      (app_dslp_reading (@aspOfDSP A B) (@dslpOfDSP A B) (@dsp_dual A B) P b).
    reflexivity.
  Qed.

  Theorem aspOfDSP_morphism :
    ArrowMorphism Arrow_DSPArr ArrowChoice_DSPArr ArrowApply_DSPArr ArrowEq_DSPArr
      Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr ArrowEq_ASPArr
      (fun A B => @aspOfDSP A B).
  Proof.
    constructor.
    - intros A B w v H P y.
      change ((getDSP w (fun _ => True) y /\ ~ getDSP w (fun x => ~ P x) y)
              <-> (getDSP v (fun _ => True) y /\ ~ getDSP v (fun x => ~ P x) y)).
      rewrite (H (fun _ => True) y), (H (fun x => ~ P x) y). reflexivity.
    - intros A B h.
      exact (proj1 (dsp_components_unique (pure_DSP h) _ _ (dual_pure h)
                      (fun P y => iff_refl _))).
    - intros A B C f g.
      exact (proj1 (dsp_components_unique (comp_DSP f g) _ _
                      (dual_comp _ _ _ _ (dsp_dual f) (dsp_dual g)) (fun P y => iff_refl _))).
    - intros A B C f.
      exact (proj1 (dsp_components_unique (@first_DSP A B C f) _ _
                      (@dual_first A B C _ _ (dsp_dual f)) (fun P y => iff_refl _))).
    - intros A B C f.
      exact (proj1 (dsp_components_unique (@left_DSP A B C f) _ _
                      (@dual_left A B C _ _ (dsp_dual f)) (fun P y => iff_refl _))).
    - intros A B.
      exact (proj1 (dsp_components_unique (@app_DSP A B) _ _
                      (dual_app (@aspOfDSP A B) (@dslpOfDSP A B) (@dsp_dual A B))
                      (@getDSP_app_split A B))).
  Qed.

  Theorem dslpOfDSP_morphism :
    ArrowMorphism Arrow_DSPArr ArrowChoice_DSPArr ArrowApply_DSPArr ArrowEq_DSPArr
      Arrow_DSLPArr ArrowChoice_DSLPArr ArrowApply_DSLPArr ArrowEq_DSLPArr
      (fun A B => @dslpOfDSP A B).
  Proof.
    constructor.
    - intros A B w v H P y.
      change ((getDSP w P y \/ ~ getDSP w (fun _ => True) y)
              <-> (getDSP v P y \/ ~ getDSP v (fun _ => True) y)).
      rewrite (H P y), (H (fun _ => True) y). reflexivity.
    - intros A B h.
      exact (proj2 (dsp_components_unique (pure_DSP h) _ _ (dual_pure h)
                      (fun P y => iff_refl _))).
    - intros A B C f g.
      exact (proj2 (dsp_components_unique (comp_DSP f g) _ _
                      (dual_comp _ _ _ _ (dsp_dual f) (dsp_dual g)) (fun P y => iff_refl _))).
    - intros A B C f.
      exact (proj2 (dsp_components_unique (@first_DSP A B C f) _ _
                      (@dual_first A B C _ _ (dsp_dual f)) (fun P y => iff_refl _))).
    - intros A B C f.
      exact (proj2 (dsp_components_unique (@left_DSP A B C f) _ _
                      (@dual_left A B C _ _ (dsp_dual f)) (fun P y => iff_refl _))).
    - intros A B.
      exact (proj2 (dsp_components_unique (@app_DSP A B) _ _
                      (dual_app (@aspOfDSP A B) (@dslpOfDSP A B) (@dsp_dual A B))
                      (@getDSP_app_split A B))).
  Qed.

  (** The ASP component determines the arrow. *)
  Lemma aspOfDSP_faithful :
    ArrowFaithful ArrowEq_DSPArr ArrowEq_ASPArr (fun A B => @aspOfDSP A B).
  Proof.
    intros A B w v H P y. change (ASPArr_eq (aspOfDSP w) (aspOfDSP v)) in H.
    rewrite (dsp_asp_dual w P y), (dsp_asp_dual v P y), (H P y), (H (fun x => ~ P x) y).
    reflexivity.
  Qed.

  #[global] Instance ArrowLaws_DSPArr : ArrowLaws DSPArr :=
    @reflect_ArrowLaws DSPArr ASPArr Arrow_DSPArr ArrowChoice_DSPArr ArrowApply_DSPArr
      ArrowEq_DSPArr Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr ArrowEq_ASPArr
      (fun A B => @aspOfDSP A B) aspOfDSP_morphism aspOfDSP_faithful ArrowLaws_ASPArr.

  #[global] Instance ArrowChoiceLaws_DSPArr : ArrowChoiceLaws DSPArr :=
    @reflect_ArrowChoiceLaws DSPArr ASPArr Arrow_DSPArr ArrowChoice_DSPArr ArrowApply_DSPArr
      ArrowEq_DSPArr Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr ArrowEq_ASPArr
      (fun A B => @aspOfDSP A B) aspOfDSP_morphism aspOfDSP_faithful ArrowLaws_ASPArr
      ArrowChoiceLaws_ASPArr.

  #[global] Instance ArrowApplyLaws_DSPArr : ArrowApplyLaws DSPArr :=
    @reflect_ArrowApplyLaws DSPArr ASPArr Arrow_DSPArr ArrowChoice_DSPArr ArrowApply_DSPArr
      ArrowEq_DSPArr Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr ArrowEq_ASPArr
      (fun A B => @aspOfDSP A B) aspOfDSP_morphism aspOfDSP_faithful ArrowLaws_ASPArr
      ArrowApplyLaws_ASPArr.

End DSPImplementation.

(** ** Canonical ASLP arrows
    Each operation disjoins the ASP operation on the ASP components and
    the DSLP operation on the DSLP components. *)

Section ASLPImplementation.

  (** *** Carrier and equality *)

  Definition ASLPArr (X Y : Type) : Type :=
    { w : SPArrT X Y | sp_monotone w /\ sp_terminating w /\ sp_disjunctive w }.

  Definition getASLP {X Y} (w : ASLPArr X Y) : (X -> Prop) -> Y -> Prop := proj1_sig w.

  Definition ASLPArr_eq {X Y} (w v : ASLPArr X Y) : Prop :=
    forall P y, getASLP w P y <-> getASLP v P y.

  Lemma getASLP_mono {X Y} (w : ASLPArr X Y) (P Q : X -> Prop) y :
    (forall x, P x -> Q x) -> getASLP w P y -> getASLP w Q y.
  Proof. intro H. exact (proj1 (proj2_sig w) P Q H y). Qed.

  Lemma getASLP_cong {X Y} (w : ASLPArr X Y) (P Q : X -> Prop) y :
    (forall x, P x <-> Q x) -> (getASLP w P y <-> getASLP w Q y).
  Proof. intro H. split; apply getASLP_mono; intro x; apply H. Qed.

  (** An ASLP arrow accepts [y] at [P] or at the complement of [P]. *)
  Lemma getASLP_split {X Y} (w : ASLPArr X Y) (P : X -> Prop) y :
    getASLP w P y \/ getASLP w (fun x => ~ P x) y.
  Proof.
    assert (Hb : getASLP w (fun x => exists b : bool, if b then P x else ~ P x) y).
    { apply (getASLP_mono w (fun _ => True)); [| exact (proj1 (proj2 (proj2_sig w)) y) ].
      intros x _. destruct (classic (P x)) as [Hp | Hn]; [ exists true | exists false ];
        assumption. }
    destruct (proj1 (proj2 (proj2 (proj2_sig w)) bool (inhabits true)
                       (fun (b : bool) x => if b then P x else ~ P x) y) Hb)
      as [[|] H]; [ left | right ]; exact H.
  Qed.

  (** *** Components
      The ASP component accepts [y] at [P] when the arrow does and does
      not accept [y] at the false predicate.  The DSLP component accepts
      [y] at [P] when the arrow does not accept [y] at the complement of
      [P], or accepts it at the false predicate. *)

  #[program] Definition aspOfASLP {X Y} (w : ASLPArr X Y) : ASPArr X Y :=
    fun P y => getASLP w P y /\ ~ getASLP w (fun _ => False) y.
  Next Obligation.
    intros X Y w. split; [| split ].
    - intros P Q HPQ y [Hw Hn]. split; [ exact (getASLP_mono w P Q y HPQ Hw) | exact Hn ].
    - intros y [Hw Hn]. exact (Hn Hw).
    - intros J HJ p y. split.
      + intros [Hw Hn].
        destruct (proj1 (proj2 (proj2 (proj2_sig w)) J HJ p y) Hw) as [j Hj].
        exists j. split; [ exact Hj | exact Hn ].
      + intros [j [Hj Hn]]. split; [| exact Hn ].
        revert Hj. apply getASLP_mono. intros x Hx. exists j. exact Hx.
  Qed.

  #[program] Definition dslpOfASLP {X Y} (w : ASLPArr X Y) : DSLPArr X Y :=
    fun P y => ~ getASLP w (fun x => ~ P x) y \/ getASLP w (fun _ => False) y.
  Next Obligation.
    intros X Y w. split; [| split ].
    - intros P Q HPQ y [Hn | Hb]; [ left | right; exact Hb ].
      intro HQ. apply Hn. revert HQ. apply getASLP_mono. intros x HnQ Hp. exact (HnQ (HPQ x Hp)).
    - intro y. destruct (classic (getASLP w (fun _ => False) y)) as [Hb | Hb];
        [ right; exact Hb | left ].
      intro H. apply Hb. revert H. apply getASLP_mono. intros x Hx. exact (Hx I).
    - intros J HJ p y. split.
      + intros [Hn | Hb] j; [ left | right; exact Hb ].
        intro H. apply Hn. revert H. apply getASLP_mono. intros x Hx Hall. exact (Hx (Hall j)).
      + intro H. destruct (classic (getASLP w (fun _ => False) y)) as [Hb | Hb];
          [ right; exact Hb | left ].
        intro Hc.
        assert (Hex : getASLP w (fun x => exists j, ~ p j x) y).
        { revert Hc. apply getASLP_mono. intros x Hx. apply NNPP. intro Hno. apply Hx.
          intro j. apply NNPP. intro Hpj. exact (Hno (ex_intro _ j Hpj)). }
        destruct (proj1 (proj2 (proj2 (proj2_sig w)) J HJ (fun j x => ~ p j x) y) Hex)
          as [j Hj].
        destruct (H j) as [Hn | Hb']; [ exact (Hn Hj) | exact (Hb Hb') ].
  Qed.

  (** Every ASLP arrow admits the same outputs as the join of its
      components.  Classical. *)
  Theorem aslp_split {X Y} (w : ASLPArr X Y) P y :
    getASLP w P y <-> aspOfASLP w P y \/ dslpOfASLP w P y.
  Proof.
    split.
    - intro H. destruct (classic (getASLP w (fun _ => False) y)) as [Hb | Hb].
      + right. right. exact Hb.
      + left. split; [ exact H | exact Hb ].
    - intros [[H _] | [Hn | Hb]].
      + exact H.
      + destruct (getASLP_split w P y) as [H | H]; [ exact H | exact (False_ind _ (Hn H)) ].
      + revert Hb. apply getASLP_mono. intros x [].
  Qed.

  Lemma aslp_dual {X Y} (w : ASLPArr X Y) : DualArr (aspOfASLP w) (dslpOfASLP w).
  Proof.
    intros P y.
    change ((~ getASLP w (fun x => ~ P x) y \/ getASLP w (fun _ => False) y)
            <-> ~ (getASLP w (fun x => ~ P x) y /\ ~ getASLP w (fun _ => False) y)).
    split.
    - intros [Hn | Hb] [Hc Hnb]; [ exact (Hn Hc) | exact (Hnb Hb) ].
    - intro H. destruct (classic (getASLP w (fun _ => False) y)) as [Hb | Hb];
        [ right; exact Hb | left ].
      intro Hc. exact (H (conj Hc Hb)).
  Qed.

  Lemma aslp_asp_dual {X Y} (w : ASLPArr X Y) P y :
    getASLP w P y <-> aspOfASLP w P y \/ ~ aspOfASLP w (fun x => ~ P x) y.
  Proof. rewrite (aslp_split w P y), (aslp_dual w P y). reflexivity. Qed.

  (** The join of a dual pair is an ASLP transformer, and its components
      are that pair. *)
  Lemma aslp_join_healthy {X Y} (a : ASPArr X Y) (d : DSLPArr X Y) :
    DualArr a d ->
    sp_monotone (fun P y => a P y \/ d P y) /\ sp_terminating (fun P y => a P y \/ d P y)
    /\ sp_disjunctive (fun P y => a P y \/ d P y).
  Proof.
    intro Hd. split; [| split ].
    - intros P Q HPQ y [Ha | Hd'];
        [ left; exact (getASPArr_mono a P Q y HPQ Ha)
        | right; exact (getDSLPArr_mono d P Q y HPQ Hd') ].
    - intro y. right. exact (getDSLPArr_terminating d y).
    - intros J [j0] p y. split.
      + intros [Ha | Hd'].
        * destruct (proj1 (getASPArr_exists a p y) Ha) as [j Hj]. exists j. left. exact Hj.
        * destruct (classic (a (fun _ => True) y)) as [Ht | Hnt].
          -- destruct (getASPArr_split a (fun x => exists j, p j x) y Ht) as [Hp | Hc].
             ++ destruct (proj1 (getASPArr_exists a p y) Hp) as [j Hj].
                exists j. left. exact Hj.
             ++ exact (False_ind _ (proj1 (Hd _ y) Hd' Hc)).
          -- exists j0. right. apply (proj2 (Hd (p j0) y)). intro Hc. apply Hnt.
             revert Hc. apply getASPArr_mono. intros _ _. exact I.
      + intros [j [Ha | Hd']]; [ left | right ].
        * revert Ha. apply getASPArr_mono. intros x Hx. exists j. exact Hx.
        * revert Hd'. apply getDSLPArr_mono. intros x Hx. exists j. exact Hx.
  Qed.

  Lemma aslp_components_unique {X Y} (u : ASLPArr X Y) (a : ASPArr X Y) (d : DSLPArr X Y) :
    DualArr a d -> (forall P y, getASLP u P y <-> a P y \/ d P y) ->
    ASPArr_eq (aspOfASLP u) a /\ DSLPArr_eq (dslpOfASLP u) d.
  Proof.
    intros Hdual Hu.
    assert (Hub : forall y, getASLP u (fun _ => False) y <-> ~ a (fun _ => True) y).
    { intro y. rewrite (Hu _ y). split.
      - intros [Hb | Hb] Ht; [ exact (getASPArr_strict a y Hb) |].
        apply (proj1 (Hdual _ y) Hb). revert Ht. apply getASPArr_mono. intros x _ Hf. exact Hf.
      - intro Hnt. right. apply (proj2 (Hdual _ y)). intro Hc. apply Hnt.
        revert Hc. apply getASPArr_mono. intros _ _. exact I. }
    assert (Hpos : forall P y, a (fun _ => True) y -> d P y -> a P y).
    { intros P y Ht Hd. destruct (getASPArr_split a P y Ht) as [Hp | Hc]; [ exact Hp |].
      exact (False_ind _ (proj1 (Hdual P y) Hd Hc)). }
    split.
    - intros P y. split.
      + intros [Hw Hnb].
        assert (Ht : a (fun _ => True) y).
        { apply NNPP. intro Hnt. exact (Hnb (proj2 (Hub y) Hnt)). }
        destruct (proj1 (Hu P y) Hw) as [Hp | Hd]; [ exact Hp | exact (Hpos P y Ht Hd) ].
      + intro Hp. split.
        * exact (proj2 (Hu P y) (or_introl Hp)).
        * intro Hb. apply (proj1 (Hub y) Hb). revert Hp. apply getASPArr_mono.
          intros _ _. exact I.
    - intros P y. split.
      + intros [Hn | Hb].
        * apply (proj2 (Hdual P y)). intro Hc. exact (Hn (proj2 (Hu _ y) (or_introl Hc))).
        * apply (proj2 (Hdual P y)). intro Hc. apply (proj1 (Hub y) Hb).
          revert Hc. apply getASPArr_mono. intros _ _. exact I.
      + intro Hd. destruct (classic (a (fun _ => True) y)) as [Ht | Hnt];
          [ left | right; exact (proj2 (Hub y) Hnt) ].
        intro Hc. destruct (proj1 (Hu _ y) Hc) as [Hc' | Hd'].
        * exact (proj1 (Hdual P y) Hd Hc').
        * apply (proj1 (Hdual _ y) Hd').
          apply (getASPArr_mono a P); [ intros x Hp Hn; exact (Hn Hp) | exact (Hpos P y Ht Hd) ].
  Qed.

  (** *** Operations and instances *)

  #[program] Definition pure_ASLP {X Y} (h : X -> Y) : ASLPArr X Y :=
    fun P y => pureASP h P y \/ pureDSLP h P y.
  Next Obligation. intros X Y h. exact (aslp_join_healthy _ _ (dual_pure h)). Qed.

  #[program] Definition comp_ASLP {X Y Z} (w : ASLPArr X Y) (v : ASLPArr Y Z) : ASLPArr X Z :=
    fun P z => compASP (aspOfASLP w) (aspOfASLP v) P z
               \/ compDSLP (dslpOfASLP w) (dslpOfASLP v) P z.
  Next Obligation.
    intros X Y Z w v.
    exact (aslp_join_healthy _ _ (dual_comp _ _ _ _ (aslp_dual w) (aslp_dual v))).
  Qed.

  #[program] Definition first_ASLP {X Y C} (w : ASLPArr X Y) : ASLPArr (X * C) (Y * C) :=
    fun P q => @firstASP _ _ C (aspOfASLP w) P q \/ @firstDSLP _ _ C (dslpOfASLP w) P q.
  Next Obligation.
    intros X Y C w. exact (aslp_join_healthy _ _ (@dual_first X Y C _ _ (aslp_dual w))).
  Qed.

  #[global] Instance Arrow_ASLPArr : Arrow ASLPArr := {
    arr_pure := @pure_ASLP; arr_comp := @comp_ASLP; arr_first := @first_ASLP
  }.

  #[global] Instance ASLPArr_eq_Equivalence {X Y} : Equivalence (@ASLPArr_eq X Y).
  Proof.
    constructor.
    - intros w P y. reflexivity.
    - intros w v H P y. symmetry. exact (H P y).
    - intros u w v H1 H2 P y. exact (iff_trans (H1 P y) (H2 P y)).
  Qed.

  #[global] Instance ArrowEq_ASLPArr : ArrowEq ASLPArr := {
    arrow_eq := @ASLPArr_eq; arrow_eq_equiv := @ASLPArr_eq_Equivalence
  }.

  #[program] Definition left_ASLP {X Y C} (w : ASLPArr X Y) : ASLPArr (X + C) (Y + C) :=
    fun P y => @leftASP _ _ C (aspOfASLP w) P y \/ @leftDSLP _ _ C (dslpOfASLP w) P y.
  Next Obligation.
    intros X Y C w. exact (aslp_join_healthy _ _ (@dual_left X Y C _ _ (aslp_dual w))).
  Qed.

  #[global] Instance ArrowChoice_ASLPArr : ArrowChoice ASLPArr := { arr_left := @left_ASLP }.

  (** Application accepts [b] at [P] when some stored pair [(f, a)] in [P]
      has [f] produce [b] from [a], or every such pair is in [P]. *)
  #[program] Definition app_ASLP {A B} : ASLPArr (ASLPArr A B * A) B :=
    fun P b => (exists f a, P (f, a) /\ aspOfASLP f (fun x => x = a) b)
               \/ (forall f a, aspOfASLP f (fun x => x = a) b -> P (f, a)).
  Next Obligation.
    intros A B. split; [| split ].
    - intros P Q HPQ b [[f [a [Hp Hf]]] | Hall]; [ left | right ].
      + exists f, a. split; [ exact (HPQ _ Hp) | exact Hf ].
      + intros f a Hf. exact (HPQ _ (Hall f a Hf)).
    - intro b. right. intros f a _. exact I.
    - intros J [j0] p b. split.
      + intros [[f [a [[j Hj] Hf]]] | Hall].
        * exists j. left. exists f, a. split; [ exact Hj | exact Hf ].
        * destruct (classic (exists (f : ASLPArr A B) (a : A), aspOfASLP f (fun x => x = a) b))
            as [[f [a Hf]] | Hno].
          -- destruct (Hall f a Hf) as [j Hj].
             exists j. left. exists f, a. split; [ exact Hj | exact Hf ].
          -- exists j0. right. intros f a Hf.
             exact (False_ind _ (Hno (ex_intro _ f (ex_intro _ a Hf)))).
      + intros [j [[f [a [Hj Hf]]] | Hall]]; [ left | right ].
        * exists f, a. split; [ exists j; exact Hj | exact Hf ].
        * intros f a Hf. exists j. exact (Hall f a Hf).
  Qed.

  #[global] Instance ArrowApply_ASLPArr : ArrowApply ASLPArr := { arr_app := @app_ASLP }.

  (** *** The components are arrow morphisms; the laws *)

  Lemma getASLP_app_split {A B} (P : ASLPArr A B * A -> Prop) b :
    getASLP (@app_ASLP A B) P b
    <-> compASP (pureASP (fun '(f, a) => (aspOfASLP f, a))) appASP P b
        \/ compDSLP (pureDSLP (fun '(f, a) => (dslpOfASLP f, a))) appDSLP P b.
  Proof.
    rewrite (app_asp_reading (@aspOfASLP A B) P b),
      (app_dslp_reading (@aspOfASLP A B) (@dslpOfASLP A B) (@aslp_dual A B) P b).
    reflexivity.
  Qed.

  Theorem aspOfASLP_morphism :
    ArrowMorphism Arrow_ASLPArr ArrowChoice_ASLPArr ArrowApply_ASLPArr ArrowEq_ASLPArr
      Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr ArrowEq_ASPArr
      (fun A B => @aspOfASLP A B).
  Proof.
    constructor.
    - intros A B w v H P y.
      change ((getASLP w P y /\ ~ getASLP w (fun _ => False) y)
              <-> (getASLP v P y /\ ~ getASLP v (fun _ => False) y)).
      rewrite (H P y), (H (fun _ => False) y). reflexivity.
    - intros A B h.
      exact (proj1 (aslp_components_unique (pure_ASLP h) _ _ (dual_pure h)
                      (fun P y => iff_refl _))).
    - intros A B C f g.
      exact (proj1 (aslp_components_unique (comp_ASLP f g) _ _
                      (dual_comp _ _ _ _ (aslp_dual f) (aslp_dual g)) (fun P y => iff_refl _))).
    - intros A B C f.
      exact (proj1 (aslp_components_unique (@first_ASLP A B C f) _ _
                      (@dual_first A B C _ _ (aslp_dual f)) (fun P y => iff_refl _))).
    - intros A B C f.
      exact (proj1 (aslp_components_unique (@left_ASLP A B C f) _ _
                      (@dual_left A B C _ _ (aslp_dual f)) (fun P y => iff_refl _))).
    - intros A B.
      exact (proj1 (aslp_components_unique (@app_ASLP A B) _ _
                      (dual_app (@aspOfASLP A B) (@dslpOfASLP A B) (@aslp_dual A B))
                      (@getASLP_app_split A B))).
  Qed.

  Theorem dslpOfASLP_morphism :
    ArrowMorphism Arrow_ASLPArr ArrowChoice_ASLPArr ArrowApply_ASLPArr ArrowEq_ASLPArr
      Arrow_DSLPArr ArrowChoice_DSLPArr ArrowApply_DSLPArr ArrowEq_DSLPArr
      (fun A B => @dslpOfASLP A B).
  Proof.
    constructor.
    - intros A B w v H P y.
      change ((~ getASLP w (fun x => ~ P x) y \/ getASLP w (fun _ => False) y)
              <-> (~ getASLP v (fun x => ~ P x) y \/ getASLP v (fun _ => False) y)).
      rewrite (H (fun x => ~ P x) y), (H (fun _ => False) y). reflexivity.
    - intros A B h.
      exact (proj2 (aslp_components_unique (pure_ASLP h) _ _ (dual_pure h)
                      (fun P y => iff_refl _))).
    - intros A B C f g.
      exact (proj2 (aslp_components_unique (comp_ASLP f g) _ _
                      (dual_comp _ _ _ _ (aslp_dual f) (aslp_dual g)) (fun P y => iff_refl _))).
    - intros A B C f.
      exact (proj2 (aslp_components_unique (@first_ASLP A B C f) _ _
                      (@dual_first A B C _ _ (aslp_dual f)) (fun P y => iff_refl _))).
    - intros A B C f.
      exact (proj2 (aslp_components_unique (@left_ASLP A B C f) _ _
                      (@dual_left A B C _ _ (aslp_dual f)) (fun P y => iff_refl _))).
    - intros A B.
      exact (proj2 (aslp_components_unique (@app_ASLP A B) _ _
                      (dual_app (@aspOfASLP A B) (@dslpOfASLP A B) (@aslp_dual A B))
                      (@getASLP_app_split A B))).
  Qed.

  (** The ASP component determines the arrow. *)
  Lemma aspOfASLP_faithful :
    ArrowFaithful ArrowEq_ASLPArr ArrowEq_ASPArr (fun A B => @aspOfASLP A B).
  Proof.
    intros A B w v H P y. change (ASPArr_eq (aspOfASLP w) (aspOfASLP v)) in H.
    rewrite (aslp_asp_dual w P y), (aslp_asp_dual v P y), (H P y), (H (fun x => ~ P x) y).
    reflexivity.
  Qed.

  #[global] Instance ArrowLaws_ASLPArr : ArrowLaws ASLPArr :=
    @reflect_ArrowLaws ASLPArr ASPArr Arrow_ASLPArr ArrowChoice_ASLPArr ArrowApply_ASLPArr
      ArrowEq_ASLPArr Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr ArrowEq_ASPArr
      (fun A B => @aspOfASLP A B) aspOfASLP_morphism aspOfASLP_faithful ArrowLaws_ASPArr.

  #[global] Instance ArrowChoiceLaws_ASLPArr : ArrowChoiceLaws ASLPArr :=
    @reflect_ArrowChoiceLaws ASLPArr ASPArr Arrow_ASLPArr ArrowChoice_ASLPArr
      ArrowApply_ASLPArr ArrowEq_ASLPArr Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr
      ArrowEq_ASPArr (fun A B => @aspOfASLP A B) aspOfASLP_morphism aspOfASLP_faithful
      ArrowLaws_ASPArr ArrowChoiceLaws_ASPArr.

  #[global] Instance ArrowApplyLaws_ASLPArr : ArrowApplyLaws ASLPArr :=
    @reflect_ArrowApplyLaws ASLPArr ASPArr Arrow_ASLPArr ArrowChoice_ASLPArr
      ArrowApply_ASLPArr ArrowEq_ASLPArr Arrow_ASPArr ArrowChoice_ASPArr ArrowApply_ASPArr
      ArrowEq_ASPArr (fun A B => @aspOfASLP A B) aspOfASLP_morphism aspOfASLP_faithful
      ArrowLaws_ASPArr ArrowApplyLaws_ASPArr.

End ASLPImplementation.

(** ** DSP and ASLP binary transformer stacks
    Explicit dictionaries avoid recursive instance search. Unary monads and
    their runners fix the input in the specification-monad layer. *)

Section DSPStacks.

  (** *** State layer *)

  Definition DSPStArr (S : Type) := stateArrT S DSPArr.

  Definition ArrowEq_DSPStArr (S : Type) : ArrowEq (DSPStArr S) :=
    @ArrowEq_stateArrT S DSPArr ArrowEq_DSPArr.

  Definition ArrowLaws_DSPStArr (S : Type) : ArrowLaws (DSPStArr S) :=
    @ArrowLaws_stateArrT S DSPArr Arrow_DSPArr ArrowEq_DSPArr ArrowLaws_DSPArr.

  Definition ArrowApply_DSPStArr (S : Type) : ArrowApply (DSPStArr S) :=
    @ArrowApply_stateArrT S DSPArr Arrow_DSPArr ArrowApply_DSPArr.

  Definition ArrowApplyLaws_DSPStArr (S : Type) : ArrowApplyLaws (DSPStArr S) :=
    @ArrowApplyLaws_stateArrT S DSPArr Arrow_DSPArr ArrowApply_DSPArr
      ArrowEq_DSPArr ArrowLaws_DSPArr ArrowApplyLaws_DSPArr.

  (** *** Option layer *)

  Definition optDSP := optionArrT DSPArr.

  Definition Arrow_optDSP : Arrow optDSP :=
    @Arrow_optionArrT DSPArr Arrow_DSPArr ArrowChoice_DSPArr.

  Definition ArrowEq_optDSP : ArrowEq optDSP :=
    @ArrowEq_optionArrT DSPArr ArrowEq_DSPArr.

  Definition ArrowLaws_optDSP : ArrowLaws optDSP :=
    @ArrowLaws_optionArrT DSPArr Arrow_DSPArr ArrowChoice_DSPArr
      ArrowEq_DSPArr ArrowLaws_DSPArr ArrowChoiceLaws_DSPArr.

  Definition ArrowApply_optDSP : ArrowApply optDSP :=
    @ArrowApply_optionArrT DSPArr Arrow_DSPArr ArrowChoice_DSPArr ArrowApply_DSPArr.

  Definition ArrowApplyLaws_optDSP : ArrowApplyLaws optDSP :=
    @ArrowApplyLaws_optionArrT DSPArr Arrow_DSPArr ArrowChoice_DSPArr
      ArrowApply_DSPArr ArrowEq_DSPArr ArrowLaws_DSPArr ArrowChoiceLaws_DSPArr
      ArrowApplyLaws_DSPArr.

  (** *** State-over-option layer *)

  Definition DSPStExcArr (S : Type) := stateArrT S optDSP.

  Definition ArrowEq_DSPStExcArr (S : Type) : ArrowEq (DSPStExcArr S) :=
    @ArrowEq_stateArrT S optDSP ArrowEq_optDSP.

  Definition ArrowLaws_DSPStExcArr (S : Type) : ArrowLaws (DSPStExcArr S) :=
    @ArrowLaws_stateArrT S optDSP Arrow_optDSP ArrowEq_optDSP ArrowLaws_optDSP.

  Definition ArrowApply_DSPStExcArr (S : Type) : ArrowApply (DSPStExcArr S) :=
    @ArrowApply_stateArrT S optDSP Arrow_optDSP ArrowApply_optDSP.

  Definition ArrowApplyLaws_DSPStExcArr (S : Type) : ArrowApplyLaws (DSPStExcArr S) :=
    @ArrowApplyLaws_stateArrT S optDSP Arrow_optDSP ArrowApply_optDSP
      ArrowEq_optDSP ArrowLaws_optDSP ArrowApplyLaws_optDSP.

End DSPStacks.

Section ASLPStacks.

  (** *** State layer *)

  Definition ASLPStArr (S : Type) := stateArrT S ASLPArr.

  Definition ArrowEq_ASLPStArr (S : Type) : ArrowEq (ASLPStArr S) :=
    @ArrowEq_stateArrT S ASLPArr ArrowEq_ASLPArr.

  Definition ArrowLaws_ASLPStArr (S : Type) : ArrowLaws (ASLPStArr S) :=
    @ArrowLaws_stateArrT S ASLPArr Arrow_ASLPArr ArrowEq_ASLPArr ArrowLaws_ASLPArr.

  Definition ArrowApply_ASLPStArr (S : Type) : ArrowApply (ASLPStArr S) :=
    @ArrowApply_stateArrT S ASLPArr Arrow_ASLPArr ArrowApply_ASLPArr.

  Definition ArrowApplyLaws_ASLPStArr (S : Type) : ArrowApplyLaws (ASLPStArr S) :=
    @ArrowApplyLaws_stateArrT S ASLPArr Arrow_ASLPArr ArrowApply_ASLPArr
      ArrowEq_ASLPArr ArrowLaws_ASLPArr ArrowApplyLaws_ASLPArr.

  (** *** Option layer *)

  Definition optASLP := optionArrT ASLPArr.

  Definition Arrow_optASLP : Arrow optASLP :=
    @Arrow_optionArrT ASLPArr Arrow_ASLPArr ArrowChoice_ASLPArr.

  Definition ArrowEq_optASLP : ArrowEq optASLP :=
    @ArrowEq_optionArrT ASLPArr ArrowEq_ASLPArr.

  Definition ArrowLaws_optASLP : ArrowLaws optASLP :=
    @ArrowLaws_optionArrT ASLPArr Arrow_ASLPArr ArrowChoice_ASLPArr
      ArrowEq_ASLPArr ArrowLaws_ASLPArr ArrowChoiceLaws_ASLPArr.

  Definition ArrowApply_optASLP : ArrowApply optASLP :=
    @ArrowApply_optionArrT ASLPArr Arrow_ASLPArr ArrowChoice_ASLPArr ArrowApply_ASLPArr.

  Definition ArrowApplyLaws_optASLP : ArrowApplyLaws optASLP :=
    @ArrowApplyLaws_optionArrT ASLPArr Arrow_ASLPArr ArrowChoice_ASLPArr
      ArrowApply_ASLPArr ArrowEq_ASLPArr ArrowLaws_ASLPArr
      ArrowChoiceLaws_ASLPArr ArrowApplyLaws_ASLPArr.

  (** *** State-over-option layer *)

  Definition ASLPStExcArr (S : Type) := stateArrT S optASLP.

  Definition ArrowEq_ASLPStExcArr (S : Type) : ArrowEq (ASLPStExcArr S) :=
    @ArrowEq_stateArrT S optASLP ArrowEq_optASLP.

  Definition ArrowLaws_ASLPStExcArr (S : Type) : ArrowLaws (ASLPStExcArr S) :=
    @ArrowLaws_stateArrT S optASLP Arrow_optASLP ArrowEq_optASLP ArrowLaws_optASLP.

  Definition ArrowApply_ASLPStExcArr (S : Type) : ArrowApply (ASLPStExcArr S) :=
    @ArrowApply_stateArrT S optASLP Arrow_optASLP ArrowApply_optASLP.

  Definition ArrowApplyLaws_ASLPStExcArr (S : Type) : ArrowApplyLaws (ASLPStExcArr S) :=
    @ArrowApplyLaws_stateArrT S optASLP Arrow_optASLP ArrowApply_optASLP
      ArrowEq_optASLP ArrowLaws_optASLP ArrowApplyLaws_optASLP.

End ASLPStacks.

(** ** Relations recovered from DSP arrows *)

Section DSPRelation.

  (** *** Normal form: [dspOf] presentations *)

  Definition DSPhealthy {X Y} (w : SPArrT X Y) : Prop :=
    exists R : SPureArr X Y, forall P y, w P y <-> dspOf R P y.

  Lemma dsp_healthy_hom {X Y} (w : SPArrT X Y) :
    DSPhealthy w -> sp_monotone w /\ sp_strict w /\ sp_conjunctive w.
  Proof.
    intros [R HR]. split; [|split].
    - intros P Q HPQ y Hw. apply HR in Hw. apply HR. destruct Hw as [[x [Hx HRx]] Hd]. split.
      + exists x. split; [exact (HPQ x Hx) | exact HRx].
      + intros x' Hx'. exact (HPQ x' (Hd x' Hx')).
    - intros y Hw. apply HR in Hw. destruct Hw as [[x [[] _]] _].
    - intros I [i0] P y. rewrite (HR _ y). split.
      + intros [[x [Hx HRx]] Hd] i. apply (HR _ y). split.
        * exists x. split; [exact (Hx i) | exact HRx].
        * intros x' Hx'. exact (Hd x' Hx' i).
      + intro Hall. split.
        * destruct (proj1 (HR _ y) (Hall i0)) as [[x [_ HRx]] _].
          exists x. split; [|exact HRx].
          intro i. exact (proj2 (proj1 (HR _ y) (Hall i)) x HRx).
        * intros x HRx i. exact (proj2 (proj1 (HR _ y) (Hall i)) x HRx).
  Qed.

  Lemma dsp_hom_healthy {X Y} (w : SPArrT X Y) :
    sp_monotone w /\ sp_strict w /\ sp_conjunctive w -> DSPhealthy w.
  Proof.
    intros [Hm [Hs Hc]].
    exists (fun x y => w (fun _ => True) y /\ forall i : { Q : X -> Prop | w Q y }, proj1_sig i x).
    intros P y. unfold dspOf, aspOf, dslpOf. split.
    - intro Hw.
      assert (Htop : w (fun _ => True) y).
      { apply (Hm P); [intros; exact I | exact Hw]. }
      assert (Hleast : w (fun x => forall i : { Q : X -> Prop | w Q y }, proj1_sig i x) y).
      { exact (proj2 (Hc _ (inhabits (exist (fun Q => w Q y) P Hw)) (fun i => proj1_sig i) y)
                     (fun i => proj2_sig i)). }
      split.
      + apply NNPP. intro Hno. apply (Hs y).
        apply (Hm (fun x => forall i : { Q : X -> Prop | w Q y }, proj1_sig i x)); [|exact Hleast].
        intros x Hx. apply Hno. exists x.
        split; [exact (Hx (exist _ P Hw)) | split; [exact Htop | exact Hx]].
      + intros x [_ Hx]. exact (Hx (exist _ P Hw)).
    - intros [[x0 [_ [Htop _]]] Hall].
      apply (Hm (fun x => forall i : { Q : X -> Prop | w Q y }, proj1_sig i x)).
      + intros x Hx. exact (Hall x (conj Htop Hx)).
      + exact (proj2 (Hc _ (inhabits (exist (fun Q => w Q y) (fun _ => True) Htop))
                        (fun i => proj1_sig i) y) (fun i => proj2_sig i)).
  Qed.

  Theorem dsp_hom_iff {X Y} (w : SPArrT X Y) :
    DSPhealthy w <-> sp_monotone w /\ sp_strict w /\ sp_conjunctive w.
  Proof. split; [apply dsp_healthy_hom | apply dsp_hom_healthy]. Qed.

  (** *** Recovered relation *)

  Definition dspRel {X Y} (w : DSPArr X Y) : SPureArr X Y :=
    fun x y => getDSP w (fun _ => True) y /\ ~ getDSP w (fun z => z <> x) y.

  Lemma dspRel_of {X Y} (R : SPureArr X Y) (w : DSPArr X Y) :
    (forall P y, getDSP w P y <-> dspOf R P y) -> Rel_eq (dspRel w) R.
  Proof. intros Hw x y. unfold dspRel. rewrite !Hw. symmetry. apply dspOf_rel. Qed.

  Lemma dspRel_spec {X Y} (w : DSPArr X Y) P y :
    getDSP w P y <-> dspOf (dspRel w) P y.
  Proof.
    destruct (dsp_hom_healthy _ (proj2_sig w)) as [R HR].
    assert (Hrel : Rel_eq (dspRel w) R) by (apply dspRel_of; exact HR).
    unfold getDSP. rewrite HR. unfold dspOf, aspOf, dslpOf.
    split; intros [Ha Hd]; split.
    - destruct Ha as [x [HP Hx]]. exists x. split; [exact HP | apply Hrel; exact Hx].
    - intros x Hx. apply Hd. apply Hrel. exact Hx.
    - destruct Ha as [x [HP Hx]]. exists x. split; [exact HP | apply Hrel; exact Hx].
    - intros x Hx. apply Hd. apply Hrel. exact Hx.
  Qed.

  Theorem dspRel_faithful {X Y} (w v : DSPArr X Y) :
    Rel_eq (dspRel w) (dspRel v) -> DSPArr_eq w v.
  Proof.
    intros H P y. rewrite (dspRel_spec w P y), (dspRel_spec v P y).
    exact (dspOf_cong _ _ H P y).
  Qed.

  Theorem dspRel_faithful_conv {X Y} (w v : DSPArr X Y) :
    DSPArr_eq w v -> Rel_eq (dspRel w) (dspRel v).
  Proof.
    intros H x y. unfold dspRel. split.
    - intros [Ht Hn]. split; [apply H; exact Ht |].
      intro Hc. apply Hn. apply H. exact Hc.
    - intros [Ht Hn]. split; [apply H; exact Ht |].
      intro Hc. apply Hn. apply H. exact Hc.
  Qed.

  (** *** Operation contracts *)

  Lemma dspRel_pure {X Y} (h : X -> Y) : Rel_eq (dspRel (pure_DSP h)) (arr_pure h).
  Proof. apply dspRel_of. intros P y. reflexivity. Qed.

  Lemma dspRel_comp {X Y Z} (w : DSPArr X Y) (v : DSPArr Y Z) :
    Rel_eq (dspRel (comp_DSP w v)) (arr_comp (dspRel w) (dspRel v)).
  Proof.
    intros x z.
    exact (iff_trans (morphism_comp aspOfDSP_morphism w v (fun a => a = x) z)
                     (aspRel_comp (aspOfDSP w) (aspOfDSP v) x z)).
  Qed.

  Lemma dspRel_first {X Y C} (w : DSPArr X Y) :
    Rel_eq (dspRel (@first_DSP X Y C w)) (arr_first (dspRel w)).
  Proof.
    intros [x c] [y d].
    exact (iff_trans (morphism_first aspOfDSP_morphism w (fun a => a = (x, c)) (y, d))
                     (aspRel_first (aspOfDSP w) (x, c) (y, d))).
  Qed.

  Lemma dspRel_left {X Y C} (w : DSPArr X Y) :
    Rel_eq (dspRel (@left_DSP X Y C w)) (arr_left (dspRel w)).
  Proof.
    intros x y.
    exact (iff_trans (morphism_left aspOfDSP_morphism w (fun a => a = x) y)
                     (aspRel_left (aspOfDSP w) x y)).
  Qed.

  (** Application reads the stored DSP arrow itself, so its domain is DSP-specific. *)
  Definition appRel {A B} : SPureArr (DSPArr A B * A) B :=
    fun p b => dspRel (fst p) (snd p) b.

  Lemma dspRel_app {A B} : Rel_eq (dspRel (@app_DSP A B)) appRel.
  Proof.
    apply dspRel_of. intros P b. unfold dspOf, aspOf, dslpOf, asp, dslp, appRel. split.
    - intros [[f [a [Hp Hf]]] Hall]. split.
      + exists (f, a). split; [ exact Hp | exact Hf ].
      + intros [f' a'] Hf'. exact (Hall f' a' Hf').
    - intros [[[f a] [Hp Hf]] Hall]. split.
      + exists f, a. split; [ exact Hp | exact Hf ].
      + intros f' a' Hf'. exact (Hall (f', a') Hf').
  Qed.

  Lemma dspRel_second {X Y C} (w : DSPArr X Y) :
    Rel_eq (dspRel (@arr_second DSPArr Arrow_DSPArr X Y C w))
      (@arr_second Rel Arrow_Rel X Y C (dspRel w)).
  Proof.
    unfold arr_second. cbn [arr_comp arr_pure arr_first Arrow_DSPArr].
    repeat first [setoid_rewrite dspRel_comp | setoid_rewrite dspRel_pure
      | setoid_rewrite dspRel_first].
    reflexivity.
  Qed.

  (** *** Symmetric and combined variants *)

  Lemma dspRel_pure_sym {X Y} (h : X -> Y) : Rel_eq (arr_pure h) (dspRel (pure_DSP h)).
  Proof. intros x y. symmetry. apply dspRel_pure. Qed.

  Lemma dspRel_comp_sym {X Y Z} (w : DSPArr X Y) (v : DSPArr Y Z) :
    Rel_eq (arr_comp (dspRel w) (dspRel v)) (dspRel (comp_DSP w v)).
  Proof. intros x z. symmetry. apply dspRel_comp. Qed.

  Lemma dspRel_first_sym {X Y C} (w : DSPArr X Y) :
    Rel_eq (arr_first (dspRel w)) (dspRel (@first_DSP X Y C w)).
  Proof. intros p q. symmetry. apply dspRel_first. Qed.

  Lemma dspRel_left2 {A B C D} (f : DSPArr A B) :
    Rel_eq (dspRel (@left_DSP _ _ D (@left_DSP A B C f))) (arr_left (arr_left (dspRel f))).
  Proof. etransitivity; [apply dspRel_left | apply Rel_left_cong; apply dspRel_left]. Qed.

  Lemma dspRel_first_left {A B C D} (f : DSPArr A B) :
    Rel_eq (dspRel (@first_DSP _ _ D (@left_DSP A B C f))) (arr_first (arr_left (dspRel f))).
  Proof. etransitivity; [apply dspRel_first | apply Rel_first_cong; apply dspRel_left]. Qed.

  Lemma dspRel_left_first {A B C D} (f : DSPArr A B) :
    Rel_eq (dspRel (@left_DSP _ _ (C * D)%type (@first_DSP A B D f)))
      (arr_left (arr_first (dspRel f))).
  Proof. etransitivity; [apply dspRel_left | apply Rel_left_cong; apply dspRel_first]. Qed.

  (** *** Semantic contracts *)

  Definition RelArrow_DSPArr : RelArrow DSPArr := {|
    rel_reading := @dspRel; rel_pure := @dspRel_pure; rel_comp := @dspRel_comp;
    rel_first := fun A B C f a c b d => dspRel_first f (a, c) (b, d)
  |}.

  Definition RelArrowChoice_DSPArr :
    @RelArrowChoice DSPArr Arrow_DSPArr ArrowChoice_DSPArr RelArrow_DSPArr :=
    @Build_RelArrowChoice DSPArr Arrow_DSPArr ArrowChoice_DSPArr RelArrow_DSPArr
      (@dspRel_left).

  Definition RelArrowApply_DSPArr :
    @RelArrowApply DSPArr Arrow_DSPArr ArrowApply_DSPArr RelArrow_DSPArr :=
    @Build_RelArrowApply DSPArr Arrow_DSPArr ArrowApply_DSPArr RelArrow_DSPArr
      (fun A B f a b => dspRel_app (f, a) b).

  Definition RelArrowEq_DSPArr :
    @RelArrowEq DSPArr Arrow_DSPArr ArrowEq_DSPArr RelArrow_DSPArr :=
    @Build_RelArrowEq DSPArr Arrow_DSPArr ArrowEq_DSPArr RelArrow_DSPArr
      (fun A B f g => conj (dspRel_faithful_conv f g) (dspRel_faithful f g)).

End DSPRelation.

(** ** Relations recovered from ASLP arrows *)

Section ASLPRelation.

  (** *** Normal form: [aslpOf] presentations *)

  Definition ASLPhealthy {X Y} (w : SPArrT X Y) : Prop :=
    exists R : SPureArr X Y, forall P y, w P y <-> aslpOf R P y.

  Lemma aslp_healthy_hom {X Y} (w : SPArrT X Y) :
    ASLPhealthy w -> sp_monotone w /\ sp_terminating w /\ sp_disjunctive w.
  Proof.
    intros [R HR]. split; [|split].
    - intros P Q HPQ y Hw. apply HR in Hw. apply HR. destruct Hw as [[x [Hx HRx]] | Hd].
      + left. exists x. split; [exact (HPQ x Hx) | exact HRx].
      + right. intros x Hx. exact (HPQ x (Hd x Hx)).
    - intro y. apply (HR _ y). right. intros x _. exact I.
    - intros I [i0] P y. rewrite (HR _ y). split.
      + intros [[x [[i Hi] HRx]] | Hd].
        * exists i. apply (HR _ y). left. exists x. split; assumption.
        * destruct (classic (exists x, R x y)) as [[x HRx] | Hno].
          -- destruct (Hd x HRx) as [i Hi]. exists i. apply (HR _ y).
             left. exists x. split; assumption.
          -- exists i0. apply (HR _ y). right. intros x HRx. destruct (Hno (ex_intro _ x HRx)).
      + intros [i Hw]. apply (HR _ y) in Hw. destruct Hw as [[x [Hx HRx]] | Hd].
        * left. exists x. split; [exists i; exact Hx | exact HRx].
        * right. intros x HRx. exists i. exact (Hd x HRx).
  Qed.

  Lemma aslp_hom_healthy {X Y} (w : SPArrT X Y) :
    sp_monotone w /\ sp_terminating w /\ sp_disjunctive w -> ASLPhealthy w.
  Proof.
    intros [Hm [Ht Hd]].
    assert (Hsplit : forall P y,
               w P y <-> w (fun _ => False) y \/ exists x, P x /\ w (fun z => z = x) y).
    { intros P y. split.
      - intro Hw.
        pose (F := fun (i : option { x : X | P x }) (z : X) =>
                     match i with Some x => z = proj1_sig x | None => False end).
        assert (HF : w (fun z => exists i, F i z) y).
        { apply (Hm P); [|exact Hw]. intros z Hz. exists (Some (exist _ z Hz)). reflexivity. }
        apply (Hd _ (inhabits None) F y) in HF.
        destruct HF as [[[x Hx] |] Hw'];
          [right; exists x; split; [exact Hx | exact Hw'] | left; exact Hw'].
      - intros [Hw | [x [Hx Hw]]].
        + apply (Hm (fun _ => False)); [intros z [] | exact Hw].
        + apply (Hm (fun z => z = x)); [intros z ->; exact Hx | exact Hw]. }
    exists (fun x y => ~ w (fun _ => False) y /\ w (fun z => z = x) y).
    intros P y. unfold aslpOf, aspOf, dslpOf.
    destruct (classic (w (fun _ => False) y)) as [Hbot | Hnbot].
    - split.
      + intros _. right. intros x [Hn _]. destruct (Hn Hbot).
      + intros _. apply (Hm (fun _ => False)); [intros x [] | exact Hbot].
    - rewrite (Hsplit P y). split.
      + intros [Hw | [x [Hx Hw]]]; [contradiction |].
        left. exists x. split; [exact Hx | split; assumption].
      + intros [[x [Hx [_ Hw]]] | Hall]; [right; exists x; split; assumption |].
        destruct (proj1 (Hsplit (fun _ => True) y) (Ht y)) as [Hw | [x0 [_ Hw0]]];
          [contradiction |].
        right. exists x0. split; [exact (Hall x0 (conj Hnbot Hw0)) | exact Hw0].
  Qed.

  Theorem aslp_hom_iff {X Y} (w : SPArrT X Y) :
    ASLPhealthy w <-> sp_monotone w /\ sp_terminating w /\ sp_disjunctive w.
  Proof. split; [apply aslp_healthy_hom | apply aslp_hom_healthy]. Qed.

  (** *** Recovered relation *)

  Definition aslpRel {X Y} (w : ASLPArr X Y) : SPureArr X Y :=
    fun x y => ~ getASLP w (fun _ => False) y /\ getASLP w (fun z => z = x) y.

  Lemma aslpRel_of {X Y} (R : SPureArr X Y) (w : ASLPArr X Y) :
    (forall P y, getASLP w P y <-> aslpOf R P y) -> Rel_eq (aslpRel w) R.
  Proof. intros Hw x y. unfold aslpRel. rewrite !Hw. symmetry. apply aslpOf_rel. Qed.

  Lemma aslpRel_spec {X Y} (w : ASLPArr X Y) P y :
    getASLP w P y <-> aslpOf (aslpRel w) P y.
  Proof.
    destruct (aslp_hom_healthy _ (proj2_sig w)) as [R HR].
    assert (Hrel : Rel_eq (aslpRel w) R) by (apply aslpRel_of; exact HR).
    unfold getASLP. rewrite HR.
    exact (aslpOf_cong R (aslpRel w) (fun a b => iff_sym (Hrel a b)) P y).
  Qed.

  Theorem aslpRel_faithful {X Y} (w v : ASLPArr X Y) :
    Rel_eq (aslpRel w) (aslpRel v) -> ASLPArr_eq w v.
  Proof.
    intros H P y. rewrite (aslpRel_spec w P y), (aslpRel_spec v P y).
    exact (aslpOf_cong _ _ H P y).
  Qed.

  Theorem aslpRel_faithful_conv {X Y} (w v : ASLPArr X Y) :
    ASLPArr_eq w v -> Rel_eq (aslpRel w) (aslpRel v).
  Proof.
    intros H x y. unfold aslpRel. split.
    - intros [Hn Hs]. split; [|apply H; exact Hs].
      intro Hc. apply Hn. apply H. exact Hc.
    - intros [Hn Hs]. split; [|apply H; exact Hs].
      intro Hc. apply Hn. apply H. exact Hc.
  Qed.

  Lemma aslpRel_aspOfASLP {X Y} (w : ASLPArr X Y) x y :
    aslpRel w x y <-> aspRel (aspOfASLP w) x y.
  Proof. apply and_comm. Qed.

  (** *** Operation contracts *)

  Lemma aslpRel_pure {X Y} (h : X -> Y) : Rel_eq (aslpRel (pure_ASLP h)) (arr_pure h).
  Proof. apply aslpRel_of. intros P y. reflexivity. Qed.

  Lemma aslpRel_comp {X Y Z} (w : ASLPArr X Y) (v : ASLPArr Y Z) :
    Rel_eq (aslpRel (comp_ASLP w v)) (arr_comp (aslpRel w) (aslpRel v)).
  Proof.
    intros x z. rewrite aslpRel_aspOfASLP.
    etransitivity; [ exact (morphism_comp aspOfASLP_morphism w v (fun a => a = x) z) |].
    etransitivity; [ exact (aspRel_comp (aspOfASLP w) (aspOfASLP v) x z) |].
    split; intros [y [H1 H2]]; exists y.
    - exact (conj (proj2 (aslpRel_aspOfASLP w x y) H1) (proj2 (aslpRel_aspOfASLP v y z) H2)).
    - exact (conj (proj1 (aslpRel_aspOfASLP w x y) H1) (proj1 (aslpRel_aspOfASLP v y z) H2)).
  Qed.

  Lemma aslpRel_first {X Y C} (w : ASLPArr X Y) :
    Rel_eq (aslpRel (@first_ASLP X Y C w)) (arr_first (aslpRel w)).
  Proof.
    intros [x c] [y d]. rewrite aslpRel_aspOfASLP.
    etransitivity;
      [ exact (morphism_first aspOfASLP_morphism w (fun a => a = (x, c)) (y, d)) |].
    etransitivity; [ exact (aspRel_first (aspOfASLP w) (x, c) (y, d)) |].
    cbn [fst snd]. rewrite <- aslpRel_aspOfASLP. reflexivity.
  Qed.

  Lemma aslpRel_left {X Y C} (w : ASLPArr X Y) :
    Rel_eq (aslpRel (@left_ASLP X Y C w)) (arr_left (aslpRel w)).
  Proof.
    intros x y. rewrite aslpRel_aspOfASLP.
    etransitivity; [ exact (morphism_left aspOfASLP_morphism w (fun a => a = x) y) |].
    etransitivity; [ exact (aspRel_left (aspOfASLP w) x y) |].
    destruct x as [a | c], y as [b | d].
    - exact (iff_sym (aslpRel_aspOfASLP w a b)).
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  Definition appRelA {A B} : SPureArr (ASLPArr A B * A) B :=
    fun p b => aslpRel (fst p) (snd p) b.

  Lemma aslpRel_app {A B} : Rel_eq (aslpRel (@app_ASLP A B)) appRelA.
  Proof.
    apply aslpRel_of. intros P b. unfold aslpOf, aspOf, dslpOf, asp, dslp, appRelA. split.
    - intros [[f [a [Hp Hf]]] | Hall]; [ left | right ].
      + exists (f, a). split; [ exact Hp | exact (proj2 (aslpRel_aspOfASLP f a b) Hf) ].
      + intros [f a] Hf. exact (Hall f a (proj1 (aslpRel_aspOfASLP f a b) Hf)).
    - intros [[[f a] [Hp Hf]] | Hall]; [ left | right ].
      + exists f, a. split; [ exact Hp | exact (proj1 (aslpRel_aspOfASLP f a b) Hf) ].
      + intros f a Hf. exact (Hall (f, a) (proj2 (aslpRel_aspOfASLP f a b) Hf)).
  Qed.

  Lemma aslpRel_second {X Y C} (w : ASLPArr X Y) :
    Rel_eq (aslpRel (@arr_second ASLPArr Arrow_ASLPArr X Y C w))
      (@arr_second Rel Arrow_Rel X Y C (aslpRel w)).
  Proof.
    unfold arr_second. cbn [arr_comp arr_pure arr_first Arrow_ASLPArr].
    repeat first [setoid_rewrite aslpRel_comp | setoid_rewrite aslpRel_pure
      | setoid_rewrite aslpRel_first].
    reflexivity.
  Qed.

  (** *** Left/first combinations *)

  Lemma aslpRel_left2 {A B C D} (f : ASLPArr A B) :
    Rel_eq (aslpRel (@left_ASLP _ _ D (@left_ASLP A B C f))) (arr_left (arr_left (aslpRel f))).
  Proof. etransitivity; [apply aslpRel_left | apply Rel_left_cong; apply aslpRel_left]. Qed.

  Lemma aslpRel_first_left {A B C D} (f : ASLPArr A B) :
    Rel_eq (aslpRel (@first_ASLP _ _ D (@left_ASLP A B C f))) (arr_first (arr_left (aslpRel f))).
  Proof. etransitivity; [apply aslpRel_first | apply Rel_first_cong; apply aslpRel_left]. Qed.

  Lemma aslpRel_left_first {A B C D} (f : ASLPArr A B) :
    Rel_eq (aslpRel (@left_ASLP _ _ (C * D)%type (@first_ASLP A B D f)))
      (arr_left (arr_first (aslpRel f))).
  Proof. etransitivity; [apply aslpRel_left | apply Rel_left_cong; apply aslpRel_first]. Qed.

  (** *** Semantic contracts *)

  Definition RelArrow_ASLPArr : RelArrow ASLPArr := {|
    rel_reading := @aslpRel; rel_pure := @aslpRel_pure; rel_comp := @aslpRel_comp;
    rel_first := fun A B C f a c b d => aslpRel_first f (a, c) (b, d)
  |}.

  Definition RelArrowChoice_ASLPArr :
    @RelArrowChoice ASLPArr Arrow_ASLPArr ArrowChoice_ASLPArr RelArrow_ASLPArr :=
    @Build_RelArrowChoice ASLPArr Arrow_ASLPArr ArrowChoice_ASLPArr RelArrow_ASLPArr
      (@aslpRel_left).

  Definition RelArrowApply_ASLPArr :
    @RelArrowApply ASLPArr Arrow_ASLPArr ArrowApply_ASLPArr RelArrow_ASLPArr :=
    @Build_RelArrowApply ASLPArr Arrow_ASLPArr ArrowApply_ASLPArr RelArrow_ASLPArr
      (fun A B f a b => aslpRel_app (f, a) b).

  Definition RelArrowEq_ASLPArr :
    @RelArrowEq ASLPArr Arrow_ASLPArr ArrowEq_ASLPArr RelArrow_ASLPArr :=
    @Build_RelArrowEq ASLPArr Arrow_ASLPArr ArrowEq_ASLPArr RelArrow_ASLPArr
      (fun A B f g => conj (aslpRel_faithful_conv f g) (aslpRel_faithful f g)).

End ASLPRelation.

(** ** DSP/ASLP relation constructors *)

Definition dspOfRelArr {X Y} (R : SPureArr X Y) : DSPArr X Y :=
  exist _ (dspOf R) (dsp_healthy_hom _ (ex_intro _ R (fun P y => iff_refl _))).

Lemma dspRel_ofRelArr {X Y} (R : SPureArr X Y) x y : dspRel (dspOfRelArr R) x y <-> R x y.
Proof. exact (dspRel_of R (dspOfRelArr R) (fun P y => iff_refl _) x y). Qed.

Definition aslpOfRelArr {X Y} (R : SPureArr X Y) : ASLPArr X Y :=
  exist _ (aslpOf R) (aslp_healthy_hom _ (ex_intro _ R (fun P y => iff_refl _))).

Lemma aslpRel_ofRelArr {X Y} (R : SPureArr X Y) x y : aslpRel (aslpOfRelArr R) x y <-> R x y.
Proof. exact (aslpRel_of R (aslpOfRelArr R) (fun P y => iff_refl _) x y). Qed.

(** ** The four classes are distinct

    One arrow on [bool] separates them: its output [true] is produced from
    both inputs, and its output [false] from none.  As a DSP arrow it is
    neither terminating nor disjunctive, so it is the transformer of no
    DSLP arrow and of no ASP arrow.  As an ASLP arrow it is neither strict
    nor conjunctive, so it is the transformer of no ASP arrow and of no
    DSLP arrow.  As a DSLP arrow it is not disjunctive, so no ASP arrow has
    its transformer.

    The failures at the true and the false predicate use the output that is
    never produced; the failures at joins and meets use the output produced
    from both inputs.  DSP still preserves nonempty meets and ASLP nonempty
    joins: that is the healthiness of [DSPArr] and [ASLPArr]. *)

#[program] Definition dspTrueFromBoth : DSPArr bool bool :=
  fun P y => y = true /\ forall x, P x.
Next Obligation.
  split; [| split ].
  - intros P Q HPQ y [Hy H]. split; [ exact Hy | intro x; exact (HPQ x (H x)) ].
  - intros y [_ H]. exact (H true).
  - intros J [j0] p y. split.
    + intros [Hy H] j. split; [ exact Hy | intro x; exact (H x j) ].
    + intro H. split; [ exact (proj1 (H j0)) | intros x j; exact (proj2 (H j) x) ].
Qed.

#[program] Definition aslpTrueFromBoth : ASLPArr bool bool :=
  fun P y => y = false \/ exists x, P x.
Next Obligation.
  split; [| split ].
  - intros P Q HPQ y [Hy | [x Hx]]; [ left; exact Hy | right; exists x; exact (HPQ x Hx) ].
  - intro y. right. exists true. exact I.
  - intros J [j0] p y. split.
    + intros [Hy | [x [j Hj]]]; [ exists j0; left; exact Hy | exists j; right; exists x; exact Hj ].
    + intros [j [Hy | [x Hx]]]; [ left; exact Hy | right; exists x, j; exact Hx ].
Qed.

#[program] Definition dslpTrueFromBoth : DSLPArr bool bool :=
  fun P y => y = true -> forall x, P x.
Next Obligation.
  split; [| split ].
  - intros P Q HPQ y H Hy x. exact (HPQ x (H Hy x)).
  - intros y _ x. exact I.
  - intros J _ p y. split.
    + intros H j Hy x. exact (H Hy x j).
    + intros H Hy x j. exact (H j Hy x).
Qed.

Theorem dsp_not_terminating : ~ sp_terminating (getDSP dspTrueFromBoth).
Proof. intro H. destruct (H false) as [Hf _]. discriminate Hf. Qed.

Theorem dsp_not_disjunctive : ~ sp_disjunctive (getDSP dspTrueFromBoth).
Proof.
  intro H.
  assert (Hj : getDSP dspTrueFromBoth (fun x => exists i : bool, x = i) true).
  { split; [ reflexivity | intro x; exists x; reflexivity ]. }
  destruct (proj1 (H bool (inhabits true) (fun i x => x = i) true) Hj) as [i [_ Hi]].
  assert (Hn : negb i = i) by exact (Hi (negb i)).
  destruct i; discriminate Hn.
Qed.

Theorem aslp_not_strict : ~ sp_strict (getASLP aslpTrueFromBoth).
Proof. intro H. apply (H false). left. reflexivity. Qed.

Theorem aslp_not_conjunctive : ~ sp_conjunctive (getASLP aslpTrueFromBoth).
Proof.
  intro H.
  assert (Hm : forall i : bool, getASLP aslpTrueFromBoth (fun x => x = i) true).
  { intro i. right. exists i. reflexivity. }
  destruct (proj2 (H bool (inhabits true) (fun i x => x = i) true) Hm) as [Hy | [x Hx]].
  - discriminate Hy.
  - assert (Ht : x = true) by exact (Hx true).
    assert (Hf : x = false) by exact (Hx false).
    rewrite Ht in Hf. discriminate Hf.
Qed.

Theorem dslp_not_disjunctive : ~ sp_disjunctive (getDSLPArr dslpTrueFromBoth).
Proof.
  intro H.
  assert (Hj : getDSLPArr dslpTrueFromBoth (fun x => exists i : bool, x = i) true).
  { intros _ x. exists x. reflexivity. }
  destruct (proj1 (H bool (inhabits true) (fun i x => x = i) true) Hj) as [i Hi].
  assert (Hn : negb i = i) by exact (Hi eq_refl (negb i)).
  destruct i; discriminate Hn.
Qed.

(** Healthiness is a property of the transformer up to pointwise
    equivalence. *)
Lemma sp_disjunctive_iff {A B} (f g : SPArrT A B) :
  (forall P b, f P b <-> g P b) -> sp_disjunctive f -> sp_disjunctive g.
Proof.
  intros E Hd I HI p b. split.
  - intro Hg. destruct (proj1 (Hd I HI p b) (proj2 (E _ b) Hg)) as [i Hi].
    exists i. exact (proj1 (E _ b) Hi).
  - intros [i Hi]. apply (proj1 (E _ b)). apply (proj2 (Hd I HI p b)).
    exists i. exact (proj2 (E _ b) Hi).
Qed.

Lemma sp_conjunctive_iff {A B} (f g : SPArrT A B) :
  (forall P b, f P b <-> g P b) -> sp_conjunctive f -> sp_conjunctive g.
Proof.
  intros E Hc I HI p b. split.
  - intros Hg i.
    exact (proj1 (E _ b) (proj1 (Hc I HI p b) (proj2 (E _ b) Hg) i)).
  - intro Hall. apply (proj1 (E _ b)). apply (proj2 (Hc I HI p b)).
    intro i. exact (proj2 (E _ b) (Hall i)).
Qed.

Corollary no_ASPArr_for_dsp :
  ~ exists w : ASPArr bool bool,
      forall P y, getASPArr w P y <-> getDSP dspTrueFromBoth P y.
Proof.
  intros [w E]. apply dsp_not_disjunctive.
  exact (sp_disjunctive_iff _ _ E (proj2 (proj2 (proj2_sig w)))).
Qed.

Corollary no_DSLPArr_for_dsp :
  ~ exists w : DSLPArr bool bool,
      forall P y, getDSLPArr w P y <-> getDSP dspTrueFromBoth P y.
Proof.
  intros [w E]. apply dsp_not_terminating.
  intro b. exact (proj1 (E _ b) (getDSLPArr_terminating w b)).
Qed.

Corollary no_ASPArr_for_aslp :
  ~ exists w : ASPArr bool bool,
      forall P y, getASPArr w P y <-> getASLP aslpTrueFromBoth P y.
Proof.
  intros [w E]. apply aslp_not_strict.
  intros b Hb. exact (getASPArr_strict w b (proj2 (E _ b) Hb)).
Qed.

Corollary no_DSLPArr_for_aslp :
  ~ exists w : DSLPArr bool bool,
      forall P y, getDSLPArr w P y <-> getASLP aslpTrueFromBoth P y.
Proof.
  intros [w E]. apply aslp_not_conjunctive.
  exact (sp_conjunctive_iff _ _ E (proj2 (proj2 (proj2_sig w)))).
Qed.

Corollary no_ASPArr_for_dslp :
  ~ exists w : ASPArr bool bool,
      forall P y, getASPArr w P y <-> getDSLPArr dslpTrueFromBoth P y.
Proof.
  intros [w E]. apply dslp_not_disjunctive.
  exact (sp_disjunctive_iff _ _ E (proj2 (proj2 (proj2_sig w)))).
Qed.

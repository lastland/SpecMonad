# Lib context

Parent: [Code](Code.md). Conventions: [CLAUDE.md](../../../CLAUDE.md).

## Contracts

[Arrow.v](../../../Code/Lib/Arrow/Arrow.v) defines pure, sequential composition (first argument runs
first), and `first`; `second`, split, and fanout are derived. `ArrowEq` selects
an equivalence, not necessarily Leibniz equality. `ArrowLaws` includes product
naturality, proper composition/first, and registered pointwise pure congruence
through `pure_proper`. Choice has sum laws and proper left.
The core helpers `first_constant` and `pure_comp_ext` obtain pure congruence
from their selected core-law dictionary, independently of application laws.
`arr_pure_ext` remains a separate functional-extensionality-based lemma without
core-law premises. There is no separate application-derived pure instance:
pure congruence is now a core premise, not an independent application consequence.
`second_constant` derives the companion law for the derived second operation
from these core facts. `left_assoc_inverse` and `left_context_iso` derive
inverse-associator and untouched-branch conjugation equations from core/choice
laws, independently of application.

`ArrowApplyLaws` has static application, `app_unit`, `app_precompose`,
`app_postcompose`, and pair-valued `app_ext`, a registered `Proper` field for
pure pair-building followed by application: both the stored arrow's selected
equality and equality of its argument matter. Main compatibility corollaries
`app_pair`, `app_post`, and the curried `app_*_at` forms remain available.
The option and state transformers lift this full contract algebraically.
[ArrowApplyFacts.v](../../../Code/Lib/Arrow/ArrowApplyFacts.v) derives extensional reasoning;
its `app_constant` needs only the fixed-arrow application equation alongside
core laws. The dynamic-pure fact `app_constant_unit` uses application coherence.
`app_pure` derives dynamic pure-function evaluation from the same contract;
state application laws reuse it rather than proving a private copy.
[ArrowMonad.v](../../../Code/Lib/Arrow/ArrowMonad.v) defines operations and laws at every fixed input
`I`, with explicit `Eq1_Arrow HE I`. `bind_arrow_unit` remains a corollary.

[ArrowMorphism.v](../../../Code/Lib/Arrow/ArrowMorphism.v) packages proper operation-preserving maps;
`arrow_morphism_monad` turns one into a monad morphism between the
arrow-derived monads at any fixed input.
[ArrowLawReflection.v](../../../Code/Lib/Arrow/ArrowLawReflection.v) reflects the core, choice, and
application law packages along a faithful arrow morphism into a lawful arrow;
[KleisliArrow.v](../../../Code/Lib/Arrow/KleisliArrow.v) gives the Kleisli arrow of a monad with
its laws. Loop has its own laws; neither
transformer supplies loop lifting. `ArrowT` alone asserts no preservation laws.

`ArrowTLaw` asserts lift properness and preservation of pure, composition,
and first under explicit source/target Arrow and ArrowEq dictionaries.
`ArrowChoiceTLaw` and `ArrowApplyTLaw` are independent Prop classes; the
application equation converts the embedded source arrow with the same lift.
These contracts neither imply transformed-arrow laws nor include morphism
transport. Both transformers export instances from `TransformerLaws.v`.
`arrowT_lift_morphism` explicitly packages the three contracts as an
`ArrowMorphism`; it is not a global instance.
The global `lift_pure_proper` instance derives target pointwise pure `Proper`
from `ArrowTLaw` and source pointwise pure `Proper`, with no source/target
arrow-law premises. Higher-order congruence arguments can use these instances
with explicit dictionaries. The regression tests explicitly register their
source congruence hypotheses for search.

- [ArrowMorphism.v](../../../Code/Lib/Arrow/ArrowMorphism.v) uses an ordinary `ArrowMorphism` record
  with explicit operation and equality dictionaries:
  `ArrowMorphism SA SC SX SE DA DC DX DE map`. `SE` and `DE` select the source
  and destination `ArrowEq`. `morphism_proper` maps source-equivalent arrows
  to destination-equivalent arrows. The five preservation fields,
  `morphism_pure`, `morphism_comp`, `morphism_first`, `morphism_left`, and
  `morphism_app`, use the destination `arrow_eq`. Application preservation
  also maps the embedded arrow in the input.
  Inverse morphisms and option/state lifts reuse this record and the selected
  law dictionaries, not a separate exact-equality contract:
  - `inverse_morphism` requires semantic round trips, properness of the back
    map, and destination core/choice/application laws. Inverse application
    uses `app_ext` to replace equivalent embedded arrows.
  - `option_arrow_morphism` requires destination core/choice laws.
  - `state_arrow_morphism` requires destination core/application laws,
    including the core `pure_proper` field.
  - `state_option_arrow_morphism` requires all three destination law packages.

  `ArrowEq_leibniz` remains an ordinary definition for independent consumers.

[Galois.v](../../../Code/Lib/Galois.v) relates two ordered binary carriers via alpha/gamma,
preorders, and the adjunction. [OrderedMonad.v](../../../Code/Lib/Monad/OrderedMonad.v) concerns unary
monads under a specified preorder containing `eq1`, with monotone bind.
Every lawful monad is ordered by its equivalence; stronger orders need proofs.
An ordered monad stays one with its order flipped (`OrderedMonad_flip`). Its
order pulled back along a monad morphism orders the source
(`OrderedMonad_pullback`); a submonad, the elements satisfying a predicate
closed under `ret` and `bind`, is the case of the inclusion
(`SubMonad`, `OrderedMonad_SubMonad`). An ordered isomorphism
(`OrderedMonadIso`) is a pair of monad morphisms, mutually inverse up to
`eq1`, each preserving and reflecting the order; a monad ordered
isomorphically to an ordered monad is one (`OrderedMonad_of_iso`). Ordered
isomorphisms compose (`OrderedMonadIso_comp`) and lift through `stateT`
(`OrderedMonadIso_stateT`, in `TransformerLaws.v`).

The same file defines monad morphisms. `MonadMorphism` is a record of
properness and `ret` / `bind` preservation over explicit dictionaries;
`MonadMorphism_of_laws` builds one for the finest source equality.
`IsMonadMorphism θ` bundles a map with the structures it is a morphism for,
so that the morphism is found from the map alone. `τ ∘ₘₘ σ` (`mcomp`)
composes two maps, and `IsMonadMorphism_comp` builds its instance from the
two morphism proofs; there is no general instance, since the structures of
`σ`'s target and `τ`'s source cannot be shown to agree. The general triple
over such a map is not here: it is in
[Verification/Generic/Triple.v](../../../Code/Verification/Generic/Triple.v).

[MonadRelation.v](../../../Code/Lib/Monad/MonadRelation.v) states DM4All's monadic relation for any two
monads: a family of relations that holds at `ret` and is preserved by `bind`.
The order of an ordered monad is one. A monadic relation lifts pointwise
through `stateT` and `optionT`. Pass every dictionary explicitly in this file.

[PredMonad.v](../../../Code/Lib/Monad/PredMonad.v) is the predicate monad `Pred A = A -> Prop`
(DM4All's `PredOM`), wrapped in the module `PredM`, with its order `Pred_le`
and the state and state-over-option stacks `PredSt` and `PredStExc`.

[TransformerLaws.v](../../../Code/Lib/Monad/TransformerLaws.v) proves `Eq1`-generic option and
state transformer laws from base `MonadLawsE` assumptions. It names no
concrete computation monad, so specification monads import it without
depending on a computation. Its `ord_optionT` and `bind_optionT_mono`
separately lift an explicit reflexive order and simultaneous bind
monotonicity through `optionT`. `optionT_map` and `stateT_map` lift a map
between monads; `MonadMorphism_optionT` / `_stateT` lift its morphism laws.

[ITreeFacts.v](../../../Code/Lib/ITreeFacts.v) complements ITree's `Leaf` and `any_infinite`:
one-step inversions of `any_infinite` without dependent elimination axioms,
the infinite paths of a `bind` (`any_infinite_bind_l`, `_leaf`, and
`any_infinite_bind_inv`, the last by excluded middle), and `leaf_or_infinite`:
if every event has an answer, every tree has a leaf or an infinite path (by
excluded middle). The base computation's `denote` is built on it.

## Boundaries and tests

Start with `Arrow.v`, then `ArrowApplyFacts.v` and `ArrowMonad.v`, or the
transformer context relevant to the task.

Read [option](Lib/Arrow/OptionArrowT.md) or [state](Lib/Arrow/StateArrowT.md)
contexts after the base contract. Keep explicit dictionaries in recursive
transformer stacks. [Generic tests](Tests.md) check arrow monads;
[concrete tests](Tests.md#concrete-arrow-instance-checks) check carrier instances.
Lib imports no specification carrier.

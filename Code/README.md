# The Rocq development

Mechanization of *A Taxonomy of Predicate Transformer Monads for Specifying
Monadic Programs*. Directories follow the paper; [Checks/PaperClaims.v](Checks/PaperClaims.v)
maps each claim to its Rocq names and checks them when `make check` runs.

## Install

Coq 8.20 with `coq-ext-lib`, `coq-itree`, `coq-itree-extra`,
`coq-hammer-tactics` and `coq-lsp` (exact constraints:
[coq-spec-monad.opam](coq-spec-monad.opam)).
With [opam](https://opam.ocaml.org/doc/Install.html), from this directory:

```sh
opam repo add coq-released https://coq.inria.fr/opam/released
opam install --with-test ./coq-spec-monad.opam
```

This installs the dependencies (including coq-lsp), builds the development,
runs `make check`, and installs it as the `Incorrectness` library.

## Build

```sh
make -j8        # the development (about 45 s on 8 cores)
make check      # assumption audit (Checks/Assumptions.v) and the claims index
```

## Layout

| Directory | Paper | Contents |
|---|---|---|
| [Lib/](Lib) | background | arrows with application and choice, the option/state arrow transformers, arrow morphisms, the monad of an arrow at a fixed input; ordered monads, monad morphisms and their composition (`∘ₘₘ`), monadic relations, monad-transformer laws; facts about the paths of interaction trees (`ITreeFacts.v`) |
| [Relational/](Relational) | infrastructure; `Pred` (§6) | proof infrastructure: relations as arrows, the four SP readings of a relation, the predicate monad `Pred` |
| [WP/](WP) | §2, §3.5 | `WPure` and its stacks; the WP variants AWP, DWLP, DWP, AWLP |
| [SP/](SP) | §3.1–3.4 | `SPost` and why its stateful extension fails; the SP arrows ASP, DSLP, DSP, ASLP; the four SP monads |
| [PTMonadTaxonomy/](PTMonadTaxonomy) | §1, §4, §6 | the taxonomy of predicate transformer (PT) monads: implication, contrapositive and Galois connection on bare transformers, then as monadic relations between the monads (Figure 1) |
| [Verification/](Verification) | §1, §3.5, §4.1, §5 | everything that involves the computation monad `divndNE`, by setting; programs are interaction trees, denoted into it; each setting directory has the same files: `Computation.v`, `Morphisms.v`, `Triples.v`, `TriplesTaxonomy.v`, `DijkstraMonads.v`, `Typings.v`, `InCorrectnessPrinciples.v` (O'Hearn's rules), and examples in `TriplesExamples/` |
| ↳ [Generic/](Verification/Generic) | §5 | what is the same at every setting: the general triple, the Dijkstra construction, triples as typings at any indices |
| ↳ [DivNonDet/](Verification/DivNonDet) | §1, §3.5, §5 | base setting: programs `itree E A` and their outcomes `divndNE`, `denote`; the readings defined once (`dwpPure`, `aspPure`, …) |
| ↳ [DivNonDetSt/](Verification/DivNonDetSt) | §1, §3.5, §4.1, §5 | with state, `stateT S divndNE`, programs `stateT S (itree E)` (`denoteSt`); the lifts (`dwpSt`, …); the diagram; the examples of O'Hearn's *Incorrectness Logic* ([TriplesExamples/IncorrectnessLogic.v](Verification/DivNonDetSt/TriplesExamples/IncorrectnessLogic.v)) |
| ↳ [DivNonDetStExc/](Verification/DivNonDetStExc) | §1, §3.5, §5 | with state and exceptions, `stateT S (optionT divndNE)`, programs `stateT S (optionT (itree E))` (`denoteStExc`); the lifts (`dwpStExc`, …); the diagram; the examples |
| [GaloisConnections/](GaloisConnections) | §6 | the DM4All specification monads and their adjunctions |
| [Tests/](Tests) | — | regression and instance checks |
| [Checks/](Checks) | — | opt-in audits: assumptions and the paper claims |

```mermaid
flowchart RL
  subgraph Verification[Verification/]
    Verification_DivNonDet[DivNonDet]
    Verification_DivNonDetSt[DivNonDetSt]
    Verification_DivNonDetStExc[DivNonDetStExc]
    Verification_Generic[Generic]
  end
  GaloisConnections[GaloisConnections] -->|1| PTMonadTaxonomy[PTMonadTaxonomy]
  PTMonadTaxonomy[PTMonadTaxonomy] -->|21| SP[SP]
  PTMonadTaxonomy[PTMonadTaxonomy] -->|5| WP[WP]
  Relational[Relational] -->|16| Lib[Lib]
  SP[SP] -->|11| Relational[Relational]
  Tests[Tests] -->|2| GaloisConnections[GaloisConnections]
  Verification_DivNonDet -->|9| Verification_Generic
  Verification_DivNonDetSt -->|13| Verification_DivNonDet
  Verification_DivNonDetStExc -->|12| Verification_DivNonDet
  Verification_Generic -->|3| PTMonadTaxonomy[PTMonadTaxonomy]
  WP[WP] -->|4| Lib[Lib]
```

# Natural boundaries for mixed Goldbach series with two contributing zero pairs

This is the Lean 4 companion to Louis P. Slothouber’s paper of the same title.
Read the paper on [Hexagon](https://hexagonmath.org/2612.10550v1) or
[Zenodo](https://doi.org/10.5281/zenodo.25728684).

This branch prepares the proof for Palomar with Lean 4.35.0. The paper cites
[v1.0](https://github.com/lpkralv/mixed-goldbach-natural-boundary/tree/v1.0),
which uses Lean 4.34.0. Start with [MixedBoundary.lean](GoldbachBoundaries/ResidueClass/MixedBoundary.lean).
It contains both theorem statements and the final steps of their proofs.

For a fixed modulus `q ≥ 2` and an invertible residue `b`, the two summands
in the Goldbach series lie in classes 1 and `b` modulo `q`. Under the assumptions
below, the series continues meromorphically to Re(s) > 1 and has a natural
boundary on Re(s) = 1.

## Paper and proof

The table follows the paper’s argument. All declarations are in
`GoldbachBoundaries.ResidueClass`. The phase estimate compares two terms
at the same nonzero sum. The general theorem also needs the density argument
in Section 4 to obtain a natural boundary along the whole line.

| Paper result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1.1, general modulus | `mixedGoldbach_natural_boundary` | [MixedBoundary.lean](GoldbachBoundaries/ResidueClass/MixedBoundary.lean) |
| Classes 1 and 2 modulo 5 | `one_two_mod_five_Goldbach_boundary` | [MixedBoundary.lean](GoldbachBoundaries/ResidueClass/MixedBoundary.lean) |
| Section 2, exponential sum | `smoothedAt_explicit_formula` | [MixedHeat.lean](GoldbachBoundaries/ResidueClass/MixedHeat.lean) |
| Section 2, continuation | `mixedPhi2_continues` | [MixedRemainder.lean](GoldbachBoundaries/ResidueClass/MixedRemainder.lean) |
| Section 2, obstruction to extension | `isNaturalBoundary_mixedPhi2Continuation` | [MixedContinuation.lean](GoldbachBoundaries/ResidueClass/MixedContinuation.lean) |
| Lemma 3.1, relative Gamma phase | `normalized_im_bKer_ratio_le_gap` | [MixedGamma.lean](GoldbachBoundaries/ResidueClass/MixedGamma.lean) |
| Lemma 3.2, noncancellation at high ordinates | `exists_mixedOrientedContribution_add_ne_zero` | [MixedHighClassWeights.lean](GoldbachBoundaries/ResidueClass/MixedHighClassWeights.lean) |
| Section 4, density of nonzero coefficients | `exists_nearby_nonzero_mixed_atom` | [MixedModFiveBoundary.lean](GoldbachBoundaries/ResidueClass/MixedModFiveBoundary.lean) |

## What the proof assumes

The [local pair bound](GoldbachBoundaries/ResidueClass/MixedModFiveBoundary.lean)
is a hypothesis. Every open interval must contain a smaller open interval
where each nonzero sum has at most two contributing unordered pairs of
distinct zero ordinates. A pair counts only when its contribution after
combining the two orders is nonzero.

The other inputs are GRH at the fixed modulus, the zeta and primitive
logarithmic derivative estimates, Littlewood’s zeta gap bound and the
[Landau limit](GoldbachBoundaries/ResidueClass/MixedMoment.lean) at a
supplied prime in class `b`. [Audit.lean](Audit.lean) prints the precise
hypotheses and conclusions.

## Build and check

Install [Elan](https://github.com/leanprover/elan), then run these commands
from the repository root.

```sh
lake exe cache get
lake build GoldbachBoundaries Challenge Solution
bash scripts/check_axioms.sh
```

The optional first command fetches prebuilt dependencies. The project uses
Lean 4.35.0. The [manifest](lake-manifest.json) pins Mathlib and
PrimeNumberTheoremAnd along with their dependencies.

[Challenge.lean](Challenge.lean) states the two problems for comparison.
Its two `sorry` placeholders are intentional. [Solution.lean](Solution.lean)
supplies the continuations from the library. It imports no challenge stubs.
The comparison covers the general theorem and its modulo-five specialization.
The [comparator configuration](comparator.json) leaves `definition_names`
empty so Lean compares the bodies of definitions used in the statements.
The library also uses code from the [class-one development](https://github.com/lpkralv/phase-cone/tree/palomar-v4.35).
The external PrimeNumberTheoremAnd dependency contains unfinished proofs.
The final command runs `lake env lean Audit.lean` and checks every declaration
in the table and both solutions. It rejects missing reports and any axiom outside `propext`,
`Classical.choice` and `Quot.sound`, including `sorryAx`. The analytic assumptions appear as arguments in the
theorem signatures.

## Release

[Version 1.0](https://github.com/lpkralv/mixed-goldbach-natural-boundary/releases/tag/v1.0)
contains the proof and its local imports. The [source manifest](MANIFEST.md)
lists the modules by group and the pinned dependency revisions.

## Use of AI

Louis P. Slothouber initiated the mixed-class investigation, chose the
research direction and designed the independent review and Lean checks.
Anthropic Claude and OpenAI Codex agents derived most of the proof, wrote
the Lean development and manuscript draft, and reviewed the arguments.

## Corrections and licenses

Please report corrections through [GitHub Issues](https://github.com/lpkralv/mixed-goldbach-natural-boundary/issues).
Include the paper result or Lean declaration when possible.

Copyright 2026 Louis P. Slothouber. The Lean code, scripts and build files
use [Apache 2.0](LICENSE). The documentation uses [CC BY 4.0](LICENSE-docs).

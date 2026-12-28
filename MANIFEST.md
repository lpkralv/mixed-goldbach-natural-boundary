# Lean source manifest

The library contains 644 source modules under `GoldbachBoundaries/`.
The root [entry point](GoldbachBoundaries.lean) imports the mixed boundary
module. [Audit.lean](Audit.lean) checks the declarations listed in the
[paper guide](README.md#paper-and-proof).

| Source group | Modules |
| --- | ---: |
| `(top level)` | 11 |
| `Paper2` | 387 |
| `Phi2` | 45 |
| `Phi2HInf` | 45 |
| `PhiR` | 24 |
| `ResidueClass` | 49 |
| `T0HInf` | 2 |
| `TIdentity` | 17 |
| `ThmA` | 64 |

## Dependencies

[Lean 4.35.0](lean-toolchain) and the [Lake manifest](lake-manifest.json)
fix the toolchain and dependency versions. Lake fetches these packages
separately.

| Package | Revision |
| --- | --- |
| [Zeta](https://github.com/smmercuri/zeta) | `4704234df2d97563936adcaf0b89e2f8955389f9` |
| [mathlib](https://github.com/leanprover-community/mathlib4) | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| [PrimeNumberTheoremAnd](https://github.com/smmercuri/PrimeNumberTheoremAnd) | `16a8986210e61636b13d58cec400e8c467441b70` |
| [plausible](https://github.com/leanprover-community/plausible) | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient) | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| [importGraph](https://github.com/leanprover-community/import-graph) | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4) | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| [aesop](https://github.com/leanprover-community/aesop) | `4a174c490d8707121c4a9290800489f105d85e07` |
| [Qq](https://github.com/leanprover-community/quote4) | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| [batteries](https://github.com/leanprover-community/batteries) | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| [PrimeCert](https://github.com/b-mehta/PrimeCert) | `5c55752a2fcdf49b8d67f93484414d5f79231295` |
| [leancert](https://github.com/alerad/leancert.git) | `d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e` |
| [checkdecls](https://github.com/PatrickMassot/checkdecls.git) | `3d425859e73fcfbef85b9638c2a91708ef4a22d4` |
| [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect.git) | `9f3bb53916b9d6fa05b7777389e1844f82b1c9a6` |
| [Cli](https://github.com/leanprover/lean4-cli) | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

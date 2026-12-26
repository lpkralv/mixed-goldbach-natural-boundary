# Lean source manifest

The library contains 642 source modules under `GoldbachBoundaries/`.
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
| `ResidueClass` | 47 |
| `T0HInf` | 2 |
| `TIdentity` | 17 |
| `ThmA` | 64 |

## Dependencies

[Lean 4.34.0](lean-toolchain) and the [Lake manifest](lake-manifest.json)
fix the toolchain and dependency versions. Lake fetches these packages
separately.

| Package | Revision |
| --- | --- |
| [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) | `c39a751132c88b6e8080b74c74023fd95b3d8be0` |
| [mathlib](https://github.com/leanprover-community/mathlib4) | `5ed2965256430c3649e86755f9576b54eca72435` |
| [PrimeCert](https://github.com/b-mehta/PrimeCert) | `916ee9c35a57af128d5089a69172415051e700ca` |
| [leancert](https://github.com/alerad/leancert) | `6320a15be41a27701fabb3b49e73cc187f76f37d` |
| [checkdecls](https://github.com/PatrickMassot/checkdecls) | `3d425859e73fcfbef85b9638c2a91708ef4a22d4` |
| [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) | `468e8f58fb4ad6e6ad672a08da6d0d0531e95a97` |
| [plausible](https://github.com/leanprover-community/plausible) | `118aa17ee84656b8bd727fef7c458ee8c833385c` |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient) | `ddf04cf3949fa556442341e87d47f9f6e6074707` |
| [importGraph](https://github.com/leanprover-community/import-graph) | `e928b72544873815af278d38681b31c0293588e3` |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4) | `106ff4fafc74ef4ac99d81dbf3ab399118f497a5` |
| [aesop](https://github.com/leanprover-community/aesop) | `355695d523e41d0554926416cba2a2b3544fbbc9` |
| [Qq](https://github.com/leanprover-community/quote4) | `6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259` |
| [batteries](https://github.com/leanprover-community/batteries) | `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` |
| [Cli](https://github.com/leanprover/lean4-cli) | `e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204` |

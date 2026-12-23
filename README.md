# Graviterra · Formalizations for six papers

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

This standalone source tree contains independent Lean 4.37.1 projects. The first two digits give the paper. [Browse the project guide](CATALOGUE.md) or [find a declaration](proof-index.csv). The latter lists the exact proof file, its SHA-256 digest and the corresponding report. Material that accompanied earlier comparisons and the separate integer-delay reference are excluded.

| Paper | Projects | Compared declarations |
|---|---:|---:|
| 1 · Scalar exchange | 2 | 9 |
| 2 · Prediction and fractional degree | 2 | 6 |
| 3 · One subspace | 1 | 1 |
| 4 · Independent composition | 65 | 530 |
| 5 · Weighted paths and integer delay | 8 | 71 |
| 6 · Tensor powers and projector moments | 1 | 53 |
| **Total** | **79** | **670** |

## Reading the proofs

Start with [scalar exchange](01-exchange/README.md), [fractional prediction](02-prediction/README.md), [one subspace](03-probe/README.md), [independent composition](04-composition/README.md), [simultaneous expected bounds](05-subsets/README.md) and [tensor moments](06-tensors/README.md). For the new four-probe results see [four exact bounds](04-exact/README.md), [the smooth converse](04-normalization/README.md), [the determinant obstruction](04-quotient/README.md) and [the combined classification](04-conclusion/README.md).

Each project includes its own `Challenge.lean` for the compared statements and `Solution.lean` importing the proof sources. Independent Challenge statements have intentional placeholders. Proof sources have none. The [metadata specification](https://github.com/mathlib-initiative/formalization.yaml) distinguishes human authors and maintainers from the AI tools credited for mathematical work, formalization and writing. Research editions of the manuscripts credit both collaborators.

All 79 local sandboxed Comparator reports record successful comparison and acceptance by Lean's kernel, NanoDa and con-ron. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. Separate leanchecker runs cover 1,712 supporting module instances and 79 Solution roots. A repeated module in two standalone projects counts twice. These runs used retained caches. Read `verification/README.md`, `verification/report.json` and `verification/checker.log` in each project. Paths in the saved machine logs describe the original execution environment. Portable inputs are at the project root.

## Hosted mechanical preflight

This is the repository root. Preserve all numbered folders, the license, the hidden workflow directory, project-local data files and their relative paths. Verify the contents with `sha256sum --quiet -c SHA256SUMS` here. In particular keep 04-exact's 802 compressed files in ordinary Git. Its reader needs gzip.

The [manual workflow](.github/workflows/palomar.yml) has no automatic push trigger or submission step. It pins the [Palomar submission workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/da3848c7ad9afbcc0b500209447885d2578bd38a) at the same revision in both required fields. It requests full mode with the palomar-standard-v1 profile on the exact repository and selected commit. Run it only after authorization, in the repository containing these files, as a responsible author or maintainer confirming that relationship.

The [preflight paths](preflight.csv) identify 58 candidate projects and 21 supporting projects. The labels are for planning only. The support group includes independently checkable parts of the combined proof and enumeration diagnostics. They remain available to reproduce each step. Several independent configurations covering the same proof stages need not be registered separately.

Use one configuration per run. Read the hosted reports before any intake. The [official instructions](https://submit.palomar-registry.org/llms.txt) cover authentication, resource exceptions and review. The largest local comparisons exceeded 15 GiB of peak aggregate memory. The hosted workflow runs its checkers on a different schedule, so local peaks neither predict its exact requirements nor guarantee it will finish. The hosted run, independent review, intake and publication remain separate from this local evidence.

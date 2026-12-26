# Graviterra · Reconstruction proofs

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

## Deterministic games and reconstruction costs · 26 December 2026

The [twelve-note archive](research/reconstruction-games/2026-12-26/README.md) pairs the original research notes with a standalone Lean project. See the [coverage map](research/reconstruction-games/2026-12-26/COVERAGE.md), [theorem guide](research/reconstruction-games/2026-12-26/THEOREMS.md), [two kernel replays](research/reconstruction-games/2026-12-26/evidence/comparison.txt) and [verification instructions](research/reconstruction-games/2026-12-26/VERIFY.md). The [publication plan and seven reading drafts](https://github.com/graviterra/mathematics/tree/main/preprints/reconstruction-games/2026-12-26) organize these results for review. This archive has its own checksums. It adds no Palomar submissions to the inventories below.

## Follow-up research

[When does one observation determine every future experiment?](closure-rigidity/README.md) · 25 December 2026 · [93 locally checked declarations](closure-rigidity/THEOREMS.md) · [Verification evidence](closure-rigidity/verification/README.md)

The follow-up has its own index and checks. The counts, publication links and hosted checks below refer to the original six papers.

## Six-paper series

Hexagon published these [six papers](https://github.com/graviterra/mathematics/tree/main/preprints/reconstruction/2026-12-22) on 23 December 2026. The [source guide](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/SUBMISSIONS.md) pairs the submitted files with the Graviterra research editions.

This repository contains independent Lean 4.37.1 projects. The first two digits give the paper. [Browse the project guide](CATALOGUE.md), [open the hosted results](#hosted-mechanical-preflight) or [find a declaration](proof-index.csv) with its proof file, SHA-256 digest and local report. Material that accompanied earlier comparisons and the separate integer-delay reference are excluded.

| Paper | Hexagon | Projects | Compared declarations |
|---|---|---:|---:|
| 1 · [Scalar exchange](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/exchange.md) | [2612.06666v1](https://hexagonmath.org/2612.06666v1) | 2 | 9 |
| 2 · [Prediction and fractional degree](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/prediction.md) | [2612.06667v1](https://hexagonmath.org/2612.06667v1) | 2 | 6 |
| 3 · [One subspace](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/probe.md) | [2612.06668v1](https://hexagonmath.org/2612.06668v1) | 1 | 1 |
| 4 · [Independent composition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) | [2612.06669v1](https://hexagonmath.org/2612.06669v1) | 65 | 585 |
| 5 · [Weighted paths and integer delay](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md) | [2612.06670v1](https://hexagonmath.org/2612.06670v1) | 8 | 80 |
| 6 · [Tensor powers and projector moments](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/tensors.md) | [2612.06671v1](https://hexagonmath.org/2612.06671v1) | 1 | 53 |
| **Total** | **6 papers** | **79** | **734** |

The [exact integer delay under pairwise exclusions](https://hexagonmath.org/2612.06621v1) is a separate publication. Its [eight comparison targets](https://github.com/graviterra/mathematics/tree/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3) fall outside the counts above.

## Palomar preflight and intake

**Current scope.** The [catalogue](CATALOGUE.md) lists 56 projects for Palomar registration and 23 supporting projects. The four [strict priority and independence proofs](04-strict/README.md) remain available as supporting results for Paper 4.

The repeated-letter [forest proof](05-words/README.md) remains available to reproduce Theorem 17. Its translation from occurrences to multiplicities is supporting evidence. [Theorem 18](05-subsets/README.md) covers arbitrary finite graphs using pair tests restricted to available copies. Its proof includes the total path bound and the price-dependent loaded count bound.

### Formal supplements to Papers 4 and 5

The following 19 additional comparison targets extend the published mathematics. The five positive-length convention lemmas remain in the proof source of 04-positive as supporting material. Its comparison now selects the ten erasure results alone.

- [Erased measurements](04-positive/README.md). For two probes and $k$ strictly exposed profiles, allowing up to $t$ erasures shifts the set of attainable forcing sizes by exactly $kt$. This counts distinct positive words with unrestricted lengths. A tie can serve several profiles.
- [Vertex capacities](05-charges/README.md). With unit edge weights, minimal feasible hit capacities coincide with increasing path vectors and determine the edge orientations. A two-vertex family rules out the corresponding claim for general weights.
- [Odd-cycle placements](05-cycle/README.md). For a given multiset of positive edge weights the comparison proves both extremal delays over cyclic placements. Even on five vertices the ratio between these extrema is unbounded as the multiset varies.

### Earlier revisions

The [composition guide](04-composition/README.md) separates the number of measurements from their cost. It gives the positive exposure hypothesis for spare capacity and distinguishes a tied maximum from a strict win. The [first-win guide](04-early/README.md) explains when a private strict witness is required, how normalization treats mixtures and how affine dimension bounds the number of rivals. Both guides cover every compared statement in their projects. The statements and proofs are unchanged. The two projects have fresh local verification records for the clarified source comments.

The Paper 4 supplements extend the published results. [Additive tests](04-additive/README.md) bound the number of newly indispensable labels by the new primitive count vectors. One integer table attains all these bounds up to any fixed horizon. [Determining panels](04-cyclic/README.md) quantify the cost of missing a strictly positive witness and give sharp bounds for panels that work for every finite competitor limit. The [budget theorem](04-budgets/README.md) now explicitly requires feasible prices and proves attainment. Six related guides state the hypotheses and scope of the comparisons in more detail.

The [four-probe theorem](04-onset/README.md) gives a universal upper bound of fourteen and explicit witnesses for both maxima at the stated budgets. The [facet test](04-facets/README.md) concerns one specified response. The [sharp minimum](04-minimum/README.md) ranges over families with a fixed number of profiles. See also the quantitative supplements on [two-probe scores](04-natural/README.md) and [lattice winners](04-grids/README.md).

The [Paper 4 quotient witness](04-quotient/README.md) realizes the full hypotheses of both determinant estimates on the same integer lattice. It gives a seventeenth comparison target for that project. The original sixteen statements are unchanged.

The [revised Paper 2 statement](02-prediction/Challenge.lean) restricts the prediction rate to arithmetic marks preserving the observations. The [proof](02-prediction/TetraStereo/Gaussian/Extended.lean) establishes that 1 is admissible and the infimum is attained. The [local evidence](02-prediction/verification/README.md) and [proof index](proof-index.csv) refer to the revised statement.

The initial 79 Palomar preflights used [`654c1c689c39da5369dfa3bb295b27db235e8499`](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499). The current guides link to the published papers and make the geometric hypotheses in Paper 4 explicit. To reproduce the initial comparisons, use the [original source tree](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499) and its [checksums](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/SHA256SUMS). The verification records preserve the local checks as they ran.

Hexagon publishes the papers. Palomar assesses each formalization separately. A local comparison checks a named statement against its proof. Hosted preflight runs the registry’s mechanical checks. Intake starts a separate review. Only a public Palomar entry establishes registration for the formalization it identifies.

## Reading the proofs

Start with [scalar exchange](01-exchange/README.md), [fractional prediction](02-prediction/README.md), [one subspace](03-probe/README.md), [independent composition](04-composition/README.md), [simultaneous expected bounds](05-subsets/README.md) and [tensor moments](06-tensors/README.md). For the new four-probe results see [four exact bounds](04-exact/README.md), [the smooth converse](04-normalization/README.md), [the determinant obstruction](04-quotient/README.md) and [the combined classification](04-conclusion/README.md).

Each project includes its own `Challenge.lean` for the compared statements and `Solution.lean` importing the proof sources. Independent Challenge statements have intentional placeholders. Proof sources have none. The [metadata specification](https://github.com/mathlib-initiative/formalization.yaml) distinguishes human authors and maintainers from the AI tools credited for mathematical work, formalization and writing. Research editions of the manuscripts credit both collaborators.

All 79 local sandboxed Comparator reports record successful comparison and acceptance by Lean's kernel, NanoDa and con-ron. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. Separate leanchecker runs cover 1,788 supporting module instances and 79 Solution roots. A repeated module in two standalone projects counts twice. These runs used retained caches. Read `verification/README.md`, `verification/report.json` and `verification/checker.log` in each project. Paths in the saved machine logs describe the original execution environment. Portable inputs are at the project root.

## Hosted mechanical preflight

**The original 79 projects passed the hosted checks for 670 named declarations at the initial revision.** Each report records acceptance by Lean’s default kernel, con-ron and NanoDa. The current [proof index](proof-index.csv) also includes the subsequent rank-four witness. See the [initial hosted report index](hosted-checks.csv) for each project’s public workflow run, exact source revision, declaration count, mechanical result and SHA-256 digest of the report JSON.

**Reviewing long statements.** The workflow flagged 24 `Challenge.lean` files for size. The preferred size is at most 32 KiB and 300 lines. Fourteen files exceeded only the byte threshold (`bytes`), eight exceeded only the line threshold (`lines`) and two exceeded both (`both`). The other 55 have no size warning (`none`). This advice helps reviewers plan their reading. All 24 flagged projects passed the same kernel checks.

### Reproducing a check

This is the repository root. Preserve all numbered folders, the license, the hidden workflow directory, project-local data files and their relative paths. Verify the contents with `sha256sum --quiet -c SHA256SUMS` here. In particular keep 04-exact's 802 compressed files in ordinary Git. Its reader needs gzip.

The [manual workflow](.github/workflows/palomar.yml) has no automatic push trigger or submission step. It pins the [Palomar submission workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/da3848c7ad9afbcc0b500209447885d2578bd38a) at the same revision in both required fields. It requests full mode with the palomar-standard-v1 profile on the exact repository and selected commit. Run it only after authorization, in the repository containing these files, as a responsible author or maintainer confirming that relationship.

The [initial preflight inventory](preflight.csv) retains the original 58 candidate and 21 supporting labels so the existing workflow receipts remain reproducible. Use the [catalogue](CATALOGUE.md) for current roles. The support group includes independently checkable parts of the combined proof and enumeration diagnostics. They remain available to reproduce each step. Several independent configurations covering the same proof stages need not be registered separately.

Use one configuration per run. Read the hosted reports before any intake. The [official instructions](https://submit.palomar-registry.org/llms.txt) cover authentication, resource exceptions and review. The largest local comparisons exceeded 15 GiB of peak aggregate memory. The hosted workflow schedules its checkers differently, so local peak memory can differ from the hosted peak. For the exact run inputs, use the [preflight and intake revision](#palomar-preflight-and-intake).

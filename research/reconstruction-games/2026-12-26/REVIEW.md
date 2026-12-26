# Graviterra · Adversarial checks and resolutions

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra · 26 December 2026 UTC

The [previous audit](Independent-review.md) and the [topic reviews](LITERATURE.md) concern earlier versions. This review compared the current Lean statements to the twelve source notes. It was performed by AI agents, including a separate reviewer who did not write the proofs. The reviewer approved the revised source after the following checks. Kernel evidence is recorded [separately](VERIFY.md).

| Possible failure | How it was tested and resolved |
| --- | --- |
| A game witness satisfies only a subset of GAMES | The simple cyclic cloning construction can miss ordered sign witnesses. [Realizes](lean/TetraStereo/BinaryTheorem.lean) places every requested game guarantee on one table and the same pair of laws. The proof controls every nonconstant direction separately. |
| A scalar budget is mistaken for the entire layer profile | The upper cost can agree for profiles $[1,2]$ and $[2,1]$. [InfinitePoles](lean/TetraStereo/InfinitePoles.lean) transfers the front and remainder to actual copoints. [InfiniteActual](lean/TetraStereo/InfiniteActual.lean) states both the exact profile and the price. [InfiniteSpectrumAll](lean/TetraStereo/InfiniteSpectrumAll.lean) includes the spectrum for the closures themselves. |
| A finite search is supplied with unknown generators | The old finite-generation argument did not compute generators. [Integer elimination](lean/TetraStereo/AsymptoticGenerator.lean), [matrix compilation](lean/TetraStereo/AsymptoticCompiled.lean), [root candidates](lean/TetraStereo/AsymptoticCandidates.lean), [finite integer windows](lean/TetraStereo/AsymptoticWindowFit.lean) and [effective search](lean/TetraStereo/AsymptoticEffective.lean) remove both missing inputs. |
| The placement obstruction applies only to the recursive game | [Sample.placement](lean/TetraStereo/SmallPlacement.lean) handles independent rational stage rewards using a sequence of discounted saddles. Distinct row and column indices follow at the minimum. |
| The mixed-difference estimate is proved only for small $H$ | [ContrastAll](lean/TetraStereo/ContrastAll.lean) also uses $|Δ|≤4H$ outside the small window and covers the zero-window boundary. |
| Hub prices concern an auxiliary integer program only | [HubClosure](lean/TetraStereo/HubClosure.lean) identifies the closure cost for every feasible parameter, then transfers the exact coefficient and the single charged layer. [RowSharp](lean/TetraStereo/RowSharp.lean) proves the separate row-count equality for arbitrary positive $k,h$ at $k$ and $1/k$. |
| Cached modules escape the axiom check | The audit was regenerated from the complete frozen file list. Its 459 imports and its declaration checks are reconciled against the source inventory. The audit itself is the 460th module. |

## Independent small-size checks

The [finite spectral script](verification/spectral_cases.py) fixes the unique empty erasure row last. The unique empty column can be moved either to that same position or to the first position. Each remaining row is a different nonempty subset avoiding that column. Their union must occupy every other column. The script quotients by the stabilizer of the chosen positions and uses exact rational characteristic polynomials. Rational isolating intervals separate the greatest real root from its competitors. For the nonnegative matrices here that root is the spectral radius.

| Size | Orbits | Irreducible | Winner | Unit-diagonal orbits | Irreducible | Winner |
| ---: | ---: | ---: | --- | ---: | ---: | --- |
| 3 | 10 | 5 | Path | 3 | 1 | Path |
| 4 | 140 | 56 | Shorter path and loop | 24 | 6 | Path |
| 5 | 6,379 | 2,393 | Path | 572 | 158 | Path |

The [output](evidence/spectral.tsv) was reproduced byte for byte using SymPy 1.14.0. A separate reviewer checked the reduction for size five and compared direct enumeration at sizes three and four. To repeat the reduced check, run `python3 -B verification/spectral_cases.py | cmp - evidence/spectral.tsv` with Python 3.11 or newer and SymPy 1.14. This calculation is external to Lean.

[JointCases](lean/TetraStereo/JointCases.lean) uses an antichain enumeration and the multiset count formula through horizon four. For each allowed set of delayed vertices exactly one assignment uses no four. The other assignments reach horizon four. Isolated vertices contribute an auxiliary column that never needs splitting. This gives the stated 7,100 tables and 4,152,336 multisets by kernel reduction. The counting theorem does not replay each historical comparison. [ClosureJoint](lean/TetraStereo/ClosureJoint.lean) proves the general result.

The original notes' open questions about stronger results remain separate from their theorems. Examples include the entire interior binary spectrum at a fixed size, a formula for the least denominator and a complete exponent classification after a failed equilibrium test.

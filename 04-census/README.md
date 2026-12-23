# Graviterra · A census of the first nonsmooth indices

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Independent statements](Challenge.lean) · [Metadata](formalization.yaml) · [Comparator](verification/report.json) · [Independent replay](verification/checker.log)

Paper 4, Appendix D enumerates simple tops at indices two through six. This project checks the numerical size of that enumeration and counts rows rejected by the price test before testing the anchor cell.

| Quantity | Count |
|---|---:|
| Distinct pairs of index and generator row | 30 |
| Starting rows | 140 |
| Enumerated tops, counted with multiplicity | 1,135,036 |
| Price rejections | 300,292 |
| Entries on the residual list | 1,028 |
| Difference after subtracting price rejections and the residual list | 833,716 |

## Why the last shift need not be enumerated

Fix the first three shifted coordinates \(a,b,c\), and write the fourth as \(d+p l\) with \(p>0\). Put \(v=a+b+c+d\) and \(m=\min(a,b,c)\). When the generator sum is nonzero modulo \(p\), rejection means
\[
30p<v+m+pl \quad\text{and}\quad 30p<v+d+2pl.
\]
Both inequalities prescribe lower bounds on \(l\). Their maximum, together with the ordering constraint, cuts a final interval out of the allowed shifts. If the generator sum is zero modulo \(p\), there are no price rejections.

[The interval proof](TetraStereo/Interval.lean) gives equality with the literal filtered list length for every root of positive index. [The numerical proof](TetraStereo/Total.lean) checks each of the 140 starting rows separately by kernel reduction and sums those proofs. [The input](TetraStereo/Census.lean) uses the same root and residual lists, shifts, layer enumeration and price predicate as the first sieve.

The final difference is an arithmetic count. The companion sieve projects verify obstructions and coverage. This census makes no assertion that the residual entries are distinct or that every entry passes every necessary geometric test.

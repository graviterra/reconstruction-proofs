# Extremal weight placements and unbounded delay ratios on odd cycles

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Three comparison statements](Challenge.lean)

**Even on a pentagon, rearranging the same five edge weights can increase the shortest winning word by an arbitrarily large factor.** The placement matters because each adjacent pair contributes a candidate for the smallest product. We determine how large or small that product can be on every odd cycle.

## Delay

Use one row per vertex and any finite set of probe columns. In a legal real gain table every entry is at most one and each column has at most one positive entry. For each pair of distinct vertices of weight $q$, every multiset of at most $q+1$ probes has nonpositive total gain on at least one of those two rows. Nonedges have weight zero.

A word is a multiset of probes, with nonnegative integer multiplicities. It wins when the total gain on **every** row is strictly positive. The delay is the least size of such a word, minimizing over legal tables as well as words. Each sharp value below combines a legal table on as many probes as vertices giving score one on every row with a lower bound valid for every finite legal table.

## Which placement maximizes delay?

Fix $N=2n+3$ with $n\ge 0$ and positive integers $a_0\le\cdots\le a_{N-1}$. Ties are allowed. A permutation $p$ puts $a_{p(i)}$ on the edge from $i$ to $i+1$ modulo $N$. Write $L=N+\sum_i a_i$. The [fixed-cycle formula](TetraStereo/Replication/Bounds.lean#L611) from Corollary 9 of Paper 5 gives

$$
d(p)=L+\min_i a_{p(i)}a_{p(i+1)}.
$$

The supplement [odd_cycle_rearrangement](TetraStereo/Proof.lean#L343) proves both extrema and gives placements attaining them.

$$
\min_p d(p)=L+a_0a_1,\qquad
\max_p d(p)=L+\min_{0\le r\le n} a_r a_{N-2-r}.
$$

Sorted order attains the minimum because every adjacent pair uses distinct ranks. For the maximum, [alternate the largest and smallest remaining ranks](TetraStereo/Proof.lean#L189), starting with the largest. Rank $r$ for $0\le r\le n$ then has neighbours $N-1-r$ and $N-2-r$. The closing pair of large ranks also meets the displayed lower bound on adjacent products.

To see [why every placement obeys the upper bound](TetraStereo/Proof.lean#L229), fix $r$ and suppose every adjacent product exceeds $a_r a_{N-2-r}$. Every neighbour of the bottom $r+1$ ranks must lie among the top $r+1$. Taking the predecessor maps the bottom set injectively onto the top set, so the successor of each top rank lies in the bottom set. Moving forward twice therefore preserves the bottom set. On an odd cycle $n+2$ such moves advance by one position modulo $N$. This puts the successor of a bottom rank in both disjoint sets, a contradiction.

## An unbounded ratio on five vertices

[unbounded_pentagon_ratio](TetraStereo/Proof.lean#L412) gives, for every natural number $R$, a positive integer $m$ with the following two exact delays. Each row of the table uses two copies of $m$ and three copies of $m^2$.

| Cyclic placement | Smallest adjacent product | Strict delay |
|---|---:|---:|
| $m,m,m^2,m^2,m^2$ | $m^2$ | $5+2m+4m^2$ |
| $m^2,m,m^2,m,m^2$ | $m^3$ | $5+2m+3m^2+m^3$ |

Take $m=11R+1$. The first delay is at most $11m^2$, and the second exceeds $m^3$. Consequently the second delay exceeds $R$ times the first. The multiset is fixed within each comparison and varies with $R$.

For the original weights $2,3,4,5,6$, the sorted order attains the minimum delay of $31$. [consecutive_cycle](TetraStereo/Proof.lean#L70) gives the explicit multiplicities $(1,3,14,1,12)$ and proves the universal lower bound. The maximum formula gives $25+\min(2\cdot5,3\cdot4)=35$, attained by $6,2,5,3,4$.

## Sources and verification

Section 5 of [Weighted paths, joint margins and integer delay](https://hexagonmath.org/2612.06670v1) supplies the fixed-cycle result and the calculation of 31. The [05-delay project](../05-delay/README.md) shares its Lean proof of the fixed-cycle result. The extremal placements and ratio theorem are mathematical supplements to that section.

There is a classical graph-theoretic interpretation. For a proposed positive lower bound $T$ on adjacent products, join distinct ranks $i,j$ whenever $a_i a_j\ge T$. Taking logarithms gives a threshold graph. A feasible cyclic placement is a Hamiltonian cycle in it. For the general Hamiltonicity problem see Frank Harary and Uri Peled, [Hamiltonian threshold graphs](https://doi.org/10.1016/0166-218X(87)90050-3), *Discrete Applied Mathematics* 16 (1987), 11–15. The Lean proof uses the direct rank argument above. We make no priority claim for the combinatorial arrangement rule.

[Challenge.lean](Challenge.lean) states the three results independently with intentional placeholders. [Solution.lean](Solution.lean) imports the completed proofs. The [Comparator configuration](comparator.json) selects all three targets. See the [verification record](verification/README.md) and [report](verification/report.json).

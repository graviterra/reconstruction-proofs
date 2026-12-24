# Graviterra · Four-probe attainment at 29 and all budgets from 38

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Comparator configuration](comparator.json) · [Registration scope](../README.md#palomar-preflight-and-intake)

**Fourteen is an upper bound at every budget.** For four probes, both rival counts reach fourteen at budgets 29, 32, 35, 36 and every budget from 38 onward.

## Two ways to count rivals

A test chooses four nonnegative integer counts. Their sum is the cost. For rival $i$, the row $g_i$ gives the root’s score minus that rival’s score on each probe. The root wins strictly on a test $x$ if $g_i \cdot x > 0$ for every rival. Consider tests of cost from 1 through $N$.

Both counts range over finite families of real gain rows for which **no such test gives the root a strict win**. Each count maximizes the number of rivals, with different conditions on their witnesses.

| Count | Requirement |
|---|---|
| $H(4,N)$ | Every rival is indispensable. Deleting rival $i$ lets the root beat every remaining rival on some affordable test. On this test rival $i$ may tie the root or beat it. |
| $J(4,N)$ | Each rival $i$ must strictly beat the root on an affordable test on which the root strictly beats every other rival. In addition, the root must strictly beat all rivals on a test of cost exactly $N+1$. |

The Lean definitions use suprema of natural numbers, with value zero for an empty set. The second condition implies the first. The parity argument in [`upper_four`](TetraStereo/Onset.lean) bounds the broader count, so for **every** natural budget $N$,

$$
J(4,N) \le H(4,N) \le 14.
$$

## Where equality is attained

For each choice of nonnegative integers $a,b,c$, the construction has budget

$$
N = 29 + 11a + 7b + 3c.
$$

The explicit integer rows satisfy the stricter conditions. For example, at $a=b=c=0$ the root first wins at cost 30 on $(11,7,3,9)$. In general the fourth count increases by $11a+7b+3c$. The coordinate bound in `shifted_floor` even applies to signed integer vectors of positive coordinate sum with all adjusted gains nonnegative. It imposes no upper cost limit.

The possible offsets below 9 are $0,3,6,7$. The offsets $9,10,11$ represent all three residues modulo 3, and further copies of 3 cover every larger offset. Thus the listed budgets describe exactly this family. The argument leaves open whether different constructions attain fourteen at other budgets. In particular it gives no unrestricted lower bound of 29 on the first budget of attainment.

The [formal statement](Challenge.lean) of `rival_maxima` expresses the universal bound together with two `IsGreatest` conclusions. At each listed budget a single table witnesses both maxima. The separate result `third_table` identifies the unshifted digit set with the third smooth configuration (index 2) after permuting coordinates and relabelling the digits.

## Named statements

- [Graviterra.Onset.third_table](TetraStereo/Onset.lean)
- [Graviterra.Onset.offset_spectrum](TetraStereo/Onset.lean)
- [Graviterra.Onset.explicit_exit](TetraStereo/Onset.lean)
- [Graviterra.Onset.shifted_floor](TetraStereo/Onset.lean)
- [Graviterra.Onset.upper_four](TetraStereo/Onset.lean)
- [Graviterra.Onset.four_onset](TetraStereo/Onset.lean)
- [Graviterra.Onset.rival_maxima](TetraStereo/Onset.lean)

See [Challenge](Challenge.lean), the [solution imports](Solution.lean) and [metadata](formalization.yaml).

# Graviterra · Sharp jumps of least generators under budgeted additive tests

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Registration scope](../README.md#palomar-preflight-and-intake)

How many more labels can become indispensable when the test budget increases? For two probes,
raising the budget from 5 to 6 can force at most two new labels. Raising it from 6 to 7 can
force six. One integer table attains both bounds.

## The sharp bound

Let a finite catalogue $C$ have real scores $s(x,i)$ for each label $x$ and each probe in
a finite set $D$. A test uses counts $p_i$ in the nonnegative integers, has cost
$|p|=\sum_i p_i>0$, and reports the maximum over $C$ of $\sum_i p_i s(x,i)$.
A subset of $C$ generates at budget $n$ if it preserves these maxima for every test of
cost at most $n$. Formally, each catalogue score must be matched or exceeded by a score
from the subset, which also treats the empty catalogue.

A **least generator** is a generating subset contained in every generating subset.
It can fail to exist when labels tie. For example, two identical rows with an affordable
test give two disjoint generating singletons. The theorem `least_iff` says that a generating
subset is least exactly when each of its labels wins strictly against all other catalogue
labels on some affordable test.

Fix a horizon $H$ and a positive common multiple $K$ of the integers from $1$ to $H$.
Let $R_n$ be the distinct scaled frequencies $Kp/|p|$ available through budget $n$.
For $0\le a\le b\le H$, suppose least generators $S_a,S_b$ exist at the two endpoints.
Then `layer_bound` gives

$$
S_a\subseteq S_b,\qquad
|S_b\setminus S_a|\le |R_b\setminus R_a|.
$$

A strict win persists when counts are scaled. A newly required label therefore needs
a new direction, and two labels cannot both win strictly in that direction.
A vector first introduces its direction exactly when its entries have gcd one
(`primitive_divides`, `first_iff`). With two probes and cost $n\ge2$, these vectors
are $(k,n-k)$ with $1\le k<n$ coprime to $n$. The bound for one step is thus
$\varphi(n)$, Euler’s totient function.

## Equality and prescribed jumps

Use the catalogue $R_H$ and the quadratic scoring rule

$$
s(x,i)=K^2+2Kx_i-\sum_j x_j^2.
$$

All entries are integers in $[0,2K^2]$. At counts $u\in R_H$ the advantage of row $u$
over row $x$ equals $K\sum_i(u_i-x_i)^2$. Thus each affordable test strictly selects
its own scaled frequency. The single table has least generator $R_n$ at **every**
budget $n\le H$ (`quadratic_gap`, `all_layers_sharp`).

For any $U\subseteq R_b\setminus R_a$, retain just $R_a\cup U$. Every least generator
through $a$ is unchanged, and the least generator at $b$ is the retained catalogue
(`select_jump`). This asserts no existence at intermediate budgets. Taking $K=b!$
and varying just the catalogue realizes **every** integer jump size from zero to
the bound (`jump_iff`). For two probes at step $n\ge2$ this gives the entire range
$0,\ldots,\varphi(n)$ (`two_probe_count`, `two_probe_jump`).

## Connection with Paper 4

The budget theorems in [Layers](TetraStereo/Layers.lean) are a formal supplement.
The equivalence `opening_iff` identifies this least-generator condition with the article’s
five-label example for every budget and subset. In Lean’s numbering the successive least
generators are $\{1,2,3\}$ at cost one, $\{1,2,3,4\}$ at cost two and all five from
cost three onward.

The opening and Sections 1–2 also treat real test families that are nonempty, separate
labels and are closed under addition. Their realizable finite closures are precisely the
convex geometries. The comparison includes observation recovery, the strict winners and
the two-coordinate certificate. The article discusses classical antecedents including
Richter and Rogers, and Kempner and Levit. We make no priority claim.

## Named statements

- [Graviterra.Layers.least_iff](TetraStereo/Layers.lean)
- [Graviterra.Layers.layer_bound](TetraStereo/Layers.lean)
- [Graviterra.Layers.quadratic_gap](TetraStereo/Layers.lean)
- [Graviterra.Layers.all_layers_sharp](TetraStereo/Layers.lean)
- [Graviterra.Layers.select_jump](TetraStereo/Layers.lean)
- [Graviterra.Layers.jump_iff](TetraStereo/Layers.lean)
- [Graviterra.Layers.primitive_divides](TetraStereo/Layers.lean)
- [Graviterra.Layers.first_iff](TetraStereo/Layers.lean)
- [Graviterra.Layers.two_probe_count](TetraStereo/Layers.lean)
- [Graviterra.Layers.two_probe_jump](TetraStereo/Layers.lean)
- [Graviterra.Layers.opening_iff](TetraStereo/Layers.lean)
- [Replication.additive_exp](TetraStereo/Additive.lean)
- [Replication.additive_antiExchange](TetraStereo/Additive.lean)
- [Replication.additive_missing_empty](TetraStereo/Additive.lean)
- [Replication.additive_classification](TetraStereo/Additive.lean)
- [Replication.seen_iff_hull](TetraStereo/Additive.lean)
- [Replication.winner_iff_extreme](TetraStereo/Additive.lean)
- [Replication.reconstruction](TetraStereo/Additive.lean)
- [Replication.winning_generator](TetraStereo/Additive.lean)
- [Graviterra.Opening.opening_witnesses](TetraStereo/Opening.lean)
- [Graviterra.Opening.opening_hidden](TetraStereo/Opening.lean)
- [Graviterra.Opening.generators](TetraStereo/Opening.lean)
- [Graviterra.Opening.forced_three_five](TetraStereo/Opening.lean)

See [Challenge](Challenge.lean), the [solution imports](Solution.lean) and [metadata](formalization.yaml).

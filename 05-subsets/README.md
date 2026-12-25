# Graviterra · A simultaneous order theorem from subset tests

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md) · [Registration scope](../README.md#palomar-preflight-and-intake)

**A pair test may use each letter only as many times as it occurs in the winning word.** These tests already give one distribution on orders meeting all row budgets on every finite weighted graph, including graphs with cycles. This is the simultaneous prefix bound in Section 11, Theorem 18 of Paper 5. It extends the forest result in Section 10, Theorem 17. The [unrestricted test](../05-simultaneous/README.md) allows additional copies.

## Hypotheses

The finite row set $I$ is the vertex set of a graph with symmetric nonnegative integer weights $q_{ik}$ and $q_{ii}=0$. A word on a finite alphabet $J$ has multiplicities $w_j$ in the nonnegative integers. Each real gain $g_{ij}$ is at most one. Each letter has strictly positive gain in at most one row. Write $S_i(v)=\sum_j g_{ij}v_j$.

For distinct rows $i,k$ and every integer subword $0\le v\le w$ of length at most $q_{ik}+1$, at least one of $S_i(v),S_k(v)$ must be nonpositive. This includes pairs of weight zero. Expanding each letter into its available positions makes a subword a subset of positions, with each position used at most once.

## Two deterministic bounds

An order $f$ assigns distinct natural ranks to the rows. For nonnegative integer thresholds $r_i$, its loaded counts satisfy

$$
X_i(f,r)=1+r_i+\sum_{k:f(k)<f(i)}q_{ik}X_k(f,r).
$$

The path count $P_i(f)=X_i(f,0)$ counts increasing paths ending at $i$, including the trivial path, with each path weighted by the product of its edge weights.

**Unpriced bound** ([limited_order_lower](TetraStereo/OnceRoom.lean)). If every row total $S_i(w)$ is strictly positive, there is an order whose total path count is at most the full word length, including any copies that give no row a positive gain.

$$
\exists f,\qquad \sum_i P_i(f)\le \sum_j w_j .
$$

**Priced bound** ([limited_priced_lower](TetraStereo/OncePrice.lean)). Suppose $S_i(w)>r_i$ at every row. For each nonnegative integer price vector $c$ there is an order whose price-weighted loaded count is at most the price-weighted number of positive hits. A hit counts one available copy of a letter with positive gain in that row, regardless of the size of the gain. The order may depend on the prices.

$$
H_i=\sum_{j:g_{ij}>0}w_j,\qquad
\forall c\in\mathbb N^I\;\exists f,\qquad
\sum_i c_i X_i(f,r)\le\sum_i c_i H_i .
$$

## A single distribution for all rows

For [general_win](TetraStereo/General.lean), use the expanded positions as the alphabet, with one copy of each. Retain $S_i(w)>r_i$ at every row. Write $V_i$ for the positions with strictly positive gain at row $i$. Let $M_i$ be the smallest size of a subset of $V_i$ on which the gain strictly exceeds

$$
D_i=r_i-\sum_{k:q_{ik}>0}\sum_{j\in V_k}g_{ij}.
$$

The theorem supplies an attaining subset and proves every smaller subset has gain at most $D_i$. A single finite probability law on orders satisfies $\mathbb E[X_i(f,r)]\le M_i\le |V_i|$ simultaneously for all rows. For every nonnegative integer price vector $c$, some order of positive probability satisfies $\sum_i c_i X_i(f,r)\le\sum_i c_i M_i$. The law is chosen before the prices. The witness order can depend on them.

For the original word with repeated letters, [limited_expected](TetraStereo/General.lean) gives the same minimum on the expanded copies, a finite law with the simultaneous expectation bounds, and $1+r_i\le M_i\le H_i$. Its statement gives the expectation inequalities directly. The explicit positive-probability witness appears in general_win.

## How the proof keeps the capacity restriction

The capacity bound on each column is preserved through the argument. Expanding a word into positions turns every subword into a subset. [Limited](TetraStereo/Limited.lean) proves this reduction, and [OnceRoom](TetraStereo/OnceRoom.lean) checks the induction on residual demands with each position available only once. The order lower bound follows without any extra pair tests.

[OncePrice](TetraStereo/OncePrice.lean) proves that the two successive vertex extensions used to encode prices and demands preserve these bounds. [OncePrefix](TetraStereo/OncePrefix.lean) applies the resulting price tests to the indicator word left by trimming. The separation argument then provides a single distribution. [OncePrune](TetraStereo/OncePrune.lean) deletes irrelevant losses to retain only neighbors in each bill. [OrderSample](TetraStereo/OrderSample.lean) realizes the law in the finite sample space used in the paper and proves the positive-mass price guarantee.

[Independent statements](Challenge.lean) · [Comparator](verification/report.json) · [Kernel replay](verification/checker.log)

The result is existential. It gives no guarantee for a particular prescribed sampling procedure or for fixed edge marginals.

# The forest theorem for words with multiplicity

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md)

[`Graviterra.Delay.forest_word`](TetraStereo/Repeat.lean) states Theorem 17 in the original alphabet, where a probe may occur many times. **One distribution on vertex orders bounds the expected counts at every row simultaneously.** Each bound is the length of a shortest subword that uses only that row's positive hits and overcomes its threshold and losses on neighbors' hits.

## Which words qualify

Let $q$ be a symmetric matrix of nonnegative integer weights with zero diagonal on a finite vertex set. Its positive edges form a forest. Each edge is the only edge crossing some cut. The alphabet is finite, each real gain $g_{ij}$ is at most one, and each probe gives a positive gain to at most one row.

For distinct rows $i,k$, **every multiset** of at most $q_{ik}+1$ probes must give at least one of them a nonpositive total. These tests may use more copies of a probe than appear in the winning word. The [subset theorem](../05-subsets/README.md) treats the weaker test restricted to available copies.

Take a word with nonnegative integer multiplicities $w_j$ satisfying $\sum_j g_{ij}w_j>r_i$ at every row, where each $r_i$ is a nonnegative integer. Write $V_{ij}=w_j$ when $g_{ij}>0$ and zero otherwise. The number of hits and the amount to beat are

$$
N_i=\sum_j V_{ij},\qquad D_i=r_i-\sum_{k:q_{ik}>0}\sum_j g_{ij}V_{kj}.
$$

The theorem gives the minimum $M_i$ of $\sum_j u_j$ over integer subwords $0\le u_j\le V_{ij}$ with $\sum_j g_{ij}u_j>D_i$. It supplies both an attaining subword and the bound on every shorter one.

## Expected counts and prices

An order has distinct natural ranks $f(i)$. On every sample of positive probability the loaded counts satisfy

$$
x_i=1+r_i+\sum_{k:f(k)<f(i)}q_{ki}x_k.
$$

The finite distribution satisfies $\mathbb E[x_i]\le M_i\le N_i$ for every row. For each nonnegative integer price vector $c$, some order of positive probability satisfies $\sum_i c_i x_i\le\sum_i c_i N_i$. The order may depend on $c$. The explicit price bound uses the hit counts $N_i$.

The proof expands each probe into its occurrences. Selecting a set of occurrences and counting by type preserves length and score, and every available subword can be selected this way. This transfers the [forest theorem for positions](../05-forest/README.md) back to the original alphabet. [Kakutani.lean](TetraStereo/Kakutani.lean) retains the MIT license and attribution for the adapted fixed point proof.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

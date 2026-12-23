# Graviterra · Why the price and anchor tests are necessary

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell) · [Registration scope](../README.md#palomar-preflight-and-intake)

The [independent statements](Challenge.lean) derive the two tests used in the four-dimensional simple-top reduction from explicit conditions on weights, primitive anchors and descent on mixtures. The index may be any positive integer. The last-blocked budget is at most 29.

Let the lattice be \(p\mathbb Z^4+\mathbb Za\), let \(Q_i>p\), and let \(A_i=Q-pe_i\). Write \(|x|\) for the coordinate sum. Admissible weights are positive integers with \(w\cdot a\) divisible by \(p\) and \(w\cdot A_i\le29p\) for every anchor.

- Every such top has \(|Q|\le30p\). When \(p\) does not divide \(|a|\), some weight \(w_j\) is at least two. Taking an anchor with index different from \(j\) gives the stronger bound \(|Q|+\min Q_i\le30p\).
- Write \(M=|Q|-p\) and suppose a nonzero lattice point \(y\) satisfies \(0\le s_i=|y|Q_i-My_i<pM\). Then \(|s|=p|y|\), and
  \[
  pM y = \sum_i s_i A_i.
  \]
  A single nonzero coefficient would contradict primitivity of its anchor. With at least two, the mixed descent hypothesis gives \(y\ge Q\).

The conclusion is exactly the possible-top condition in [the sieve](TetraStereo/Sieve.lean). The proof uses explicitly stated geometric inputs in scaled coordinates. No search result is an input to the implication.

[Lean proof](TetraStereo/PriceCell.lean) · [Target metadata](formalization.yaml) · [Proof entry point](Solution.lean)

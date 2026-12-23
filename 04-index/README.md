# Graviterra · A simple-top index bound in arbitrary integral coordinates

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-index) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Independent statements](Challenge.lean) · [Proof index](formalization.yaml) · [Comparator](verification/report.json) · [Kernel replay](verification/checker.log)

Let \(A\) be the integral matrix of independent top-edge deficits. In edge coordinates the lattice is the preimage \(L=A^{-1}\mathbb Z^4\). Let \(P=L\cap[0,1)^4\), let \(H\) consist of those representatives whose coordinate sum is an integer and write \(m=\sum_i q_i-1\).

The [residue equivalence](TetraStereo/ResidueIndex.lean) identifies \(P\) with the quotient \(\mathbb Z^4/A\mathbb Z^4\). Hence \(|P|=|\det A|\). The [change of coordinates](TetraStereo/Bridge.lean) transports the geometric assumptions of the height argument to the normalized supports and empty convex hull of the quotient proof.

The [normalization and final theorem](TetraStereo/Normalize.lean) reduce the original edge matrix by integral row operations. A least sum of absolute coordinates argument leaves the image of the top on a single axis. Primitivity forces that coordinate to be a unit. The determinant and preimage lattice are preserved throughout. We obtain
\[
 |P|\prod_i q_i < 2m^3.
\]
For affordable contacts under the geometric hypotheses, cost coefficients at least one and budget \(N\le29\), this yields
\[
 |P|=|\det A|\le1806,\qquad |H|<m\le N.
\]

The conclusion requires no auxiliary determinant estimate, chosen orientation or assumption that the top is already a basis vector. The bound concerns simple tops with four independent deficits. It does not classify all indices in this range.

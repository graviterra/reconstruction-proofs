# Graviterra · Integral heights in the quotient geometry of a simple top

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-height) · [Registration scope](../README.md#palomar-preflight-and-intake)

Use the negatives of the four primitive directions at a simple top as real coordinates. Let \(L\) be the resulting superlattice of \(\mathbb Z^4\). Let \(P\) list its classes in the half-open unit cube and \(H\) the integral-coordinate-sum classes. Write \(p=|P|,\ h=|H|,\ m=\sum q_i-1,\ t_i=q_i/m,\ e=\sum_i\lfloor2t_i\rfloor\).

The [geometric proof](TetraStereo/Geometry.lean) starts from the four anchor contacts, coordinatewise upper bounds at the top, linear exposures, parity coverage and emptiness in the supporting-half-space description of the hull. It proves descent by finite averaging, then the unit simplex exclusion, \(q_i>1\) and the hypotheses for the [arithmetic proof](TetraStereo/Height.lean). Each cost coefficient is at least one in the budget comparison.

The subgroup \(H\) is cyclic. Each nonzero class has all coordinates positive and their sum is two. Each coordinate displays all \(h\) fractions exactly once. Hermite’s floor identity and reflected support bounds give
\[
e\in\{0,1\},\qquad 2h+1\le(1+e)m.
\]
Consequently \(h<m\), and \(h\le(m-1)/2\) when every \(q_i<m/2\). If the coordinate sums on \(L\) form \((1/b)\mathbb Z\), then \(p=bh\).

Only the final index cap uses the additional determinant inequality \(p\prod q_i<2m^3\). This premise is explicit in `index_cap` and `simple_index`. At budget at most 29 it implies \(p\le1806\). This calculation does not enumerate possible indices or assert the existence of any nonsmooth example.

[Independent statements](Challenge.lean) · [Proof index](formalization.yaml) · [Verification](verification/README.md)

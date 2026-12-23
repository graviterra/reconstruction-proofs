# Graviterra · The simple-top alternative

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Initial preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-conclusion) · [Registration scope](../README.md#palomar-preflight-and-intake)

## Hypotheses common to all three theorems

Let $N$ be a nonnegative integer. Write $D=\{0,q,w_1,\ldots,w_{14}\}\subseteq\mathbb N^4$, where $q$ is the top and the $w_i$ are contacts. For a vector $x$ let $c(x)$ be the sum of its coordinates. For $c(x)>0$ write $r(x)=x/c(x)$. The [geometric condition](Challenge.lean#L85) requires all of the following.

* Every contact has cost between $1$ and $N$ inclusive. The top has cost strictly greater than $N$.
* Reducing the points of $D$ modulo two gives all sixteen coordinate parity patterns, each exactly once.
* The nonnegative lattice points in the real convex hull of $D$ are precisely the points of $D$.
* For every $i$, $r(w_i)$ lies outside the convex hull of $r(q)$ and all $r(w_j)$ with $j\ne i$.

## Conclusions

Call $x\in D$ a neighbor of the top if $x\ne q$ and some real linear functional on four-dimensional space attains its minimum on $D$ exactly at $x$ and $q$. Under the geometric condition, [no_origin](Challenge.lean#L207) says the origin cannot be a neighbor. This holds at every budget, without assuming simplicity.

For [simple_gap](Challenge.lean#L209) and [simple_alternative](Challenge.lean#L212), retain all the geometric hypotheses, assume $N\le29$, and require **exactly four** neighbors. The four displacements $q-x$ must be linearly independent. Put them in the columns of an integral matrix $A$ and write $p=|\det A|$. The gap theorem gives $p=1$ or $7\le p\le1806$. The alternative theorem strengthens this as follows.

* If $p=1$, then $N=29$ and the top costs 30. A coordinate-sum-preserving automorphism of $\mathbb Z^4$ sends $q$ to $(3,7,9,11)$ and the contact set to exactly one of the three tables of Appendix A.
* Otherwise $7\le p\le1806$.

The second branch gives necessary conditions. It supplies no example. The theorem concerns simple tops. The question for arbitrary tops remains open.

## Reading the Lean proof

[Challenge](Challenge.lean) states the result in the original nonnegative count coordinates. It defines the incident columns by exposure, and includes every row of the three tables. [Conclusion](TetraStereo/Conclusion.lean) proves the alternative. No result of an external search is an input.

1. [NoOrigin](TetraStereo/NoOrigin.lean) rules out the origin as the other endpoint of an incident edge. [Incident](TetraStereo/Incident.lean) establishes the supporting orthant. [Adapter](TetraStereo/Adapter.lean) transports the configuration to edge coordinates.
2. [Geometric](TetraStereo/Geometric.lean) uses the [index cap](TetraStereo/Normalize.lean) and rules out indices two through six. [Pivot](TetraStereo/Pivot.lean) and [Transfer](TetraStereo/Transfer.lean) turn the geometry into the input of [Joined](TetraStereo/Joined.lean), including the parity digits.
3. [UnitBasis](TetraStereo/UnitBasis.lean) supplies a lattice basis in the remaining index-one case. [Original](TetraStereo/Original.lean) invokes the smooth classification, including the cost-preserving change of coordinates.

[Three targets](formalization.yaml) · [Solution](Solution.lean) · [Comparator](verification/report.json) · [Independent replay](verification/checker.log)

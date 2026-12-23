# Graviterra · Smooth four-probe tops in the original count lattice

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Initial preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-normalization) · [Registration scope](../README.md#palomar-preflight-and-intake)

The sharp budget for a smooth top with fourteen contacts satisfying the geometric criterion is 29. The proof starts in the original count lattice and derives the ordered coordinates used in the [smooth classification](../04-smooth/README.md).

## Hypotheses

Let $w_1,\ldots,w_{14}$ and the top $q$ be nonnegative integer vectors in four coordinates. Set $D=\{0,q,w_1,\ldots,w_{14}\}$ and $c(x)=\sum_j x_j$. At integer budget $N\ge0$, the predicate `Geometric` requires all of the following.

* Each contact satisfies $0<c(w_i)\le N$, and $c(q)>N$.
* The points of $D$ represent all sixteen coordinate parity patterns.
* The real convex hull of $D$ contains no other lattice points.
* For $r(x)=x/c(x)$, each $r(w_i)$ lies outside the convex hull of $r(q)$ and all $r(w_j)$ with $j\ne i$.

An exposed top edge joins $q$ to a distinct point of $D$ when an additive real functional on the lattice attains its minimum on $D$ exactly at those two points. The additional `SmoothAt` hypothesis supplies a lattice automorphism $E$ in whose coordinates the edges leaving $q$ have precisely the four negative coordinate directions. The proof derives the unit displacements to the four neighboring contacts.

## Classification

The theorem `smooth_classification` gives $N\ge29$. If $N\le29$, then $N=29$ and $c(q)=30$. Permuting the coordinates of $E$ gives an automorphism preserving the coordinate sum on the whole lattice. It sends $q$ to $(3,7,9,11)$ and the contact set to exactly one of three explicit tables. The theorem `all_rows` realizes each table with the identity basis. The companion project proves their inequivalence and constructs score tables.

[Statements](Challenge.lean) · [Proof index](formalization.yaml) · [Verification](verification/README.md)

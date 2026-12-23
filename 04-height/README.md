# Graviterra · Integral heights in the quotient geometry of a simple top

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Initial preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-height) · [Registration scope](../README.md#palomar-preflight-and-intake)

Use the negatives of the four primitive directions at a simple top as real coordinates. Let $L$ be the resulting superlattice of $\mathbb Z^4$. Let $P=L\cap[0,1)^4$ be the finite set of class representatives and $H$ the subset whose coordinate sums are integers. Write $p=|P|$, $h=|H|$, $m=\sum_i q_i-1$, $t_i=q_i/m$ and $e=\sum_i\lfloor2t_i\rfloor$.

## Geometric hypotheses

For a finite contact set $C$ and top $q$, the [geometric proof](TetraStereo/Geometry.lean) assumes the following conditions on $D=C\cup\{0,q\}$.

* The digits lie in $L$ and satisfy $x_i\le q_i$ for every $x\in D$ and every coordinate $i$. All four anchors $q-e_i$ belong to $C$, where $e_i$ are the coordinate unit vectors.
* Every class of $L/2L$ meets $D$. The intersection of all closed half-spaces containing $D$ contains no further point of $L$.
* Each contact has a real linear form that vanishes there and is strictly positive at $q$ and every other contact.

Finite averaging gives descent. The proof deduces that every nonzero representative in $P$ has coordinate sum greater than one, that $q_i>1$ for each $i$, and that the hypotheses of the [arithmetic proof](TetraStereo/Height.lean) hold.

## Height and budget bounds

Under addition modulo $\mathbb Z^4$, the subgroup $H$ is cyclic. Each nonzero representative in $H$ has positive coordinates summing to two. Each coordinate displays all $h$ fractions $0,1/h,\ldots,(h-1)/h$ exactly once. Hermite’s floor identity and reflected support bounds give

$$
e\in\{0,1\},\qquad 2h+1\le(1+e)m.
$$

Consequently $h<m$, and $h\le(m-1)/2$ when every $q_i<m/2$. If the coordinate sums on $L$ form $(1/b)\mathbb Z$ for a positive integer $b$, then $p=bh$.

For the budget comparison, `Affordable` requires real prices $w_i\ge1$ and $w\cdot v\le N$ for every $v\in C$. Then $m\le N$. The theorem `simple_index` adds $N\le29$ and the determinant inequality $p\prod_i q_i<2m^3$ to conclude $p\le1806$. The numerical lemma `index_cap` uses that same inequality together with $q_i>1$ and $\sum_i q_i\le30$. The [companion index project](../04-index/README.md) proves the determinant inequality for the preimage lattice of a nonsingular integral edge matrix.

[Independent statements](Challenge.lean) · [Proof index](formalization.yaml) · [Verification](verification/README.md)

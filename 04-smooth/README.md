# Graviterra · A sharp four-probe threshold and classification for smooth tops

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Initial preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-smooth) · [Registration scope](../README.md#palomar-preflight-and-intake)

In ordered primitive edge coordinates, a smooth configuration satisfying the conditions below requires a budget of at least 29. Exactly three contact sets attain this bound. The [normalization theorem](../04-normalization/README.md) explains how these coordinates arise from the original count lattice.

## Hypotheses

The predicate `Frame` uses an integer budget $N\ge0$, an integral top $q$ with $0<q_1\le q_2\le q_3\le q_4$ and a price vector $w$ with positive integer entries. Let $U$ be a set of fourteen nonnegative integer vectors in four coordinates, and let $D=U\cup\{0,q\}$.

* Every contact $x\in U$ satisfies $x_i\le q_i$ in every coordinate and $0<w\cdot x\le N<w\cdot q$.
* The four anchors $q-e_i$ belong to $U$, where $e_i$ are the coordinate unit vectors.
* The digits in $D$ cover all sixteen parity patterns. Every nonnegative integer vector satisfying all supporting half-space inequalities of $D$ belongs to $D$.
* For each $v\in U$, an additive real form vanishes on $v$ and is strictly positive on $q$ and every other contact.

## Equality and realization

Under $N\le29$, the theorem `sharp` identifies these conditions with $N=29$, $w=(1,1,1,1)$, $q=(3,7,9,11)$ and $U$ equal to exactly one of the three [contact tables](Challenge.lean). For each table the proof verifies primitive contacts, integral exposing forms and the geometric criterion. It constructs nonnegative integer scores with no ties at positive costs through 30 and with $q$ as the first winning count vector.

Every integral linear map preserving coordinate sums on the whole lattice and carrying one of the three digit sets into another is the identity, and the two tables coincide. The classification concerns the lattice configurations. Uniqueness of scores and bounds for nonsmooth tops are outside its scope.

[Statements](Challenge.lean) · [Proof index](formalization.yaml) · [Verification](verification/README.md)

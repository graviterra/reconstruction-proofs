# The three-probe obstruction in two lattice planes

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Assuming WidthThree, H(3,N) ≤ 5 for every budget N. With three probes and additive real scores, H is the supremum of finite rival counts blocking every strict root win on nonnegative integer words of total count 1 through N, with deletion of any rival restoring such a win.

A parity configuration consists of zero, contacts of positive cost at most N and a point of cost above N, all in the nonnegative integer lattice. They represent all parity classes and their convex hull contains no additional lattice points. For each contact a linear form vanishes there and is positive on all other contacts and the higher point. Every point of such a configuration is exposed. In dimension three with six contacts, no nonzero integral linear form takes only values zero and one on this set.

WidthThree asserts that such a form exists for every finite subset of the nonnegative integer lattice in dimension three that contains zero, has every point exposed and has no additional lattice points in its convex hull. This is a hypothesis of the upper bound. The two configuration results are unconditional.

## Why two levels matter

A nonzero integral form taking only the values zero and one puts the points in two consecutive lattice planes. In a six-contact configuration, parity and exposure would force four contacts in one layer. A barycentric reflection forces a parallelogram. A contact in the lower layer then contradicts exposure of its four corners. Applying the assumed width result to the exposed configuration therefore rules it out.

## Compared targets

- Graviterra.Frontier.no_width — No six-contact parity configuration in three dimensions can fit in two consecutive lattice planes.
- Graviterra.Frontier.vertices — Every point in the parity configuration is an exposed vertex.
- Graviterra.Frontier.three_upper — Deduce the upper bound five for H in three probes, assuming the stated lattice-width theorem.

## Scope

Theorem three_upper assumes WidthThree explicitly. The project proves the reduction and does not prove the external theorem. The hypothesis concerns finite sets in the nonnegative orthant containing the origin, all of whose points are exposed and whose convex hull has no additional lattice points. Its full-dimensional case uses Howe’s theorem. Lower-dimensional sets admit a nonzero integral annihilator. The unconditional three-probe result is proved separately in [04-three](../04-three/README.md).

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

The manuscript cites Howe’s lattice-width result as stated in [Treutlein, 3-Dimensional Lattice Polytopes Without Interior Lattice Points](https://arxiv.org/pdf/0809.1787#page=2). WidthThree is a premise of the Lean theorem. No new axiom is added to the environment.

# The three-probe obstruction in two lattice planes

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Local Palomar candidate for [One more copy. How independent tests reveal hidden generators](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/composition/article.pdf). Publication is on hold.

The proof reduces the three-probe upper bound to a classical lattice-width statement. Parity gives four contacts in one layer. A barycentric reflection forces a parallelogram. The remaining lower contact contradicts exposure of its four corners.

## Compared targets

- Graviterra.Frontier.no_width — No six-contact configuration in three dimensions can fit in two consecutive lattice planes.
- Graviterra.Frontier.vertices — Every point in the parity configuration is an exposed vertex.
- Graviterra.Frontier.three_upper — Deduce the upper bound five for H in three probes, assuming the stated lattice-width theorem.

## Scope

Theorem three_upper assumes WidthThree explicitly. The project proves the reduction and does not prove the external theorem. The hypothesis concerns finite sets in the nonnegative orthant containing the origin, all of whose points are exposed and whose convex hull has no additional lattice points. Its full-dimensional case uses Howe’s theorem. Lower-dimensional sets admit a nonzero integral annihilator. The lower bound comes from the parity companion.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

The manuscript cites Howe’s lattice-width result as stated in [Treutlein, 3-Dimensional Lattice Polytopes Without Interior Lattice Points](https://arxiv.org/pdf/0809.1787#page=2). WidthThree is a premise of the Lean theorem. No new axiom is added to the environment.

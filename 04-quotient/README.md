# Graviterra · Quotient lattice contacts and the strict determinant obstruction

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-quotient) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Independent statements](Challenge.lean) · [Proof index](formalization.yaml) · [Comparison](verification/report.json) · [Kernel replay](verification/checker.log)

## Results

For a finite contact set in a discrete subgroup of a real normed vector space, assume the top uniquely maximizes cost and every contact has a normalized exposing form. Assume parity coverage by midpoints and emptiness of the lattice hull except at the displayed digits.

* [Lift](TetraStereo/Lift.lean) gives signed descent by minimizing the distance of an offending lattice point to the convex hull inside an invariant ball. Up to the cost of the top, every weak solution of nonnegative cost is zero, the top, or a positive integer multiple of a contact.
* [Contacts](TetraStereo/Contacts.lean) gives more than the conic statement. Use the intersection of strips on which every normalized exposing form has value in [0,1]. Each nonzero quotient lattice point in its projection has a unique lift. That lift and its complement sum to the top and are both contacts.
* [Width](TetraStereo/Width.lean) proves primitivity and the unit-width characterization on the normalized dual. [Measure](TetraStereo/Measure.lean) shows that all nonzero projected lattice points lie on the boundary and bounds the normalized volume by \(2^{d-1}\).
* [Faces](TetraStereo/Faces.lean) projects the open lower faces of the unit cube. They are disjoint and have equal volume. The resulting lower bound suffices for the [strict determinant estimate](TetraStereo/Determinant.lean). For \(d\ge3\) and independent contacts forming the columns of \(A\), if \(At=q\) with every coefficient positive then
\[
d\,|\det A|\prod_i t_i < 2^{d-1}.
\]
* [Index](TetraStereo/Index.lean) takes four deficit columns in a matrix \(D\), writes \(Dx=q\) and assumes all \(x_i>1\) and all four anchor contacts \(q-D_i\). The determinant lemma gives the factor \(m=\sum x_i-1\). Consequently \(|\det D|\prod x_i<2m^3\).

## Coordinates and scope

The volume calculation takes coordinates in which the projected lattice is the standard integer lattice. The determinant statements use a lattice basis whose first vector is the primitive top. The formal statements specify these coordinates directly. They impose no smoothness hypothesis in the determinant bound. The numerical index exclusions and integral-height arguments are distinct applications.

The challenge files contain intentional statement placeholders. The proof files use Mathlib's Minkowski theorems and contain no proof placeholders.

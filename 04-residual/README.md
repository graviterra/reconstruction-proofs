# Graviterra · Two parity classes suffice at the remaining simple tops

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-residual) · [Registration scope](../README.md#palomar-preflight-and-intake)

The [independent statements](Challenge.lean) give two exclusions for an explicit list of 1,028 scaled four-dimensional tops. Each has one of the indices 2 through 6. In 1,023 cases one absent parity class settles the question. Five cases need a pair of classes. The [certificate checker](TetraStereo/Tables.lean) never assigns all fourteen contacts.

## Coordinates and the conclusion

Scale the edge coordinates by the index \(p\). The lattice is \(p\mathbb Z^4+\mathbb Za\), with second coordinate of \(a\) equal to one. Let \(Q\) be the scaled top, \(|x|=\sum x_i\), and \(M=|Q|-p\). The four anchors are \(A_i=Q-p e_i\). The data in [Offsets](TetraStereo/Offsets.lean) specify the parity of each deficit in the lattice basis consisting of \(a\) in the second position and the other three scaled axes. Zero, the four scaled axes and \(Q\) have fixed slots. The other deficits \(g\) lie in the box \(0\le g_i\le Q_i-p\).

The [combination theorem](TetraStereo/Bridge.lean) uses only two requirements in addition to the slots and coordinate bounds.

1. Each remaining contact \(v=Q-g\) lies outside the cone of the four anchors.
2. Whenever a lattice point \(y\) is a nonnegative rational combination of those anchors and \(v\) using at least two distinct rays, \(x=y-Q\) is nonnegative and dominates the deficit in its parity class. This is the first step of the descent formula.

The theorem proves these conditions impossible on the whole list. The proof uses scaled equations \(d y+p s=n v+|s|Q\), with \(d>0\), \(n\ge0\), \(s\ge0\). The equation is just \(d y=n v+\sum_i s_i A_i\). A coefficient vector on at least two axes is characterized by \(s_i<|s|\) for every \(i\).

## How to check the proof

[Residual](TetraStereo/Residual.lean) combines 21 batches. Each integer in the list stores the four coordinates of \(Q\), the four of \(a\) and the index \(p\), in that order starting with the least significant base-1000 digit. The first two coordinates are exchanged in both vectors when the canonical generator's first coordinate equals one. The checker computes every possible deficit in the queried parity. A packed certificate only proposes a lattice point and rational coefficient. A failed proposal leaves the candidate live. For each live first candidate the checker must close every option in a second slot. Kernel reduction checks all 59,563 candidate occurrences.

The finite proof starts at the stated list. The reduction from an arbitrary simple top, the first-stage coverage and the geometric proof of the descent law have their own scope. No exclusion for higher indices or nonsimple vertices follows from this package.

[Target metadata](formalization.yaml) · [Proof entry point](Solution.lean)

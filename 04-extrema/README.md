# Sharp margins, permanent premises and the cost of certifying a point

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema) · [Registration scope](../README.md#palomar-preflight-and-intake)

This project covers Sections 2–3, 10–11 and 28 of Paper 4.

[Standalone statements](Challenge.lean) · [Proofs](TetraStereo/Proof.lean) · [Verification](verification/README.md) · [Metadata](formalization.yaml)

## The size of a missed win

Let d count coordinates, N be a positive budget and k be the smaller of N and the integer part of d/2. A row lists a rival’s scores relative to the root. Frequencies comprise **all** words of lengths one through N. The best possible margin at a given frequency is the negative of the largest rival score.

The following declarations use the namespace `Graviterra.MissedWin`.

| Compared target | Content |
| --- | --- |
| `attained`, `width_attained` | The continuous maximum A, the prefix maximum B and the maximum row oscillation R are all attained. |
| `sharp` | For any common oscillation bound R, the loss A − B is between zero and Rk(d−k)/(dN). With d ≥ 2 and R > 0, equality requires at least d choose k distinct rival rows. |
| `center` | The proposed continuous witness places k/(dN) everywhere and the remaining mass at one coordinate. It equalizes every designed row. |
| `exactDesign` | The explicit unit-width design uses exactly d choose k rows. It has the stated maxima for every 0 < ε < 1/(N(N+1)), strict blockers throughout the prefix and an integral winning word of length N+1. |
| `saturation` | For any prescribed positive R, scaling gives exact loss, exact width and the same threshold crossing. |

The proof rounds a maximizing vector to counts. Equality forces every fractional remainder to be equal. All subsets of that size must then work as rounding choices, and a single saturated row can serve only one such subset. The explicit design attains the lower count. Distinctness is literal equality of vectors in a finite set.

## Permanent dependencies

| Compared target | Content |
| --- | --- |
| `permanent` | Hidden on every finite word is equivalent to hidden at every real probability vector. The error bound supplies the approximation. |
| `permanentBound` | Every inclusion-minimal permanent premise has at most d rows. Different deletions may have witnesses at different lengths. |
| `permanentSupport` | Every permanent dependency has a subpremise of size at most d. |
| `permanentTight` | The coordinate threshold family has d rows and witnesses every deletion with one letter. |

The proof uses linear independence of the deletion witnesses. The positive and negative parts of a putative dependence would give the same probability vector. For each rival, one representation omits its own witness, making the score strictly negative. This would violate permanence.

## A full-prefix lower example

Three more targets use `Graviterra.PrefixPanel`. Here d is one plus the number of coordinates in I and N = (d−1)L+2, with L ≥ 3. The theorem `ordinary` converts the centered evaluations to ordinary linear scores. The theorem `realizes` checks the maximum of the signed catalogue with zero adjoined. The theorem `prefixSharp` proves that exactly 2d−1 specified words are necessary and sufficient to force zero on any subpanel through length 2N−5. They are already available at N. This is the sharp lower example in Section 3. The universal upper bound and the separate disjoint-pair theorem are outside this comparison.

## Status

The independent challenge includes 13 intentional placeholders. The solution imports the proved module and has none. The linked verification files record the local checks. Michael J Reale directed the work. ChatGPT Astra and Codex agents contributed mathematical arguments, writing and Lean development. The structured metadata identifies the human author and maintainer and separately credits AI contributions.

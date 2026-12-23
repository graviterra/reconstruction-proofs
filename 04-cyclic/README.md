# Cyclic counts and their inverse thresholds

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-cyclic) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Statements](Challenge.lean) · [Proofs](TetraStereo/Cyclic.lean) · [Verification](verification/README.md)

Sections 7 and 8 of the paper use a binomial expression and its inverse. This package verifies the arithmetic of those expressions. Its [34 comparison targets](verification/targets.txt) cover dimensions d ≥ 2 and positive integral profile counts k.

## Counts and inversion

Write d = 2j or d = 2j+1. The definitions use

$$
F_{2j}(p)=\binom{p-j}{j}+\binom{p-j-1}{j-1},
\qquad F_{2j+1}(p)=2\binom{p-j-1}{j}.
$$

Multiplication by p−j converts the even expression into the numerator in the paper. The endpoint F(d,d) = 2 lets one define the threshold for every positive k as the smallest p ≥ d with F(d,p) ≥ k+1. For k=1 this gives d. For k ≥ 2 the first possible value is d+1.

The count equals d+1 at d+1 and increases by at least one per step for p ≥ d. The threshold is nondecreasing, with each increment at most one. For 2 ≤ k ≤ d it is exactly d+1.

## Numerical consequences

* In dimension two, the threshold is k+1. The minimum expression at capacity simplifies to 2k.
* In dimension three, the threshold is the integer part of (k+6)/2.
* In dimension four, twice the count is p(p−3). The threshold lies between ⌊√(2k)⌋+2 and ⌊√(2k)⌋+3 inclusive.
* For d=4 and k=100 the threshold is 16. The expressions k+p₄(k), k+F₄(k+4)−1 and 4k evaluate to **116**, **5,351** and **400** respectively.

For j = ⌊d/2⌋ the theorem spare_order gives

$$
\frac{k^j}{j!}\le k+F_d(k+d)-1\le (1+2^{j+1})k^j.
$$

The inverse estimate threshold_order places t = p_d(k)−d between the constraints k+1 ≤ 2(t+1)ʲ and tʲ ≤ j! k for k ≥ 2.

## Scope

The polyhedral upper bound theorem and the constructions realizing the bounds are outside this package. The numerical identities alone do not prove that a particular score family realizes any count.

The authors used AI assistance in developing and checking the proofs. Verification records local kernel checks.

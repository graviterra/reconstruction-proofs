# Uniform asymptotics of minimal finite premises

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight configuration](comparator.json) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Statements](Challenge.lean) · [Verification](verification/README.md) · [All 25 targets](verification/targets.txt)

A root loses access to a strict win when all its rivals are present. The premise is minimal if deleting any rival restores a strict win on an affordable word. In d probes with word lengths from one to N, H is the largest size of such a premise. J is the supremum of feasible rival counts when each rival also has a private strict win and the root wins strictly at cost N+1. If no system qualifies, the natural-number supremum is zero. This convention does not imply attainment.

The main theorem [Graviterra.Uniform.uniform](TetraStereo/Limit.lean) gives a single dimension threshold for each ε > 0. At every higher dimension d and **every** positive integer budget N, both J/P and H/P differ from 1 by less than ε. The denominator P counts all nonempty probe subsets of size at most N.

## Checked results

* [Parity](TetraStereo/Parity.lean) extracts tight contacts by relaxing a finite system. Their parity sets are distinct and have at most N members. This module reproduces the opening sections of the Graviterra replication geometry development.
* [Finite geometry](TetraStereo/Uniform.lean) proves J ≤ H ≤ P, where P counts nonempty probe subsets of size at most N. It proves J = H whenever N < d. A blocker for an old word can be adjusted on a coordinate unused by that word, preserving a prescribed future win. Choosing a minimal set of these blockers and following the private witnesses preserves the required number of rivals.
* The same module proves that H equals the largest size of an empty set of frequencies in convex position. The formal predicate `Thin` uses unnormalized counts. In any nonnegative real representation of an old word, all positive coefficients must refer to a single designated index. Dividing a word by its length converts this condition to the one for convex combinations of frequencies.
* [Cube](TetraStereo/Cube.lean) gives a lower bound on J(d,N) for d ≥ 2, r ≥ 1 and 2r−1 ≤ min(d,N). Let $B(a,b)=\sum_{j=0}^{\min(a,b)}\binom{a}{j}$. The translated cube contributes the factor $(2^r-1)2^{r-1}$ multiplying the count of remaining binomial layers, with a correction for the zero tail.

$$
J(d,N) \ge (2^r-1)2^{r-1}B(d-2r+1,N-2r+2)-2^{r-1}+1.
$$

In group coordinates a conic representation of an old word has total coefficient mass at most one. A larger mass would force every integral group coordinate above its baseline and cost at least N+1. Unit intervals, integrality and the special zero-tail rule then force a single old corner.
* [Support bands](TetraStereo/Band.lean) proves the deterministic block criterion and a more general common-coordinate test, including the case of one exceptional short support. It gives the top-layer lower bound, H(d,1) = J(d,1) = d for d ≥ 2 and H(d,2) = d(d−1)/2 + 1 for d ≥ 1.

* [Fair blocks](TetraStereo/Random.lean) counts outcomes of independent, uniformly chosen probe subsets. For nonnegative integers L,C with 2L < N, L+C ≤ N and N < d, use 2^(N−L−C) blocks. The band consists of supports of sizes N−L+1 through N. Multiplying its size B(d,N)−B(d,N−L) by the retained fraction gives a lower bound on J(d,N). The proportion lost from the band is at most 2^(−C) + B(d,L) exp(−(N−L)/2^(L+C)), where B counts subsets of size at most L, including the empty set.
* [Binomial layers](TetraStereo/Layers.lean) bounds the layers omitted below the band and controls the cost of losing a fixed number of layers at or near the middle. The proof uses the ratio of consecutive binomial coefficients.
* [Uniformity](TetraStereo/Limit.lean) chooses the parameters for a fixed error. The top layer alone suffices for small budgets. Between that region and the middle, the exponential term dominates a fixed polynomial in d. Near and above the middle, the translated cube and a window of comparable binomial layers suffice. The same file proves the explicit exponential deficit bound for N ≥ d and d ≥ 2.

## The transition at half the dimension

The [profile theorems](TetraStereo/Profile.lean) identify how both J and H grow.

| Regime | Limit for each extremum |
| --- | --- |
| Fixed N > 0 | Asymptotic to dᴺ/N! |
| N/d → a with 0 ≤ a < 1/2 and eventually N > 0 | After division by the binomial coefficient at N, tends to (1−a)/(1−2a) |
| (N−d/2)/√d → s | After division by 2ᵈ, tends to the standard normal CDF at 2s |

In the subcritical regime a telescoping identity reduces the error to a sum of earlier cumulative binomial counts. The central regime uses the characteristic function of a centered binomial. Translating the distributions by the moving threshold lets the proof apply weak convergence to a fixed half-line.

## Scope

The proof of the uniform theorem uses a fixed band for each target error and fair blocks. The manuscript's alternative variable-width estimate with biased blocks lies outside this comparison. The permanent size theorem and finite rounding results are in the companion Graviterra packages on sharp bounds and natural scores.

The authors used AI assistance in developing and checking the proofs. Verification records local kernel checks.

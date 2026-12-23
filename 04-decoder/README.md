# A finite decoder for numerical profiles

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Statements](Challenge.lean) · [Proofs](TetraStereo/Decoder.lean) · [Verification](verification/README.md)

A panel records the largest value of each measured linear score. Competitors may choose up to m profiles anywhere in real coordinate space. The [20 checked theorems](verification/targets.txt) prove the finite hitting-set decoder mentioned in Section 9 of the paper and detailed in Section 1 of the companion decoder note.

## How to read a prefix

Let P be the measured words and H their observed maxima. The feasible region consists of the profiles x satisfying w·x ≤ H(w) on P. Enumerate all subsets of the measured equations w·x = H(w). Keep each unique solution that satisfies every inequality. These points are precisely the vertices V, with |V| ≤ 2^|P|.

For a finite pool U, let Test(U) mean that at most m members of U together attain every measured maximum. Every pool used below consists entirely of feasible points.

1. A matching list exists exactly when Test(V) holds.
2. Assuming existence, form Z from the vertices v for which Test fails on the pool
   $$(V\setminus\{v\})\cup\{v-e_j:j\text{ a coordinate}\}.$$
   These are precisely the numerical profiles present in every matching list and in every matching basis.
3. All matching lists give the same future observations exactly when **|Z| = m or Z = V**. In either case Z gives the entire basis.

Without a cardinality cap, a profile is forced exactly when some measured equality has that profile as its sole feasible solution. For a vertex v this is equivalent to the displayed pool failing to hit all the measured equalities even when its entire membership is available.

## Geometry behind the finite test

The argument works for every finite panel containing all coordinate probes. Positive copy budgets have this property. Starting at a feasible profile, choose a direction preserving its active equalities and weakly improving a chosen future score. If the point is a nontrivial midpoint, one can choose such a direction with some positive coordinate. Moving to the next boundary adds an active equality. Finiteness eventually gives a vertex.

To avoid v, compress each x distinct from v. If x exceeds v in some coordinate, preserve that advantage while moving to a vertex. Otherwise x is below v in some coordinate j. Every word attaining its maximum at x must omit j, so v−eⱼ preserves all these maxima. Finally, adding the words active at any vertex produces a word exposing that vertex uniquely. This detects each missing vertex when there is room for one more profile.

## Formal scope

The predicate Test checks a finite hitting number against m. The formalization uses finite sets because repetitions leave maxima unchanged. The basis consists of profiles that win strictly on at least one word. The predicate Determines compares every ordered pair of matching lists in every direction. For nonempty coordinate types the theorem common_envelope equates this with a single numerical envelope attained by every list.

The proof is an exact reduction over real numbers. It does not provide a numerical implementation or a complexity bound for solving the subsystems.

The authors used AI assistance in developing and checking the proofs. Verification records local kernel checks.

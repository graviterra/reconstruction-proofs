# Stabilization by changes of integral cost

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

For d ≥ 3, H(d,M) attains a maximum over positive budgets M. Both H(d,N) and J(d,N) equal this maximum for every sufficiently large N. In fact, the size of any minimal premise with at least two rivals in that dimension is an eventual lower bound on J(d,N).

A word gives nonnegative integer counts on d probes. Cost is their sum and scores are dot products with real rows. H(d,N) is the supremum of finite rival counts in minimal premises. These block every strict root win at costs 1 through N, but deleting any rival restores such a win. For J(d,N) each rival must strictly beat the root on a word in that range where the root strictly beats all other rivals. The root also needs a strict win at cost N+1.

If no strict win occurs at any cost through M and one occurs by 2M, the first winning layer is finite and nonempty and each of its vectors is primitive. A primitive vector has no prime dividing all its entries. Every positive primitive integral cost vector w is realized by a lattice automorphism sending each nonnegative count vector x to a nonnegative vector with coordinate sum w·x. For d ≥ 3 and a finite nonempty set of primitive words at the same positive cost, one fixed member can be moved to every sufficiently large target cost by such a change. All other members cost more than the target. Every earlier layer lies below it and every later layer above it.

The Lean definition of J requires a private strict win on the deletion witness itself. Section 10 allows a separate outright win. The small gain shift in Section 12 preserves attainable sizes while making each deletion witness strict.

## The change of cost

[Cost.lean](TetraStereo/Cost.lean) realizes each positive primitive cost as column sums of a nonnegative integral linear automorphism of the lattice. Its inverse is integral. [Expose.lean](TetraStereo/Expose.lean) breaks ties on the finite layer and chooses a coprime pairing. [Move.lean](TetraStereo/Move.lean) constructs an automorphism at every sufficiently large target cost. It carries every point of the earlier layers strictly below that cost, and every point of every later layer strictly above it.

[First.lean](TetraStereo/First.lean) relaxes a minimal premise with at least two rivals. It chooses deletion witnesses where the omitted rival ties the root, then shows that the first strict root wins are primitive. [Transport.lean](TetraStereo/Transport.lean) pulls the rows back along the integral inverse. If an inverse count has a negative coordinate, a new homogeneous cut blocks that word and preserves every nonempty image. [Stability.lean](TetraStereo/Stability.lean) takes a maximum over all positive budgets and applies transport there.

The finite parity bound in [Parity.lean](TetraStereo/Parity.lean) and the gain model and cut criterion in [Uniform.lean](TetraStereo/Uniform.lean) are shared with the Graviterra finite-budget packages.

## Verified statements

- [Graviterra.Cost.first](TetraStereo/First.lean#L77)
- [Graviterra.Cost.transport](TetraStereo/Transport.lean#L110)
- [Graviterra.Cost.stabilization](TetraStereo/Stability.lean#L48)
- [Graviterra.Cost.realize](TetraStereo/Cost.lean#L60)
- [Graviterra.Cost.move](TetraStereo/Move.lean#L65)

The proof transports the strict winning words of a relaxed comparison system. A modular perturbation replaces the basis completion in the manuscript. Two probes and the numerical values of the eventual constants are treated separately.

The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification.

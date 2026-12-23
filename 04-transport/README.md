# Stabilization by changes of integral cost

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-transport) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Section 21, stabilization and transport for three or more probes

For every dimension d of at least three there is a positive budget M maximizing H(d,M). For every sufficiently large N, the extrema H(d,N) and J(d,N) both equal that maximum.

[Cost.lean](TetraStereo/Cost.lean) realizes each positive primitive cost as column sums of a nonnegative integral linear automorphism of the lattice. Its inverse is integral. [Expose.lean](TetraStereo/Expose.lean) breaks ties on the finite layer and chooses a coprime pairing. [Move.lean](TetraStereo/Move.lean) constructs an automorphism at every sufficiently large target cost. It carries every point of the earlier layers strictly below that cost, and every point of every later layer strictly above it.

[First.lean](TetraStereo/First.lean) relaxes a minimal premise, retaining its private witnesses and proving that the first strict wins are primitive. [Transport.lean](TetraStereo/Transport.lean) pulls the rows back along the integral inverse. If an inverse count has a negative coordinate, a new homogeneous cut blocks that word and preserves every nonempty image. [Stability.lean](TetraStereo/Stability.lean) takes a maximum over all positive budgets and applies transport there.

The finite parity bound in [Parity.lean](TetraStereo/Parity.lean) and the gain model and cut criterion in [Uniform.lean](TetraStereo/Uniform.lean) are shared with the Graviterra finite-budget packages.

## Verified statements

- [Graviterra.Cost.first](TetraStereo/First.lean#L77)
- [Graviterra.Cost.transport](TetraStereo/Transport.lean#L110)
- [Graviterra.Cost.stabilization](TetraStereo/Stability.lean#L48)
- [Graviterra.Cost.realize](TetraStereo/Cost.lean#L60)
- [Graviterra.Cost.move](TetraStereo/Move.lean#L65)

The proof transports the strict winning words of a relaxed comparison system. A modular perturbation replaces the basis completion in the manuscript. Two probes and the numerical values of the eventual constants are treated separately.

The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification.

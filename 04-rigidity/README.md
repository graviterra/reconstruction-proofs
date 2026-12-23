# Rigidity of the first wins at even budgets

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-rigidity) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Sections 17 and 18, attaining the rank bound and forcing the entire first winning layer

For k + 1 probes and every even budget 2B ≥ 2k with k positive, we construct nonnegative integer profiles with exactly 2^(k + 1) − (k + 1) indispensable rivals and exactly k independent first winning words. Every real additive system respecting the specified contacts and prescribed wins has this same first winning layer.

The signed coordinates consist of a height and k integer entries. Matching parity with zero, a contact or a prescribed win gives an integral midpoint. Each step strictly decreases the sum of the absolute distances to (1,0) unless the point already equals its matched representative. A comparison of two adjacent cube corners rules out any additional predecessor of a prescribed win. The proof then changes coordinates back to physical counts.

## Verified statements

- [Graviterra.Rigidity.rigid](TetraStereo/Rigidity.lean#L209)
- [Graviterra.Rigidity.expose](TetraStereo/Expose.lean#L232)
- [Graviterra.Rigidity.strict_rows](TetraStereo/Expose.lean#L256)
- [Graviterra.Rigidity.count](TetraStereo/Physical.lean#L19)
- [Graviterra.Rigidity.rank](TetraStereo/Physical.lean#L120)
- [Graviterra.Rigidity.physical_rigid](TetraStereo/Physical.lean#L140)
- [Graviterra.Rigidity.sharp](TetraStereo/Physical.lean#L194)

The proof uses explicit integer forms and an integral midpoint descent. It establishes the construction and rigidity directly, without the intermediate cone and auxiliary-cut lemmas in the paper. The rank upper bound belongs to the separate finite-budget geometry proof. The numerical table in Section 19 is outside this comparison.

The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification.

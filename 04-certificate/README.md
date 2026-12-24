# Disjoint pair sums and optimal point certificates

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight configuration](comparator.json) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Statements](Challenge.lean) · [Verification](verification/README.md) · [All 15 targets](verification/targets.txt)

A finite catalogue assigns each measurement word the largest linear score attained by a catalogue point. A panel forces a point when every nonempty finite catalogue realizing its observed heights contains that point. The words here are nonzero vectors of nonnegative integer counts. Assume the panel is nonempty and its heights are realized by a finite catalogue. In dimension d at least two, every forcing panel has at least d+1 entries. Given any forcing panel, at most 2d−1 of its original measurements suffice. Pairing some of these words by addition yields a forcing panel of exactly d+1 entries.

## What the proofs establish

* [Pairing](TetraStereo/Pairing.lean) proves the dimension bounds for minimal positive spanning families. It constructs disjoint pairs whose coefficients may be constrained to agree in a strictly positive representation of every vector. The theorem `compressed` converts these equalities to a partition into pairs and singletons, with one more block than the dimension.
* [Lift](TetraStereo/Lift.lean) selects a tight exposing word and a minimal family of tight words whose restrictions to its kernel positively span the dual of that kernel. The selection uses a finite perturbation argument and separation. The theorem `unpaired` gives the original subpanel bound, and `lower` applies to every forcing panel.
* The theorem `certificates` combines both constructions. It supplies the original subpanel, a partition of its other words into d blocks, the new measurements, linear independence and a positive dependence with the exposing word. It checks the heights on the actual catalogue for the new measurements. The last two targets, `coordinates` and `verify`, check the linear identities and verify a proposed certificate.
* In dimension one, [`oneProbe`](TetraStereo/Lift.lean) gives a different conclusion. For a nonempty panel of nonzero words with heights realized by a finite catalogue, if the whole panel forces a point, a single word from that same panel already forces it. No new measurement or pairing is needed.

The example requiring all 2d−1 original measurements appears in the companion Graviterra package on sharp bounds. The two packages have independent proofs and comparison reports.

## Status

The authors used AI assistance in developing and checking these proofs. The linked verification records local kernel checks of the formal statements.

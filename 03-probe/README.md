# A single half-rank probe on the Gaussian quotient

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 3 on Hexagon](https://hexagonmath.org/2612.06668v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/probe/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/probe.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/03-probe) · [Registration scope](../README.md#palomar-preflight-and-intake)

On the explicit 168-frame quotient a half-rank rational subspace identifies every nonzero rational function of the tensor shear modulo the ordinary constant field. Distinct images are complementary and all specified score cuts remain fixed. The minimax distance is one half. A center attaining it exists at every prescribed rank between zero and one.

[Independent statement](Challenge.lean) · [Proof](TetraStereo/Gaussian/Probe.lean) · [Metadata](formalization.yaml) · [Comparison](verification/README.md)

## Verification boundary

The observation family in the comparison is existential. It contains every displayed score cut, and every member is arithmetic. The proof supplies the rank-closed observed family constructed from the catalogue and frame selectors. Its precise generation and closure properties belong to the supporting Lean development. The comparison alone does not characterize that family or verify every rank and closure assertion in the paper.

[Paper claim map](CLAIMS.md) · [Combined Lean kernel replay](verification/checker.log)

The independent statement `Graviterra.Reconstruction.GaussianData.gaussian_probe` contains a single exercise hole. The separately built solution has no such hole. Local Comparator matched the statements, checked the axiom list and accepted the proof with Lean, NanoDa and con-ron. See the [report](verification/report.json) and the [source hashes](verification/source.sha256).

The comparison uses the ordinary dyadic fraction field. It states radius optimality through intersection ranks and gives a direct complement for distinct images. The generic exponent theorem is covered by the separate graph-code comparison. The universal extension, decoding threshold and finite bounds are supporting Lean declarations.

The [port inventory](verification/modules.csv) maps 260 original modules to named sections of 27 dependency modules. The older evidence column describes the source archive at the time of the manuscript. The current package targets Lean 4.37.1. Support files outside the selected theorem’s dependency cone do not automatically enter the three-kernel comparison.

The build package name `GraviterraExchange` is shared by the three standalone Gaussian projects. Use separate project directories and import the solution in a different Lean process from its challenge.

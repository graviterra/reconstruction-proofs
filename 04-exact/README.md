# Graviterra · Four-probe extrema at budgets 8 through 11

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact) · [Registration scope](../README.md#palomar-preflight-and-intake)

The four upper bounds in §20 of *One more copy* now have Lean proofs with no premise about the outcome of an external search.

| Copies N | Upper bound on H(4,N) | Attained value J(4,N) = H(4,N) |
|---:|---:|---:|
| 8 | 12 | 12 |
| 9 | 13 | 13 |
| 10 | 13 | 13 |
| 11 | 13 | 13 |

[Proof outline](PROOF.md) · [Nine statements](Challenge.lean) · [Proofs](TetraStereo/Final.lean) · [Verification](verification/README.md) · [Comparator report](verification/report.json) · [Metadata](formalization.yaml)

These bounds and the integer witnesses settle the four remaining cells of the four-probe table through eleven copies. The smooth-top classification at 29 is a different question.

## Reproducing the proof

Use the pinned Lean 4.37.1 and Mathlib project from this directory, with gzip on PATH. Keep the Data tree intact, using ordinary Git objects. All 802 compressed streams and 25 indexes are included in the [input hashes](verification/source.sha256). The .bin names in the indexes and generated Lean files are logical names. [Literal.lean](TetraStereo/Literal.lean) appends .gz before invoking gzip to read each stream.

In a clean copy, validate the inputs before compiling. Rebuild the affected proof modules from source if any input changes. Lake may otherwise reuse modules built from different bytes.

The reader assembles little-endian natural numbers from limbs of at most 2,048 bits using addition and a shift. This permits the standard decimal exporter to process the proof without a replacement serializer. The decompressor supplies data. The proof of a valid certificate and its conclusion is checked in Lean. A faulty search or reader cannot establish a false bound merely by returning success.

The [bounded build and standard Comparator](verification/standard.log) and [independent replay](verification/checker.log) covered all 81 local modules and Solution. See [the full report](verification/report.json).

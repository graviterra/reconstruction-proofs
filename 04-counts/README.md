# Graviterra · Counting the ordered smooth tops and the parity certificates

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-counts) · [Registration scope](../README.md#palomar-preflight-and-intake)

There are 973 candidate ordered integer tops in the specified box. A verified list of 1028 certificates covers the explicit residual inputs. Of these 1023 use a single parity and five use a pair of distinct parities.

Counts the smooth search space and the two kinds of residual witnesses in Appendices A and D of Paper 4. Counts describe this proof and do not assert that two slots are necessary for any configuration.

A single-slot certificate uses the same parity twice with an empty continuation. Its first list must be empty to pass. A paired certificate names two different parities and supplies continuations. Each surviving choice in the first list must admit a witness for rejection of every second choice. The test checks the actual witness arithmetic.

[Statement](Challenge.lean) · [Proof](TetraStereo/Tally.lean) · [Verification](verification/report.json)

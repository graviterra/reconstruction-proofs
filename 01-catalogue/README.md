# Four tests for the orbit of the Gaussian shear

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 1 on Hexagon](https://hexagonmath.org/2612.06666v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/exchange/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/exchange.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/01-catalogue) · [Registration scope](../README.md#palomar-preflight-and-intake)

A rational change of coordinates that preserves every observed relation conjugates the shear to an arithmetic candidate precisely when the candidate passes a family of finite error tests. The comparison operators are ordinary multiplications by strictly positive integers. The same countable catalogue works for every candidate.

[Independent statement](Challenge.lean) · [Proof](TetraStereo/Gaussian/Catalogue.lean) · [Claim map](CLAIMS.md) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

## Compared result

`Graviterra.Reconstruction.CatalogueData.gaussian_catalogue` gives the four conditions of Theorem 8 for every additive endomorphism whose graph is arithmetic. Neither invertibility nor preservation of the observations is imposed on the candidate. The test uses every finite set of positive integers, every finite arity and coordinate selections allowing repetitions.

The observed family contains the displayed score cuts and the graphs of all partial frame selectors. The theorem gives a countable subfamily in each arity whose rank closure among arithmetic predicates is exactly the observed family. It proves the positive-integer criterion for **every** countable dense subfamily. The proof constructs the paper's family from its generators. The independent statement does not assert uniqueness of a family specified only by those closure and containment conditions.

The scalar-specific interchange assertion at the end of Theorem 8 belongs to the separate exchange package. This package addresses arbitrary arithmetic candidates.

## Evidence

The independent challenge has a deliberate exercise hole. The solution imports only proved modules. The archived Comparator report records accepted statements, the axiom check, and kernel checks with Lean, NanoDa and con-ron. The separate Lean replay covers all 26 local proof modules. Verify the package with `sha256sum -c SHA256SUMS`.

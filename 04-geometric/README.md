# Graviterra · The determinant gap for simple tops through budget 29

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

In a signed edge lattice satisfying parity, emptiness, upper support and contact exposure, a positive integral cost through budget 29 forces any index at most six to equal one. For a nonsingular integer edge matrix the absolute determinant is one or lies between seven and 1806. The proof includes the coordinate transfers, quotient estimate and enumeration.

The second statement uses the preimage of the integer lattice under an integral edge matrix with positive column sums. Upper support, anchor contacts, parity coverage, empty lattice hull and exposing forms are the geometric inputs. The proof requires no chosen cyclic generator, contact table, determinant estimate, orientation or search outcome. Existence of larger indices and nonsimple tops are separate questions.

[Geometric](TetraStereo/Geometric.lean) joins the determinant bound to [cyclic normalization](TetraStereo/Canonical.lean), [prices and primitive anchors](TetraStereo/PriceLift.lean), [reindexing](TetraStereo/Reindex.lean), [pivot choice](TetraStereo/Pivot.lean), [parity and exposure](TetraStereo/Transfer.lean) and [the finite exclusion](TetraStereo/Joined.lean). The exclusion uses all 1,135,036 candidate tops.

[Independent statements](Challenge.lean) · [Proof index](formalization.yaml) · [Comparison](verification/report.json) · [Kernel replay](verification/checker.log)

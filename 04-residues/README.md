# Graviterra · The thirty generator rows and 140 starting rows

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-residues) · [Registration scope](../README.md#palomar-preflight-and-intake)

The [independent statements](Challenge.lean) classify the cyclic residue inputs needed by the four-dimensional simple-top calculation at indices 2 through 6. For each index \(p\), the generator \(x\) has all coordinates in \([0,p)\). Every nonzero multiple with multiplier less than \(p\) must have sum of least residues strictly greater than \(p\). This is the arithmetic condition imposed by the empty simplex at the top.

[Classes](TetraStereo/Classes.lean) proves that multiplication by a unit modulo \(p\) and coordinate permutation put every admissible generator into the supplied list of 30 distinct rows. It also checks that the list of 140 distinct starts includes every top residue class and the appropriate spare budget for each generator. The lists appear in [Start](TetraStereo/Start.lean).

For a top residue \(r\), the least possible coordinate strictly above \(p\) is \(p+r\) if \(r>0\), and \(2p\) if \(r=0\). Write the resulting vector as \(u\). Each top is \(u+pt\), with \(t\ge0\) and \(|t|\le\lfloor(30p-|u|)/p\rfloor\). The notation \(|\cdot|\) denotes coordinate sum.

[Layers](TetraStereo/Layers.lean) shows that every such top ordered within ties of the generator appears in the exact layer enumeration for its first shift coordinate. Permutations within those ties leave the generator fixed. Cyclicity, geometric normalization and the actual exclusion of these layers are separate arguments.

[Metadata](formalization.yaml) · [Proof entry point](Solution.lean)

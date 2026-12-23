# Independent biased blocks in a band of affordable supports

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[One more copy](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Statements](Challenge.lean) · [Proofs](TetraStereo/Biased.lean) · [Verification](verification/README.md)

This is the variable-width construction of Section 14. For integers L ≥ 1 and 2L < N < d, take any family F of subsets of d probes, each of size between N−L and N inclusive. The theorem `Graviterra.Uniform.Biased.retain` gives a subfamily G and a collection of blocks with three simultaneous guarantees.

* Every retained support intersects every block.
* Every extension S of a retained support with |S| ≤ N meets some block in exactly one probe.
* At least **1 − 26 L² log(d+1)/N** times the original number of supports remain. The bound is informative when the subtracted quantity is less than one.

The proof also gives the sharper estimate

$$
\frac{|F|-|G|}{|F|} \le
e\,\frac{L(L+3)\log(d+1)}{N-L} + q^{N-L} + (d+1)^{-3},
\qquad q=\frac{L}{L+1},
$$

when F is nonempty. The Lean statement uses multiplication by |F| and covers the empty family too.

## Finite experiment

Each draw colours every probe independently and uniformly with L+1 colours. The block consists of all probes assigned colour zero. With p = 1/(L+1), an s-element support is missed with probability qˢ and meets a block exactly once with probability s p qˢ⁻¹ for s ≥ 1. The proof counts colourings and repeats the experiment independently

$$
M=\left\lceil q^{-N}\frac L{N-L}(L+3)\log(d+1)\right\rceil
$$

times. Removing duplicate blocks leaves at most M distinct blocks. The proof charges each support for any missed draw and for each extension that never meets a block exactly once. At most (d+1)ᴸ extensions are affordable. Averaging over the finite experiment yields the common collection of blocks. The result makes no efficiency claim.

## From supports to a minimal premise

The [deterministic criterion](TetraStereo/Band.lean) turns the retained supports into an empty family in convex position. The [finite geometry argument](TetraStereo/Uniform.lean) then produces a minimal premise of at least the same size that admits a strict root win at budget N+1. Writing J(d,N) for the largest such size and B(d,r) for the number of subsets of size at most r, `full_band` proves

$$
J(d,N)\ \ge\ \left(1-\frac{26L^2\log(d+1)}N\right)
\bigl(B(d,N)-B(d,N-L-1)\bigr).
$$

The [17 comparison targets](verification/targets.txt) include the event identities, the prescribed number of draws, the exponential estimate on qᴺ⁻ᴸ, the loss estimates and both selection theorems. The companion Graviterra uniform asymptotics package uses independent fair blocks to prove the asymptotic theorem.

The authors used AI assistance in developing and checking the proofs. Verification records local kernel checks. Publication and registry submission remain on hold.

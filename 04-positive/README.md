# The exact cost of erasures in two-probe reconstruction

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Independent statements](Challenge.lean) · [Erasure proofs](TetraStereo/Resilience.lean) · [Positive lengths](TetraStereo/Proof.lean) · [Metadata](formalization.yaml) · [Comparator targets](comparator.json)

How many extra measurements guarantee reconstruction when any $t$ readings may disappear? **Each erasure costs exactly one extra word per profile.** For $k$ strictly exposed profiles on two probes, let $m$ denote the least number of measurements that force all the profiles with no losses. The least size that tolerates $t$ erasures is

$$
m+kt.
$$

This remains true when a single observation serves several profiles through a tie. Every saving due to shared observations in the original optimum survives erasures. For a single profile the exact minimum is $t+3$.

## What is reconstructed

A profile $x=(x_0,x_1)$ has real entries. A word $w=(a,b)$ has nonnegative integer counts. Its score is $a x_0+b x_1$. We observe the maximum $H(w)$ over a fixed nonempty finite family $A$ of $k$ profiles. A positive panel $E$ is a finite set of words with $a+b>0$. Either coordinate may vanish. A multiple of a word counts as a distinct measurement if it is a different word.

The panel **forces** the family if every finite list of real profiles with these same maxima on $E$ contains each profile in $A$. Competitors may have arbitrarily many additional entries. If all readings disappear, the empty competitor agrees vacuously and forces no profile. The requirement concerns the presence of each true profile. It does not require recovering multiplicities or excluding extra entries.

A panel tolerates $t$ erasures if every subset obtained by deleting at most $t$ words still forces the family. Surviving observations are exact. For the size formula we assume each profile wins strictly over all other indices at some nonzero count word. We allow arbitrary real coordinates, ties at other words and no bound on word length.

## Which panels survive

The direction of $w$ is the proportion $b/(a+b)$. A word is tight for profile $i$ if its score there equals $H(w)$. Each tie counts for every winner. Write $C_i(r,s)$ for the tight words of $i$ in $E$ outside the directions $r,s$.

The comparison target `resilient_iff` gives the exact test

$$
E\text{ tolerates }t\text{ erasures}
\quad\Longleftrightarrow\quad
|C_i(r,s)|>t\quad\text{for all }i\text{ and all }r,s\in\mathbb R.
$$

The two directions may coincide. It suffices to discard the two directions with the most tight observations for each profile and count what remains. This test only requires correct maximum data on the positive panel. Strict exposure is unnecessary for the test.

After division by word length, a profile becomes an affine function of direction. Three distinct tight directions force the profile. Any competing line touching the middle reading must lie below or on the target line at both outer readings, so the two lines coincide. Conversely, with at most two tight directions one can rotate a line slightly about each tight endpoint. Choose the sign so its value at the other endpoint does not increase. Finitely many strict inequalities leave room for the rotation. Keeping a maximizing witness for each other observation then gives an explicit finite rival omitting the profile. The targets `avoiding_family` and `forces_iff` establish both sides. Erasing every word in $C_i(r,s)$ leaves exactly this obstruction.

## Why the cost is sharp

* **Lower bound.** At the interior tight directions of a given profile, a second winner would have the same affine function by the preceding argument. Strict exposure rules that out. Excluding the two extreme tight directions leaves at least $t+1$ private words for each profile. Remove $t$ of these per profile. The removed sets are disjoint, and each profile loses only its own $t$ tight words. The remaining panel still forces every profile by the exact test. Thus every resilient panel has at least $m+kt$ words. The target `trim` gives the actual subpanel.
* **Attainment.** From a strict winning word $w$, the words $nw+e_j$ still win for all sufficiently large integers $n$. Choosing a coordinate $j$ with positive count on the other probe gives infinitely many distinct directions. Add one fresh strict direction per profile. Even if one of the two discarded directions is the new one, discarding it leaves an old tight direction available in its place. The target `extend_once` proves the gain of one unit of erasure tolerance.
* **All sizes.** Iterating this extension and applying the deletion argument proves `spectrum`. A positive panel of size $n$ tolerating $t$ erasures exists exactly when an ordinary forcing panel of some size $q$ exists with $q+kt=n$. The original panel may include the empty word.
* **Existence.** Three distinct strict directions per profile yield a starting panel with $3k$ measurements. The targets `attainable`, `minimum` and `exact_cost` prove existence at $k(t+3)$, transfer any attained minimum, and establish a single least $m\le 3k$ working at all erasure levels. The target `singleton_minimum` gives the one-profile threshold using $(1,0),(0,1),(1,1)$ at zero erasures.

## Relation to the paper and prior work

The ten targets in [Resilience.lean](TetraStereo/Resilience.lean) form a formal supplement to [*One more copy* on Hexagon](https://hexagonmath.org/2612.06669v1). They extend the forcing question in Sections 5–8 to adversarial erasures. The [companion comparison on ties](../04-ties/README.md) treats the zero-erasure optimization problem. This supplement proves the cost of adding resilience directly.

The five original targets in [Proof.lean](TetraStereo/Proof.lean) handle the positive-length convention on any finite nonempty set of probes. The targets `replace_empty` and `transfer` supply a fresh nonzero word and transport agreement back to the original panel. With genuine maximum data, `ordinary_panels`, `forcing_panels` and `spare_panels` give equivalence at each panel size for list determination at original capacity, forcing against all finite lists and global envelope determination at a fixed competitor bound. The erasure theorem concerns only forcing with two probes. Replacement or extension may increase the largest word length.

Directional maxima are support function measurements. Gardner, Kiderlen and Milanfar study convergence from noisy observations in [*Convergence of algorithms for reconstructing convex bodies and directional measures*](https://arxiv.org/abs/math/0608011). A related question about redundancy of vector families appears in Hare, Jarry-Bolduc, Kerleau and Royer’s [work on positive spanning](https://arxiv.org/abs/2306.06383). Here the constraint is simultaneous inclusion of specified profiles in every finite rival after loss of entire readings. These references provide background. No priority claim is made.

## Verification scope

[Challenge.lean](Challenge.lean) contains the comparison statements with intentional placeholders. [Solution.lean](Solution.lean) imports the completed proofs independently. The [verification directory](verification/) records the comparison of all fifteen targets. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

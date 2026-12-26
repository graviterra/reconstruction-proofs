# What survives independent composition?

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Research dossier · Written proofs under review

## The central observation

Take a target and a list of rivals. For each maximal set of labels that one probe can put strictly below the target, ask which other comparisons are then forced. Against a given rival there are three possibilities. The probe guarantees a gain, guarantees at least a tie, or can leave the target behind. After choosing a unit for the gain and a cap $r$ for the loss, the worst column consists of $1,0,-r$.

Record the positive and negative locations by disjoint zero-one matrices $P,N$. The same matrix
$$G(r)=P-rN$$
now has three readings.

1. **Information.** Its columns encode what a one-probe closure lets an experiment force. The matrix is exact for the worst realization at a fixed target.
2. **Arithmetic.** A nonnegative integer vector $z$ is a list of repetition counts. The shortest guaranteed unit-margin win solves $G(r)z\ge\mathbf1$ with minimum $\mathbf1^Tz$.
3. **Games.** Interpret a positive entry as winning, a negative entry as losing and a zero as repeating the simultaneous move. The matrix of immediate rewards centered at $\theta=r/(1+r)$, with continuation assigned value $\theta$, is $(1-\theta)G(r)$.

The bridge has a reverse direction. Arbitrary finite sign menus can be realized by a closure using private labels. Special designs allow all other labels to be actual rivals. This is why a question about losing one-probe score information leads to a question about algebraic game values.

## The strongest claims to review first

**1. Deterministic absorbing games.** A single live state and rational terminal rewards suffice to realize every real algebraic number. For a value of degree $d$ the proposed exact minimum number of actions on **each** side is

| Degree | Minimum | Minimum number of continuing action pairs |
| --- | ---: | ---: |
| 1 | 1 | 0 |
| 2 | 3 | 1 |
| $d\ge3$ | $d$ | $d-1$ |

The two minima are attained together. At degree at least three there is one fixed pattern for all targets of that degree. The rational rewards carry the arithmetic. A degree-$d$ target admits another construction with $d+1$ actions on each side and every terminal reward arbitrarily close to that target. Within this same window, unique optimal distributions can approximate any prescribed pair independently. Demanding an exact law brings back arithmetic restrictions. Read [SMALL](SMALL.md) `5–8, then [MASKS](MASKS.md) `4–5 and [LAWS](LAWS.md).

**2. A sharp extremum for binary matrices.** Among $d$ by $d$ zero-one matrices with irreducible characteristic polynomial, the largest spectral radius has just one maximizing pattern up to relabeling. Erase a directed path from the all-ones matrix when $d$ is odd. For even $d$, shorten the path by one vertex and erase the remaining vertex's diagonal entry. If all diagonal ones must stay, the full path always wins. The reciprocal of the full-path radius is the smallest possible value of a binary-reward game using the full degree $d\ge3$. Read [SPECTRAL](SPECTRAL.md) and [BINARY](BINARY.md). These are the shortest routes into the research.

**3. Arithmetic at breakdown.** Let $r>0$ now denote the critical loss, and $W(r-\delta)$ the worst integer repetition cost for a unit margin just below breakdown. At a fixed closure, if the threshold is positive and finite, our proposed law is
$$
 W(r-\delta)=c\,\delta^{-h}+O(\delta^{-h+1/d}),\qquad d=[\mathbb Q(r):\mathbb Q].
$$
Every positive algebraic $r$ and every positive integer $h$ occur independently. For $h\ge2$ the coefficients are exactly the positive elements of $\mathbb Q(r)$. For $h=1$ they are its elements greater than $1+r$, together with the endpoint only for rational $r$. The error exponent cannot be improved uniformly even after a feasible triple $(r,h,c)$ has been specified. The coefficient is computable using finitely many linear programs and finite enumeration. Read [ONE](ONE.md) `1, 5–6, [THREE-LIMIT](THREE-LIMIT.md) `1–3, [GAMES](GAMES.md) `1–2, 5–6, then the sharpness arguments of [THREE-LIMIT](THREE-LIMIT.md). Each note uses its own local notation.

## The original reconstruction question

An observation is rigid when all its realizations give the same repeated inferences. A measurement at block length $n$ may be retained while the primitive factorization is forgotten. Asking whether **that new summary** is rigid allows fresh realizations. This distinction accounts for several seemingly incompatible behaviors.

| Question | Proposed answer | Proof |
| --- | --- | --- |
| At what lengths can a rigid experiment give a nonrigid summary? | Any finite subset of lengths above one on finite labels. Any subset on countably many labels. A single target witnesses all failures. | [BLOCKS](BLOCKS.md) |
| Which histories are possible with fixed hidden rivals? | A decomposition test on the newly necessary closed sets, an exact finite formula for the minimum hidden set and examples requiring exponentially many guards. | [CONTRACTIONS](CONTRACTIONS.md) |
| Which targets can remain hidden together after two probes? | Every finite simplicial complex containing the singletons, with one common rival set. Exact first-win times and the minimum integer range are determined in the construction. | [THREE](THREE.md) |
| What is the cost of isolating one rational frequency? | Every rational exponent at least one occurs. For at most as many rivals as support probes, an equilibrium test distinguishes the optimal exponent from a strict power gap. | [TWO](TWO.md) |
| What happens if no finite score cap stops eventual victory? | A deletion depth gives the exact polynomial degree of worst cost, with sharp bounds by layer sizes. | [ONE](ONE.md) `2–4 |

## Reading and verification

[Research comparisons and checks](CHECKS.md) separates prior work, proposed additions and tests. These files form one investigation. They are not separate publication or registration requests. No theorem in this new dossier is represented as Lean-verified. The earlier [Graviterra two-copy article](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/closure-rigidity/2026-12-25/article.pdf) has a separate evidence record.

For a first technical review, the natural order is the short spectral proof, the exact-size game construction, then the arithmetic law. The most consequential audit points are preservation of the entire characteristic polynomial after rational approximation, the integer correction at the last critical layer, and the distinction between equilibrium-forced absorption and absorption under every strategy pair.

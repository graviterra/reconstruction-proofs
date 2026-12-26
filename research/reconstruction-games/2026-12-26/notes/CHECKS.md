# Prior work, checks and remaining risks

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Review record for [the research dossier](README.md)

## Where the claim of novelty should start

**Deterministic games.** [Oliu-Barton and Vigeral, Operations Research Letters 51 (2023), 555–559](https://www.sciencedirect.com/science/article/abs/pii/S0167637723001554) established the deterministic two-action obstruction, an irrational three-action example and attainment of full degree in general rational absorbing games. The joint journal paper goes further than the [solo preprint](https://arxiv.org/pdf/2307.03570). In particular the question of whether *some* rational game attains each degree is settled. The cubic in [BINARY](BINARY.md) is the earlier example after reversing its rows and shifting the terminal rewards. The original example is theirs.

[Asadi and Chatterjee, Theorem 1 and Corollary 1](https://arxiv.org/pdf/2609.11583#page=2) establish realization of **every** real algebraic target at its degree with stochastic transitions. Their [discussion on page 21](https://arxiv.org/pdf/2609.11583#page=21) specifically leaves the deterministic characterization open. A deterministic action pair here selects the next state without a random draw. The players can still randomize independently. A pure action pair can loop forever. Our constructions have strong termination guarantees when either player uses the indicated strategy. Universal termination over all pairs would rule out the desired irrational values.

Cyclic simulation has a precedent in [Chatterjee, Doyen, Gimbert and Henzinger, Randomness for Free](https://lsv.ens-paris-saclay.fr/~doyen/papers/Randomness_for_Free_J.pdf). The broad existence result obtained by cloning is a short synthesis. The strongest game candidates are the **sharp sizes and minimal continuation pattern**, preservation of exact value under tight reward localization, restrictions on exact laws, and the binary extremum. The fixed-size binary problem and the rational-payoff construction with arbitrary rational terminal values are distinct. A fixed finite binary alphabet at fixed size gives only finitely many tables.

**Spectral extremum.** [Yu, Liu, Zhang and Heng](https://www.sciencedirect.com/science/article/abs/pii/S0024379521002780) consider graphs with irreducible characteristic polynomial. Our class includes nonsymmetric matrices and allows diagonal entries. The proposed claim is the extremal spectral radius and its unique parity-dependent erasure pattern. We do not claim discovery of the underlying integer polynomials, the complex-variable criteria or the general Perron theory.

**Critical costs.** The rational pencil in [Asadi and Chatterjee](https://arxiv.org/pdf/2609.11583), [perturbed matrix games](https://www-sop.inria.fr/members/Eitan.Altman/PAPERS/eugene-perturbed-annals2001.pdf), [Shen's parametric integer programming theorem](https://doi.org/10.1137/16M1102458) and [Maksimova's transference theorem](https://arxiv.org/pdf/2405.07051#page=2) are inputs or closely related results. The proposed contribution is the exact deletion procedure and the arithmetic spectrum **with integral counts**, including the joint sharpness of the error estimate. Existence of a real optimal mixture by itself does not give that estimate.

**Closure theory.** The starting points include [the earlier Graviterra paper](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/closure-rigidity/2026-12-25/article.pdf), [Sturmfels and Sullivant on combinatorial secants](https://arxiv.org/abs/math/0506223) and [Gafarov and Salcedo on ordinal dominance](https://brunosalcedo.com/docs/ordinal.pdf). The new questions involve simultaneous realizations, loss of rigidity under regrouping and inverse recognition with fixed hidden rivals. The [frequency note](TWO.md) discusses its separate connections to small integer kernels and the geometry of best-response regions.

Searches ranged over algebraic game values, deterministic transitions, absorbing and recursive games, cyclic simulation, optimal strategy support, maximal-degree binary matrices, graph spectra, perturbation and integer programming, secants, ordinal dominance and simultaneous compatibility. We found no matching proof of the sharp deterministic size theorem or the parity extremum. This is a search result, **not a certificate of priority**. In particular the available excerpts from the joint 2023 paper establish its general conclusions but do not support claiming that every special case of its construction has been compared. Recent preprints and equivalent formulations in other literatures remain a risk.

## Checks run during this investigation

The following are finite checks and mathematical cross-readings. No item in this dossier has a Lean proof or a kernel replay. The numerical and algebraic jobs were conducted as exploratory checks, with their scope recorded here. This bundle contains the written proofs and descriptions of the tests, without a separately maintained test harness.

| Result | What was checked |
| --- | --- |
| [Exact-size construction](SMALL.md) | An independent agent tested 13 real roots across seven irreducible polynomials of degrees 3–6. Complementary columns were rounded on a dyadic grid, then the first column was restored exactly. The characteristic polynomial, mask zeros and signs of both cofactor vectors were checked with rational arithmetic and root isolation. |
| [Binary endpoints](BINARY.md) | After the proved permutation reduction, all 64, 4,096 and 1,048,576 off-diagonal erasure masks at sizes 3, 4 and 5 were scanned. The unique extremal orbit in each was the path. This tests the reduced matrix problem. |
| [Spectral theorem](SPECTRAL.md) | Allowing diagonal zeros, the corresponding search covered 512, 65,536 and 33,554,432 masks before filtering. Irreducibility and real-root isolation gave path, shortened path with loop, path. |
| [Optimal laws](LAWS.md) | Thirty rational instances with one through six nonduplicate coordinates checked the matrix identities, lifted kernels and polynomial assignment. These tests used rational surrogate roots. |
| [Block construction](BLOCKS.md) | 83 address tests involving 4,624 distinct local basis opens across the tested budgets. Included exact zeros, saturated coordinates, budgets above the clipping cap, and mixed probes. Checked incomparability away from the designated cell and all center pairs and tip singletons on the cell. |
| [Hidden rivals](CONTRACTIONS.md) | Enumerated all subsets at every level through the number of vertices for block sizes and counts $(3,2),(3,3),(4,2),(5,2)$. Confirmed the legal traces and the unique missed guard for each maximal obstruction. |
| [Joint delays](THREE.md) | 7,100 small construction cases on one through four targets with scheduled times two through four. Direct enumeration covered 4,152,336 column multisets. |
| [Isolation](TWO.md) | At budget 100 the four-probe example of exponent $3/2$ was checked on 4,598,125 nonempty count vectors. Exactly the 25 intended multiples won, with no ties. |

Separate readers checked the rate proof and leading coefficients, game constructions, block and history claims, and the two extremal proofs. These readers were other AI agents working in this session. This is not external expert review.

## A correction made during review

An initial extension of the bounded-reward argument in [MASKS, §2](MASKS.md) claimed to allow arbitrary square-free padding of the minimal polynomial. For $(t^2-2)(t^2-18)$ at $\alpha=\sqrt2$, the added root $-3\sqrt2$ makes the shifted difference equal to the trace parameter, invalidating a required eigenvector step. The claim now uses the minimal polynomial and permits only distinct rational linear padding there. The localization theorem uses its own construction.

## Important open boundaries

* The binary extremum gives the endpoints at full degree. It does not describe every binary value at fixed size.
* The finite-threshold error theorem is sharp over examples of each allowed triple. The best exponent for a given matrix can be better.
* Logarithmic denominator bit growth does not identify the exact minimum denominator itself.
* The cost gap for failed equilibria in [TWO](TWO.md) does not give a complete exponent classification in that remaining regime.
* The earlier formal archive, published articles and registry reviews cover their own pinned statements. None establishes the new results collected here.

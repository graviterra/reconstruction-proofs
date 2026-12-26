# When regrouping observations destroys predictability

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Research note · Written proofs

A laboratory records the one-probe closure, which tells which alternatives can be ruled out by one observation. Suppose it determines every repeated experiment. Now bundle $n$ probes into a single observation and keep only its closure. Does the new summary again predict repetition? **The answer can fail at any prescribed finite set of block lengths greater than one.** The same target can witness every failure. With countably many labels and probes, literally any set of such lengths is possible.

This concerns loss of the original factorization. The actual experiment remains predictable at every depth if the primitive description is retained.

## 1. Conventions

A normalized closure $C$ on labels $V$ is extensive, monotone, idempotent and fixes the empty set. Its opens are complements of closed sets, a family closed under arbitrary union, containing $\varnothing,V$. A probe assigns real scores to labels. A target $i$ is outside $C(A)$ if some probe gives it strictly more than every member of $A$. Every lower cut of a realizing probe is closed. Binary probes with value one on opens and zero elsewhere realize the closure. On infinite sets we use pointwise strict comparison with each member, without a uniform margin.

Use $d$ types of probes. A budget $b\in\mathbb N_0^d\setminus\{0\}$ permits nonempty words using at most $b_j$ of type $j$. A label's score adds over letters. The same rigidity arguments apply to any word orders preserving weak comparisons in every coordinate and strict comparison if one coordinate is strict and none adverse. Call a closure rigid if **all** its single-type realizations agree on every subsequent budget. We will prove rigidity even for this broader Pareto rule and demonstrate failure already for additive scores.

Write $P_b(C_1,\ldots,C_d)$ for the closure whose opens are unions of intersections of at most $b_j$ opens of each type. A basic open family is a covering family generating the opens by unions. Call its members incomparable if no distinct members are included in one another. On finite sets having such a basis is equivalent to being coatomistic, with the coatoms the complements of basic opens.

**Observation.** For inputs with incomparable bases every realization has exactly $P_b$ as its mixed output. Indeed any strict win requires that each rival lose to the target on some letter. Those strict lower sections are closed. Conversely shrink each open in a witnessing intersection to a basic one containing the target. A probe putting the target above the complement of such a basic open must also place it weakly above every label. Otherwise the nonempty open of labels strictly above the target would be a proper open subset of that basic open. Thus these probes compose for a win. Missing factors can be filled at the target, since each basis covers. This proves the observation, including on countable sets.

For arbitrary normalized closures $P_b$ still gives the fastest possible releases by using binary probes on opens. In one type $P_m(P_n(C))=P_{mn}(C)$ by distributing intersections over unions and grouping the letters. This identity alone does not imply rigidity of $P_n(C)$.

## 2. Complete finite classification

**Theorem.** Let each primitive type have an incomparable basis and use a finite label set. Mark the positive multidegrees $b$ at which the untyped output $P_b$ fails rigidity under fresh realizations. The possible marked sets are exactly the sets satisfying the following conditions.

1. Membership depends only on $(\min(b_j,M))_j$ for some common integer $M\ge2$.
2. No positive corner of $\{0,M\}^d$ is marked.
3. No unit vector is marked.

All unmarked outputs in our construction have incomparable bases. At every marked output **the same target** can either beat an appropriate rival set at cost two or stay hidden against it forever. The set of rivals can depend on the address. If the incomparable-basis hypothesis and primitive rigidity are both dropped and we ask about the canonical $P_b$ operation, drop condition 3.

**Necessity.** At a target, to exclude a rival set from a neighborhood one only needs to exclude each rival once. This gives clipping at $\max(2,|V|)$. At the indicated corners all active coordinates have enough slots to exclude every individually excludable rival simultaneously. Every remaining inference is then witnessed by a single rival who weakly dominates the target on all probes. Such a closure is rigid under the Pareto rule. The one-letter test gives 3.

**Sufficiency, one cell.** Fix a marked clipped address $k$. Call coordinates with $k_j<M$ exact and all others saturated. At least one exact coordinate has positive $k_j$. Set
$$r_j=k_j+1\ \text{on exact coordinates},\qquad r_j=M\ \text{on saturated ones}.$$
Each label carries an $r_j$-element support in type $j$. Take a center $o$ with supports $R_j$ of these sizes. For each tuple $z=(Z_j)_j$ of $k_j$-subsets $Z_j\subseteq R_j$, add a tip $t_z$. Its support in an exact coordinate is $Z_j$ augmented by a private feature specific to $j,z$. In a saturated coordinate its support is $R_j$. There are at least two tips. The center and tips form the core.

In each type adjoin three padding features to the alphabet of ordinary features. Add a filler label for every tuple of supports of the stated sizes that has at least two padding features in some exact coordinate or at least one in some saturated coordinate. A feature defines the basic open of labels carrying it. Ignore empty opens among generators.

For any $b$, a basis of $P_b$ consists of the nonempty sets
$$ U(T)=\{v:T_j\subseteq S_j(v)\text{ for all }j\},
\qquad |T_j|=\min(b_j,r_j), $$
where $S_j(v)$ is the support of $v$. Indeed smaller intersections can be refined at each member by adding features from its supports, and repetition fills excess positions.

Whenever $U(T)$ admits a filler, for **each** additional feature not in $T$ there is a filler extension avoiding it. To see this, choose a qualifying coordinate with enough spare positions given the padding already selected, use its two or one padding features avoiding the forbidden feature, then complete freely. Each type has at least $r_j+3$ available features. Thus $U(T)$ cannot lie in any different basis member indexed by a tuple of the same sizes.

If some $b_j<k_j$, every $T$ has room to qualify in that coordinate, including the one-slot case for a saturated coordinate. Thus the basis is incomparable. Otherwise no core neighborhood admits a filler, since its ordinary features leave at most one free slot per exact coordinate and none elsewhere. If some exact budget exceeds its $k_j$, then $T_j$ has full size there. All core supports in that coordinate are distinct. Every basis member meeting the core is a singleton. Again the basis is incomparable.

The only remaining case is the marked cell. On the core, the basic neighborhoods of $o$ are exactly the pairs $\{o,t_z\}$. Every tip also has an open singleton by its private feature in a positive exact coordinate. Thus the only nontrivial inference on the core is that **all** tips together imply the center. Two distinct pairs intersect in the center.

**Combining cells.** Form the Cartesian product of the label sets, with primitive basic opens all boxes of one feature open per factor in the given type. A basis at any budget consists of products of the local basis sets just analyzed. In each type one synchronizes the lists by repetitions and refines shorter lists at a chosen member. Nonempty boxes in a product of incomparable families are incomparable by projection. If no cells are marked use one label.

At a marked address take the all-center point $o_*$ and rivals $A$ obtained by changing just the marked factor to one of its tips. Every neighborhood of $o_*$ contains some such rival. It contains a smaller open around that rival omitting $o_*$, by using its singleton in that factor. Two neighborhoods suffice to exclude all rivals by intersection. Thus binary probes give first win exactly two.

For the other realization, for every closed $Z$ use the column of scores
$$0\text{ on }Z,\qquad 1\text{ on }C(Z\cup\{o_*\})\setminus Z,\qquad 1+|A|\text{ elsewhere},$$
where $C$ is the block output. This realizes $C$ by its lower cuts. When $o_*\notin Z$, the neighborhood argument supplies a rival outside $C(Z\cup\{o_*\})$. The sum of the target's advantages over $A$ is therefore nonpositive on every column, including columns with $o_*\in Z$. Addition preserves this obstruction forever. The same construction only needs one such column for each complement of a basic open. This finishes the proof.

In particular the powers of one rigid primitive can alternate arbitrarily often between rigid and nonrigid summaries, even when inspected only at iterated doublings. On finite labels the alternating behavior eventually stops.

## 3. Countable inputs remove the eventual restriction

**Theorem.** For finite $d$, any subset of positive multidegrees omitting the unit vectors occurs on countably many labels with countably many probes. There is still a common target and the same two-versus-forever separation.

Use a factor for each marked address, all coordinates exact in that factor, with its own $r_j=k_j+1$. Take tuples of labels equal to the center except at finitely many factors. Here is the care needed for a countable probe alphabet. For each type start with one feature selection across the factors, choosing a center feature everywhere. Close the family under finite substitutions by arbitrary features and the following operation. Given any list of $l\ge1$ selections, at each factor where all selected features are center features extend their distinct set to $\min(l,r_j)$ center features in a fixed order, arranging those features into a list of length $l$ by repetitions. Use the resulting $l$ selections, leaving all exceptional coordinates as they were. Iterate these finitary operations countably often. The resulting family is countable and each selection uses center features almost everywhere.

Use the associated restricted boxes as primitive generators. At any label in a nonempty intersection, fill missing budget letters at that label by finite substitution. Then perform the extension operation, overriding it at the finitely many exceptional factors of the label or original letters by local completions within the label's supports. This gives a refinement through the label with canonical local sizes everywhere. Each refined box contains the center in all but finitely many factors. Its projection onto any one factor is therefore the full local box there. Incomparability at unmarked addresses follows as before. The two local neighborhoods and singleton refinements at a marked factor are available by finite substitutions. The last paragraph of the finite proof needs only a countable basis and finite $A$, so also applies here. ∎

## 4. Context

This develops the [Graviterra two-copy criterion](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/closure-rigidity/2026-12-25/article.pdf) and the [earlier product rule](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/reconstruction/2026-12-22/research/replication-reconstruction/PRODUCT.md). At a fixed target the covering interpretation has a precedent in [combinatorial secants](https://arxiv.org/pdf/math/0506223). The question here concerns fresh realizations of the complete output at each block size. Historical priority has not been established.

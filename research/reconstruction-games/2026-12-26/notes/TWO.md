# The price of isolating one rational frequency

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra · 25 December 2026

**Research note.** Written proofs, with no formal replay or priority claim. This develops [Theorems 7 and 8 of the two-copy article](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/closure-rigidity/2026-12-25/article.pdf). The article gave a sufficient condition for isolation and a linear obstruction. Here the dimension of the support and the number of rivals give many possible growth rates. In fact, **every rational exponent at least one occurs**. An equilibrium test tells exactly when a fixed set of strict rankings attains the dimension bound when the rivals are no more numerous than the support probes.

The simplest surprise is that **two rivals suffice on arbitrarily many probes**. Give the target the middle rank on each, with the two rivals swapping places at least once. Every prescribed positive integer frequency vector on these probes can be isolated through any finite budget. With \(m\) probes the optimal integer score range is of order \(B^{m-1}\). An irredundant cover by all the probes would require at least \(m\) rivals.

## 1. Model and main result

There are finitely many probes and a target \(i\) facing \(q\ge2\) rivals. Each probe has a prescribed strict order on these labels. Let \(x\) be a fixed nonnegative integer word with exactly \(m\ge2\) positive entries. Number the support probes first. Use \(x_S\) for the restriction to the support, and put \(r=\sum x_j\). We assume every probe outside the support places at least one rival above the target. Otherwise a single letter makes isolation impossible.

Take integer scores between 0 and \(H\), preserving all the prescribed strict orders. Write \(g_{aj}=s_i(j)-s_a(j)\). The target wins on a count vector \(w\) precisely when \(gw>0\) entrywise. A table **isolates** \(x\) through \(B\ge r\) if the winning words with \(1\le\sum w_j\le B\) are exactly those on the positive ray of \(x\). Assume \(B\) integral. Let \(H_B\) be the least possible \(H\), or infinity if impossible. The table can change with \(B\). All asymptotic constants may depend on the fixed data. Translating each column independently shows that the maximum column range is the natural cost.

Set
\[
 d=m-1,\qquad k=q-1.
\]
Say that a gap column realizes its order when its entries together with zero have the specified order of target-minus-label scores. The following test is over real matrices on the support alone.

**Equilibrium test.** There are a \(q\times m\) matrix \(G\) realizing each strict order and a vector \(\lambda>0\) with
\[
              Gx_S=0,\qquad \lambda^T G=0.                     \tag{E}
\]
Equivalently the zero-sum matrix has an equilibrium using positive probabilities on every row and column, of value zero, with the column probabilities proportional to \(x_S\). The two equations directly give mutual best responses. The test is independent of the positive counts since scaling columns by positive factors preserves orders and the left null vector. It is an existence test on the original rankings. The matrix in (E) by itself ties at the desired word.

**Theorem A.** For all rankings,
\[
                    H_B=\Omega(B^{\max(1,d/k)}).
\]
When \(2\le q\le m\) we have this dichotomy.

* If (E) holds, then \(H_B=\Theta(B^{d/k})\). The upper bound allows the extra requirement that **every word through \(B\) strictly orders all labels**.
* If (E) fails, then \(H_B=\Omega(B^{(d+1)/k})\), even allowing arbitrary ties on composite words. This includes the possibility of infinite cost.

The second bullet is a gap bound. It leaves the exact exponent for some profiles open. Section 5 gives a separate exact test for linear cost with any number of rivals. Section 6 treats general irredundant supports, including an obstruction from outside probes.

## 2. Why every deletion of one rival matters

Take any isolating table. Put \(\delta_a=g_a x\ge1\) and let \(h_a\in\mathbb R^d\) be the first \(d\) entries of \(g_a/\delta_a\). Write \(L=\lfloor B/(2r)\rfloor\), and let \(R=\lfloor c B\rfloor\), with a fixed sufficiently small \(c>0\), for example \(1/(8rd)\). For all large \(B\), every nonzero integer \(z\) in \([-R,R]^d\) gives two legitimate off-ray words \(Lx\pm(z,0,\ldots,0)\). The last support entry pins the multiple. Hence
\[
           \min_a h_a z\le-L,\qquad \max_a h_a z\ge L .        \tag{1}
\]
In particular \(H\ge L\). Each support column has gaps of both signs by applying (1) to a unit vector, renumbering support probes if necessary.

Delete **any** row \(j\), leaving a matrix \(A\) of \(k\) rows. For each such \(z\), at least one remaining row has absolute value at least \(L\) on \(z\). Therefore the \((R+1)^d\) images of the integer cube \([0,R]^d\) under \(A\) are pairwise separated by at least \(L\) in maximum norm. These images lie in a box of side \(O(HB)\). Packing gives \(B^d\ll H^k\), proving the lower bound.

For \(k\le d\), let \(\sigma_1\ge\cdots\ge\sigma_k\) be the singular values of \(A\), allowing zeros. Rotating into principal axes, the image of the cube fits in a box of side lengths \(O(B\sigma_j)\). Euclidean balls of radius \(L/3\) about its image points are disjoint. Comparing volumes in the enlarged box gives
\[
 B^d\ll\prod_{j=1}^k(1+\sigma_j)
     \ll H^{k-1}(1+\sigma_k).                                  \tag{2}
\]
This estimate holds with the same constants for each deletion. Under the optimal bound \(H=O(B^{d/k})\), every deletion has least singular value \(\gg H\). In particular every winning margin \(\delta_a\) stays bounded since \(\|h_a\|\le\sqrt d H/\delta_a\).

## 3. Why a missing equilibrium costs a power of the budget

Assume \(k\le d\). We show that
\[
                  B^{d+1}/H^k\ \text{ sufficiently large}       \tag{3}
\]
forces (E). Set \(s=B^d/H^k\). By Section 2, \(H\gg B\). Thus \(Hs\) is large under (3), and (2) gives a least singular value \(\gg Hs\) for every deletion. In particular the distance from any one retained row to the linear span of the other retained rows is \(\gg Hs\), by applying the singular value bound to a combination with that row's coefficient equal to one.

Let \(p=\sum\mu_a h_a\) be the nearest point of their convex hull to zero, with \(\mu_a\ge0\) and \(\sum\mu_a=1\). We claim
\[
                             \|p\|\ll H/B.                      \tag{4}
\]
If \(p\ne0\), every \(h_a\) has inner product at least \(\|p\|\) with \(p/\|p\|\), by differentiation along a segment in the hull. Round \((R/2)p/\|p\|\) to the nearest integer vector. This changes each inner product by \(O(H)\). Equation (1) proves (4).

Choose \(j\) with \(\mu_j\ge1/q\). For each \(a\ne j\), project orthogonally away from the span of the rows with indices other than \(a,j\). Denote this projection by \(P\). The deletion of \(a\) gives \(\|Ph_j\|\gg Hs\), so
\[
      \|P(\mu_a h_a)\|\ge\mu_j\|Ph_j\|-\|p\|\gg Hs              \tag{5}
\]
when \(Bs\) is sufficiently large. This proves all weights positive. It also proves that the matrix of weighted rows \(\mu_a h_a\), \(a\ne j\), has least singular value \(\gg Hs\). Indeed take the largest absolute coefficient in any unit linear combination and apply its projection. The weights in (5) are important when some of them are small.

Let \(W\) be the full support matrix with rows \(\mu_a g_{a,S}/\delta_a\). Then \(W x_S=\mu\). The sum of its rows is \(O(H/B)\) in every coordinate. In the first \(d\) this is (4), and the last follows by dotting with \(x_S\), which gives one, and using \(H\gg B\).

In each column, reduce the larger of the total positive and total absolute negative masses until they agree, scaling just that side by a common factor. Both masses are positive by (1). This yields a matrix \(U\) with zero column sums and \(\|U-W\|=O(H/B)\). Upon undoing the row weights, the strict orders are preserved since each side of zero has been scaled uniformly.

Delete row \(j\). The resulting matrix of \(U\) still has least singular value \(\gg Hs\), by (5) and the triangle inequality. Also \(\|Ux_S\|=O(H/B)\). Solve for a correction \(u\) with \(U(x_S+u)=0\) on these retained rows using a right inverse of norm \(O(1/(Hs))\). The missing equation follows from the column sums. Thus \(\|u\|=O(1/(Bs))\), and \(x_S+u>0\) under (3). Undo the row weights and multiply each column by \((x_j+u_j)/x_j\) with the index here ranging over support probes. This gives (E) with left weights \(\mu_a/\delta_a\). The contrapositive proves the gap bound.

## 4. How to hit the bound and break all ties

Suppose (E) holds with \(k\le d\). We can require \(G,\lambda\) rational, with the first \(k\) rows of \(G\) independent. To see this, vary the first \(k\) rows freely in \(x_S^\perp\) and the positive left weights freely. Determine the last row by the left dependence. Strict rankings are open, rational points are dense, and \(k\) independent rows are dense in this space of dimension \(d\) per row.

We need a small integer matrix which annihilates \(x_S\) and no other direction represented through \(B\). The next construction is given explicitly because losing even a factor of \(B\) would change the answer.

Complete the first \(k\) rational rows to a basis of \(x_S^\perp\). Multiply the last \(\ell=d-k\) rows by a sufficiently small fixed positive rational and then clear all denominators by one common factor. Call the resulting integer matrix \(T\). For \(w\) supported on the chosen probes write
\[
                  T w=(y,z)\in\mathbb Z^k\times\mathbb Z^\ell.
\]
For \(\|w\|_1\le B\) all entries have absolute value at most \(CB\), for a fixed \(C\). If \(\ell=0\), simply use the rows of \(T\) below. Otherwise choose an integer \(N>2CB+1\) of order \(B\), and set \(M=N^{\ell/k}\). For each of \(k\) distinct fixed primes take its least positive power \(p_j\ge M\). Thus \(M\le p_j\le P M\) for a fixed \(P\), and they are pairwise coprime. Choose \(0\le b_{jt}<p_j\) congruent to \(N^t\) modulo \(p_j\), for \(0\le t<\ell\). Form the integer rows on words
\[
                p_j y_j + \sum_{t=0}^{\ell-1} b_{jt} z_t .       \tag{6}
\]
If these all vanish, then \(\prod p_j\ge N^\ell\) divides \(\sum_t N^t z_t\), whose absolute value is less than \(N^\ell\). This integer vanishes. Reduction modulo \(N\), followed by division and repetition, shows each digit \(z_t=0\). Then \(y=0\). Hence only the prescribed line can be in this kernel through the budget.

To keep the prescribed orders, multiply each row (6) by \(\lceil K M/p_j\rceil\) for one sufficiently large fixed \(K\). Dividing by the common factor \(KM\) gives coefficient \(1+O(P/K)\) on its original basis row and bounded coefficients on the last \(\ell\) basis rows. Those last rows were chosen arbitrarily small relative to the original basis rows before clearing denominators. Thus, up to a common positive factor, the new rows approximate the original first \(k\) rows as closely as needed. Compute the last rival row from \(\lambda\) as before, and clear its fixed denominators across the whole table. This produces integer gaps \(F\) with all prescribed strict orders, \(\lambda^T F=0\), and magnitude \(O(B^{\ell/k})\), including the direct case \(\ell=0\). Every off-ray support word through \(B\) has \(Fw\ne0\), hence some negative integer gap.

On each outside probe choose fixed integer gaps realizing its order with strictly negative \(\lambda\)-weighted sum. This is possible by making a rival above the target sufficiently far above it. Any word using such a probe then has a negative integer gap somewhere as well.

Give all labels distinct integer priorities in \([0,q]\), with target highest. Multiply the scores from \(F\) by \(qB+1\) and add each label's priority on every column. All strict comparisons through \(B\) survive and every tie breaks. The target wins exactly on the desired ray. Translate columns to start at zero. The resulting range is
\[
                  O(B^{1+\ell/k})=O(B^{d/k}).
\]
This completes Theorem A. Any fixed finite number of additional labels outside the rival set can be inserted in the original orders by a constant scaling of the coarse table before inserting them, and using priorities on all labels.

### Consequences

For \(q=2\), a table isolating through sufficiently large budgets must put one rival on each side of the target on every support probe by (1). The orientations must both occur for \(x\) to win. Conversely choose a rational row of the prescribed signs orthogonal to \(x_S\) and its negative. This proves (E) and gives the exact two-rival classification.

**An ordinal sufficient test.** Suppose each support probe puts rivals on both sides of the target. Draw one directed edge from the highest ranked rival to the lowest ranked rival on each support probe. If this graph is strongly connected on all rivals, then (E) holds for *every* choice of the intermediate ranks consistent with these requirements.

Indeed let \(v_j\) be the incidence column of edge \(j\), with \(-1\) at its source and \(1\) at its destination. These columns weakly respect the rankings and span the zero-sum hyperplane by connectedness. Their positive linear combination can vanish since each edge lies on a directed cycle and one can sum these cycles. Perturb each column slightly inside the hyperplane to realize the strict ranking, by adding a small multiple of any strictly ordered column scaled on one side to sum to zero. The positive dependence persists because a fixed basis of columns still spans the hyperplane, and adjusting just those coefficients by a small amount cancels the error. Rescale columns to replace the positive dependence by \(x_S\). This proves (E) with uniform left weights.

**A finite linear test for fixed left weights.** Fix any \(\lambda>0\). For each probe, list every nonempty prefix \(P\) of the rivals below the target starting with the lowest, and every nonempty prefix \(N\) of those above starting with the highest. If either list is empty, (E) is impossible. For each pair on that probe form
\[
        v(P,N)=\frac{\mathbf1_P}{\lambda(P)}
                -\frac{\mathbf1_N}{\lambda(N)},\qquad
        \lambda(J)=\sum_{a\in J}\lambda_a .
\]
Equation (E) for this \(\lambda\) is equivalent to a strictly positive linear combination of **all** these vectors, indexed also by their probes, summing to zero. One can impose coefficients at least one by homogeneity. Indeed any such sum grouped by probe and divided by \(x_j\) gives the columns. Conversely in a strict balanced column every incremental positive or negative gap is a positive coefficient of a prefix indicator on its side. The total weighted masses of the two sides agree. Couple the two lists of weighted masses by their outer product divided by that common total, giving positive pair coefficients. Multiply by \(x_j\) and sum. This yields the claimed criterion.

Every rational \(a/b\ge1\), with positive integer \(a,b\), occurs by taking \(m=a+1,q=b+1\). For \(x_S\) all ones, choose a rational matrix with zero row and column sums having no zero entries or ties within a column. Such matrices exist since every prohibited equality cuts out a proper subspace, as seen by inserting a two-by-two signed checkerboard using the designated column and rows. A finite union of proper subspaces cannot exhaust a rational vector space. The induced orders satisfy (E), and column scaling permits arbitrary positive counts.

An extra rival need not improve the price. On three probes start with the alternating two-rival example and add a third rival always ranked last. The first two still force quadratic cost, attained by inserting the extra label. In contrast three cyclic permutations of the gap column \((-3,1,2)^T\) admit linear cost. The number of probes and rivals alone does not suffice.

### A reproducible fractional exponent

For \(x=(1,1,1,1)\), put \(p=\lceil\sqrt B\rceil+1\) and \(u=(0,0,1,-1)\). Use the three coarse gap rows
\[
 A=p(-3,1,1,1)+u,\qquad
 D=(p+1)(1,-6,2,3)+u,\qquad
 E=-A-D .
\]
Their orders against each other and zero are strict and independent of \(p\ge3\). If \(Aw=Dw=0\), then \(uw\) is divisible by both \(p\) and \(p+1\), so \(|uw|\le B<p(p+1)\) forces \(uw=0\). Substitution gives four equal counts. Every other word has a negative coarse gap. With \(n=\sum w_j\), use final gaps
\[
        (3B+1)(Aw,Dw,Ew)+(3n,2n,n).
\]
Theorem A gives the matching lower bound of order \(B^{3/2}\). As an arithmetic check at \(B=100\), \(p=11\), direct enumeration of the 4,598,125 nonempty count vectors of sum at most 100 gave 25 wins, exactly the positive multiples of \(x\), and zero ties between any two labels. The check loops over the four counts from zero through the remaining budget and compares the three displayed gaps and zero on each vector. It checks this instance only.

## 5. Exactly when linear cost suffices, with any number of rivals

Call an order weakly respected if the prescribed comparisons hold after permitting ties. Use all probes in this section. Define the cone
\[
 D_x=\{z\in\mathbb R^{\text{probes}}:\ z_m=0,\ z_j\ge0\ \text{for }j>m\}.
\]
Coordinate \(m\) is the last support probe. Subtracting a real multiple of \(x\) puts any word into this cone.

**Theorem B.** The bound \(H_B=O(B)\) is equivalent to these two conditions.

1. Each rival is below the target at some support probe.
2. There is a real gap table \(F\) weakly respecting the rankings with \(Fx\ge0\). For \(I=\{a:F_a x=0\}\), the only \(z\in D_x\) satisfying \(F_a z\ge0\) for all \(a\in I\) is zero.

Equivalently, condition 2 asks for a weakly ordered table whose closed winning region on the probability simplex consists of exactly the normalized prescribed point. Here the closed region uses weak inequalities. Indeed a competing point in it gives the forbidden direction by subtraction, and any forbidden direction gives a competing point by a sufficiently small displacement from \(x\), followed by normalization. Condition 1 handles passage back to strict comparisons. The linear bound here concerns strict individual orders. Theorem A also enforces strict composite words in its positive case.

**Proof.** Sufficiency follows by compactness. On the intersection of \(D_x\) with the unit sphere, \(\min_{a\in I} F_a z\) has strictly negative maximum. We can take \(F\) rational. Keep its zero constraints, including the equalities on \(x\), and approximate in that rational linear space. All other strict comparisons and the compact inequality persist. Clear denominators. Every off-ray integer word then has a negative integer gap on some row in \(I\). By condition 1 a fixed strict integer realization \(P\) with \(Px>0\) exists. In every column give sufficiently large positive gaps below the target and bounded negative gaps above it, respecting all orders. For a sufficiently large fixed integer \(K\), the gaps \(KBF+P\) isolate the ray, preserve all strict individual orders and have range \(O(B)\).

For necessity it even suffices that \(H_B/B\) stay bounded along an unbounded sequence. The winning word gives condition 1. Pass to a subsequence with \(g/B\to F\). Then the orders hold weakly and \(Fx\ge0\). For every fixed nonzero integral \(z\in D_x\), the word \(Lx+z\) for \(L=\lfloor B/(2r)\rfloor\) is eventually admissible and off-ray. A blocking row \(a\) satisfies
\[
                  (g_a/B)z\le -(L/B)g_a x\le -L/B .
\]
Any recurring such row must have \(F_a x=0\), since the left side stays bounded. Thus \(\min_{a\in I} F_a z\le-1/(2r)\) for every such integer vector. A nonzero real counterdirection would have positive integer multiples arbitrarily close to nonzero integer vectors of the cone. To see this, partition the unit cube into fine equal cubes and compare fractional parts of successive multiples by pigeonhole. Coordinates equal to zero remain zero and positive coordinates stay nonnegative under sufficiently accurate approximation. This contradicts the uniform negative bound. This proves Theorem B.

## 6. How a single unused probe can square the price

Suppose now that the support is an irredundant cover. Every rival is below the target on at least one support column. Each support column \(j\) has a private rival below the target only on \(j\) among the support columns.

**Theorem C.** For every irredundant support the score range can be made \(O(B)\) on the support and \(O(B^2)\) overall, with all rankings strict through \(B\). Both bounds are sharp. With no outside probes the price is always linear.

**Proof.** Start with the rational support gaps
\[
          f_{aj}=\frac{r}{x_j}\, [a\text{ below }i\text{ on }j]-1.
\]
Here the dot product with \(x_S\) is zero for all private rivals, positive for everyone else. Perturb rationally by a sufficiently small multiple of any strict gap table matching the rankings. For each \(j\) let \(t_j\) be the new minimum dot product among the private rivals of \(j\). Subtract \(t_j/x_j\) from **all positive entries** on column \(j\). This leaves the order strict for a small enough perturbation. Only the adjustment on \(j\) affects its private rivals. All dot products are now nonnegative, at least one private rival per probe attains zero, and every nonprivate rival has positive dot product.

Select one zero private rival per column. Their original unperturbed rows form the matrix \(\operatorname{diag}(r/x_j)-\mathbf{1}\mathbf{1}^T\), of rank \(m-1\) and with left and right kernel generated by \(x_S\). Rank stays at least \(m-1\) under small perturbation and the right kernel still contains \(x_S\). A positive left null vector persists by continuity, for instance by taking a nonzero row of the adjugate with a fixed choice of sign. Hence any off-ray support word gives a negative gap on at least one selected row. Clear all denominators.

On each outside column give rivals above the target sufficiently large negative gaps of magnitude at least \(CB\), in their prescribed order. Give those below the target fixed positive gaps, also in order. A word using any outside column loses to an above-target rival on that column when \(C\) exceeds all possible positive single-column gaps. Now scale by \(qB+1\) and add priorities as in Section 4. This proves the claimed ranges. If every outsider already has a selected rival above the target, the negative weighted sum argument of Section 4 makes the entire range linear.

For sharpness take \(x=(1,1,0)\) and the following orders, written from highest score to lowest.

| Probe | Order |
|---|---|
| 1 | \(b>i>a>c\) |
| 2 | \(a>i>b>c\) |
| 3 | \(c>i>a>b\) |

Put \(n=\lfloor(B-1)/2\rfloor\). On \(nx-e_1\), blocking requires a gap at probe 1 of at least \(n\), since every gap on \(x\) is at least one. Rival \(c\) has the largest gap there and a positive gap at probe 2. Thus \(g_c x\ge n+1\). On \(nx+e_3\) only \(c\) can block, requiring \(-g_{c3}\ge n(n+1)\). This proves a quadratic lower bound. Removing probe 3 restores linear cost.

A further consequence is that the support cost and the total range can be separated even more. Start with two rivals on \(m\) probes as in Section 4. Add a rival always last there and one outside probe on which only this extra rival beats the target. By Theorem A applied to the first two rivals, some absolute gap on the support is \(\gg B^{m-1}\), using column translation and the fact that the range is at most twice the largest absolute gap. Even if this gap is negative, the corresponding rival must have a compensating positive gap of comparable size elsewhere because \(x\) wins and is fixed. The last rival has at least that positive gap and loses on every support letter. Using \(\lfloor(B-1)/r\rfloor\) copies of \(x\) and the outside letter forces total range \(\Omega(B^m)\). The upper bound follows by adjoining the lowest rival to the strictly ranked support realization of Theorem A with bounded extra range, and giving it an outside advantage greater than \(B\) times its largest support deficit. This gives \(\Theta(B^m)\) for strict individual orders. To enforce all composite rankings as well, insert the extra rival and the outside probe at the coarse stage of Section 4, with outside advantage greater than \(B\) times its maximum coarse support deficit, before applying the same final priority scaling.

## 7. Context and limits

[Lambert and Shoham, Theorem 4.1](https://ai.stanford.edu/~nlambert/papers/Lambert_Shoham_(EC_2009).pdf#page=5) explain the polyhedral geometry of expected-score cells. [Peng, Shen, Tang and Zuo, Lemma 8](https://cdn.aaai.org/ojs/4047/4047-13-7106-1-10-20190704.pdf#page=5) use small best-response regions in a learning lower bound. [On weakly completely mixed bimatrix games](https://doi.org/10.1016/0024-3795(90)90309-Z) treats construction of a game with prescribed equilibrium strategies. The term *completely mixed game* sometimes requires every optimal strategy to have full support, as in [Recognition of completely mixed games](https://nvlpubs.nist.gov/nistpubs/jres/67B/jresv67Bn1p23_A1b.pdf). Equation (E) only asks for one such pair.

The arithmetic in Section 4 is related to sharpness of Siegel's lemma. [József Beck, *Siegel’s Lemma Is Sharp*](https://doi.org/10.1007/978-3-319-44479-6_8) proves a sharpness result for small nonzero integer solutions. The dimension ratio in our construction is natural from the classical integer-kernel problem. Neither packing, the integer-kernel phenomenon, nor equilibrium conditions in themselves are proposed as new.

The candidate contribution is the exact link between a prescribed ordinal profile, the equilibrium equations, the cost of excluding all competing frequencies through a common denominator, and the **power gap** when those equations fail. The searches for small integer kernels, equilibrium construction, threshold intersections, integer payoff complexity, and small best-response regions did not identify this combined result. This is a limited literature comparison.

Important unresolved questions include the exact supercritical cost when (E) fails, a purely combinatorial test for (E), the effect of requiring strictness on all words in the general setting of Theorem B, and sharp leading constants as \(B\) grows. All results fix the desired ray first. They give no uniform constants when its denominator grows with the budget.

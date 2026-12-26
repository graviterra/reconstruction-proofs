# Graviterra · deterministic reward masks and the price of rapid absorption

> Historical review for the 25 December dossier. The [current proof map](COVERAGE.md) supersedes its progress statements.

Michael J Reale, Ph.D. and ChatGPT Astra $AI$ · Graviterra

Audit against SMALL §§5–6, MASKS and LAWS Theorem 1. The Lean files are in `lean/TetraStereo` under namespace `Graviterra.Construction`. All action indices start at zero, and a square table of size $m$ is represented by `Mat n` with $m=n+1$.

## Established in Lean

* `exists_degree_masked` supplies a rational table and two exact positive equalizers on the same mask $Q=J-\operatorname{diag}(0,1,\dots,1)$ for every irrational real algebraic target. Its size is $\max(3,\deg\alpha)$. Each nonfirst coordinate after normalization is strictly less than any requested positive rate. On this particular mask the worst opposing continuation probability equals the largest such coordinate. The separate game files handle the probabilistic implications.
* `ConstructionFinal.lean` proves the statement for any monic separable rational polynomial of degree at least three with the given irrational real root. The padded-minimal-polynomial step permits **any** extra rational root when the degree is two.
* `approx_any` handles any invertible rational zero-one mask with a universally absorbing first column. It preserves exact equalization and any open constraint on the table. It requires a real solution, an observable first coordinate and a rational recurrence. The real solution for the diagonal-exception mask is supplied by `ConstructionReal`, `ConstructionScalar`, `ConstructionAssignment` and `ConstructionRoots`.
* `fixed_size_rate` gives matching positive upper and lower constants times $1/\eta$ as $\eta\to0^+$ at full degree $m\ge3$. The lower bound permits zero coordinates. The upper bound constructs strictly positive laws and rational rewards. `ConstructionRate` proves continuity of the **scaled** table on a compact rectangle including zero. This uniformity matters because the root chosen by intermediate value need not be a continuous function.
* `bounded_quadratic` gives a symmetric rational three-action table on the **same two-continuation mask**, with a single positive law shared by both players and a fixed finite centered-payoff bound for every $\eta>0$. The construction below differs from the one-continuation result in `GameQuadratic`.
* `full_degree_unit`, `independent_both` and `full_degree_lower` establish invertibility, rational linear independence of the coordinates of each law and a uniform strictly positive lower bound on the maximum centered reward, over all binary masks of the full degree. These results allow signed equalizers if $x^T Q y\ne0$. They use the finite differentiation argument of `GameNecessity.pencil_degree` and do not require a nonsingular pencil as input.
* `cubic_lower` proves the stronger inverse-linear necessity across **all** binary masks of size three at degree three. Each law must have positive entries summing to one, and an entry whose action can continue against any move must be at most $\eta$. These coordinate restrictions follow by testing pure opposing moves. The theorem assumes $3\eta<1$. `single_bound` extends the lower estimate to any size with at most one continuation per row. The proof obtains the support of the inverse directly, without a classification up to permutation.

* `threshold_upper` complements the cubic lower bound. In each degree $m\ge4$, a fixed mask with $m$ loops, one more than the minimum at full degree, admits arbitrarily rapid equalizers with bounded rewards. The constant can depend on the target. The construction has a matching constant lower bound by `full_degree_lower`.
* `exact_law` establishes the real spectral construction for every prescribed positive pair in arbitrary neighborhoods of the centered zero table, using aggregate and half-difference coordinates. It returns an observable effective matrix $T$ with the recurrence specified by the coefficients of the minimal polynomial. `prescribed_real` proves both physical equalizer equations, the physical loop zeros and the arbitrarily small centered error for that exact prescription. `dense_law` obtains rational data by a joint continuity argument.
* `prescribed` and `prescribed_game` then give the physical table for LAWS Theorem 1 at all degrees $m\ge2$, with arbitrarily small positive error tolerances on rewards and the two normalized laws, positive mixed difference, exact one-dimensional nullspaces and the strong game value. `localized_game` gives the MASKS §4 upper construction. With one extra action per player, arbitrarily tight localization and arbitrarily rapid absorption hold simultaneously, against all opponent strategies under the model’s history convention. It uses the actual `Game.Control` bound with some $q<\eta$.

These declarations passed the project’s bounded Lean build. The audit records independent replay separately.

## Short symmetric construction at degree two

Let $\alpha^2-T\alpha+N=0$, with rational $T,N$, and put $d=2\alpha-T\ne0$. Choose a rational $q=\alpha-dt$ with $0<t<\min(1/8,\eta/2)$ by density. Set
\[
 s=3q-T,\qquad r=\frac{sq-N}{2(s-q)},\qquad
 B=\begin{pmatrix}2r-q&q&r\\q&0&s\\r&s&0\end{pmatrix}.
\]
The denominator is nonzero because $s-q=d(1-2t)$. The common unnormalized equalizer is
\[
 x=\left(1,\frac{t}{2(1-2t)},\frac{t}{1-3t}\right).
\]
Direct substitution gives $s-\alpha=d(1-3t)$ and $r-\alpha=-dt(1-3t)/(2(1-2t))$, hence $(B-\alpha Q)x=0$. All centered entries are bounded by $3|d|$. This is a convenient explicit refinement of the written existence argument. Priority for the formula itself is undetermined.

## A different proof of the one-extra-loop threshold

Write $n=m-1\ge3$, let $p,q$ denote the penultimate and last tail indices, and put $U=I+E_{pq}$. The continuation pattern in the tail is $U$. For the other conjugates $\beta_j$ write $\delta_j=\beta_j-\alpha$ and $\tau=\sum_j\delta_j\ne0$. None of the $\delta_j$ equals $\tau$. Such equality would send $\alpha$ to another root by $z\mapsto\operatorname{Tr}(\alpha)-(m-1)z$. Minimal-polynomial divisibility would then send the whole finite root set into itself. Its diameter cannot expand by $m-1$.

Choose $d>\max|\delta_j|$. Start with a lower bidiagonal matrix $Z$ with zero first row. Its subdiagonal equals $d$ except for the last entry $-\tau$, and only its last diagonal entry $\tau$ is nonzero. Assign the first row by transposed feedback to realize the shifted spectrum. The assigned top-left entry must still be zero by trace. In the tail block $C=-ZU$, the diagonal vanishes and $C_{pq}=0$. The first coordinate of each lifted eigenvector is visible. The eigenvector coordinates from $p$ backwards are a geometric progression with ratio $\delta_j/d$, and coordinate $p$ cannot vanish because $\delta_j\ne\tau$. The projection used by the lift sums precisely this geometric progression.

For the positive-law perturbation, let $D_e=(-e\mathbf1,I)$ and $K(e)=D_e Q^{-1}D_e^T$. At zero $K(0)=-U^{-1}$. In the last two entries of the last row of $Z$, replace $\tau$ by $\tau+r$, retaining the previously assigned first row. Apply first-row feedback to the product $C(r)K(e)$ to retain the same shifted spectrum. This changes only the first row of $C$. The new corner at $e=0$ equals $r$ by trace. The intermediate value theorem therefore gives nearby zeros of that corner. The observability determinant remains nonzero locally. This replaces the implicit function argument and avoids any need for a continuously selected root.

## A direct construction for two prescribed laws

Let $x,y$ be positive aggregate laws, $D_x=(-x_{\rm tail}/x_0,I)$ and $D_y$ its column-player analogue. Then $A=D_yQ^{-1}D_x^T$ has the explicit inverse
\[
 L=\left(Q-\frac{(Qy)(x^TQ)}{x^TQy}\right)_{\rm tail,tail}.
\]
Each diagonal entry is negative. Let $R$ be lower bidiagonal with first row zero. In each later row $i$ put $1$ on the subdiagonal and $-L_{i-1,i}/L_{ii}$ on the diagonal. Thus $RL$ has zero diagonal. For $a>0$ assign the first row of $aR$ to obtain the shifted eigenvalues by transposed feedback. Write $C=(aR+e_0h^T)L$, so $CA=aR+e_0h^T$. The centered effective coarse matrix is
\[
 D_x^T C D_y = aM + P S^T,\quad
 M=D_x^T RL D_y,\quad P=D_x^T e_0,\quad S^T=h^T L D_y .
\]
Its two null directions are $x,y$. Visibility follows by replacing the first row of $aR-\delta_j I$ by the first row of $Q^{-1}D_x^T$. This test matrix is invertible at zero because its first diagonal entry is positive and all the other diagonal entries are $-\delta_j\ne0$.

For prescribed half-differences $\chi,\psi$, use
\[
 F=(a/l)P-(\chi/x_0)e_0,\qquad G=-S/a-(\psi/y_0)e_0.
\]
Then $-F^Tx=\chi$ and $-G^Ty=\psi$. Add $lFG^T$ to the effective block and adjoin the column $lF$, the row $lG^T$ and the scalar $l>0$. The entire $PS^T$ term cancels. All forbidden entries stay zero. For fixed small $a$ send $l$ toward zero. The limiting physical error is $O(a)$. This order of choices suffices for density. Rationalize the uncentered data and restore the unrestricted first column while retaining both strict tolerance inequalities. This proof uses one common half-split convention even when the prescribed splits differ. It avoids the general weighted-shift lemma of LAWS.

## Adversarial checks and boundaries

The spectrum argument only needs the normalized complex nodes to have modulus strictly below one. The geometric-sum identity then excludes zero sums without requiring the stronger numerical margin in SMALL. The balancing equation has opposite signs on the normalized interval $[1/2,3/2]$ at zero. This holds even if the shifted trace is negative. A rational change of the unrestricted column can be made exactly without computing perturbed eigenvectors by numerical diagonalization. An absorbing reward is allowed to be zero. A loop must always carry zero in the reward table.

The source mask theorem covers exact positive stationary equalizers. An implication about every history-dependent game requires a separate passage from a game value to equalizers. Likewise the polynomial bit estimates in SMALL §§4–6 require effective root and conditioning estimates. Compactness and density in the Lean proof do not establish those estimates. The square lower estimates here do not by themselves prove the rectangular localization obstruction. The physical kernels are one-dimensional. Uniqueness against deviations at every feasible live history requires a further behavioral argument. The two successive small parameters for law density do not establish the sharp power of the mixed difference, the sharp growth of the output rows or the bit bounds in LAWS. The weighted-shift lemma in the original presentation is bypassed.

## Literature and scope of novelty

1. Miquel Oliu-Barton, [*New algorithms for solving stochastic games*](https://arxiv.org/pdf/1810.13019#page=10), Proposition 3.3, bounds the algebraic degree by the smaller pure stationary strategy count. This already yields the action-count obstruction in one live state.
2. Miquel Oliu-Barton and Guillaume Vigeral, [*Absorbing games with irrational values*](https://doi.org/10.1016/j.orl.2023.09.006), *Operations Research Letters* 51 (2023), 555–559. The [journal abstract](https://www.sciencedirect.com/science/article/abs/pii/S0167637723001554) gives the deterministic two-action obstruction and examples at every degree. The earlier [solo preprint](https://arxiv.org/abs/2307.03570) has a different byline and scope.
3. Ali Asadi and Krishnendu Chatterjee, [*Values of Absorbing Recursive Games Express All Real Algebraic Numbers*](https://arxiv.org/pdf/2609.11583#page=21), §8. The authors realize the degree-optimal values with genuinely stochastic absorption and explicitly leave deterministic realization open. The Graviterra construction gives the deterministic realization with one common binary mask for each size and arbitrarily small continuation against either equalizer. It still permits nontermination under arbitrary opposing pairs of strategies. This distinction preserves the prior paper’s observation on deterministic games that halt regardless of play.
4. J. Ackermann, [*Der Entwurf linearer Regelungssysteme im Zustandsraum*](https://elib.dlr.de/96054/), *Regelungstechnik* 20 (1972), 297–300. The algebraic first-column update in `Construction.lean` is the transpose of single-input pole placement. The update itself is classical. The preservation of game mask constraints, exact rational coefficients, positive laws and the rate estimates are the combined issue here.
5. J. H. Drew, C. R. Johnson, D. D. Olesky and P. van den Driessche, [*Spectrally arbitrary patterns*](https://doi.org/10.1016/S0024-3795(00)00026-4), *Linear Algebra and its Applications* 308 (2000), 121–137. This work is relevant to prescribing a spectrum by a matrix pattern. A binary absorption mask imposes conditions on $QT$ while the spectrum is prescribed on $T$. There are also positivity and rationality constraints. An unrestricted claim of novelty for inverse spectrum assignment would be inappropriate.
6. W. M. Wonham, [*On pole assignment in multi-input controllable linear systems*](https://doi.org/10.1109/TAC.1967.1098739), *IEEE Transactions on Automatic Control* 12 (1967), 660–665. The broad principle of realizing a chosen characteristic polynomial by feedback is classical.
7. Young Wu, Jeremy McMahan, Yiding Chen, Yudong Chen, Jerry Zhu and Qiaomin Xie, [*Minimally Modifying a Markov Game to Achieve Any Nash Equilibrium and Value*](https://proceedings.mlr.press/v235/wu24t.html), ICML 2024, PMLR 235, 53730–53756. Sections 3–4 of the [preprint](https://arxiv.org/pdf/2311.00582#page=3) treat matrix and finite-horizon Markov games, targeting unique equilibria by reward modification. Prescribing a policy and a target value is therefore an established design goal. The specific features to compare are the fixed deterministic recursive mask, rational rewards, exact irrational value and arbitrarily tight localization of rewards and both laws.

Searches included deterministic absorption with algebraic values, citations by title and arXiv identifier of the 2026 paper, fixed absorption patterns, inverse equilibrium design and reward modification in zero-sum Markov games, pole placement and spectrally arbitrary sign patterns. No source located in this search gave the fixed deterministic mask theorem or the matching rate. Priority remains uncertain.

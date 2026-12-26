# A computable leading constant and a sharp error exponent at the finite threshold

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Written extension of [ONE, §§5–6](ONE.md). No formal verification or priority claim.

## Result

Let $P,N$ be matrices with disjoint binary supports and put
$$
 W(\lambda)=\min\{\mathbf1^\top x:x\in\mathbb Z_{\ge0}^n,\ (P-\lambda N)x\ge\mathbf1\}.
$$
Assume the feasibility interval is $[0,r)$ with $0<r<\infty$. Write $d=[\mathbb Q(r):\mathbb Q]$. Let $h$ denote the number of charged rounds in [ONE, Theorem 5](ONE.md). The algebraicity of $r$ follows from its Theorem 6. All data except $\lambda$ are held fixed.

**Theorem.** The leading constant $c_r$ belongs to $\mathbb Q(r)$ and is effectively computable by finitely many ordinary linear programs over this field, with finite integer enumeration. As $\delta\downarrow0$,
$$
 \boxed{W(r-\delta)= c_r\delta^{-h}+O(\delta^{-h+1/d}).} \tag{1}
$$
In fact $W(r-\delta)\ge c_r\delta^{-h}-O(\delta^{-h+1})$. For each positive algebraic $r$ and each integer $h\ge1$ there is a closure with every nontarget label a rival, having this exact threshold and order, for which the error in (1) is **not** little-oh of $\delta^{-h+1/d}$.

The supplement in §6 shows that sharpness persists even when the leading constant is prescribed at any admissible value.

The proof resolves the Euclidean closure in the last charged block of [ONE, equation (6)](ONE.md). All computation assertions concern termination and exactness, with no polynomial running-time claim.

## 1. Integer images of an algebraic matrix

For a matrix $A$ over the real number field $K=\mathbb Q(r)$ write $H=\overline{A\mathbb Z^k}$, where $k$ counts columns. Then

1. $H$ has a finite description by linear equalities over $K$ and integrality of finitely many linear forms over $K$.
2. Uniformly over $b$ in any bounded portion of $H$, for $0<\eta<1$ there exists $z\in\mathbb Z^k$ with
$$
 \|Az-b\|_\infty\le\eta,\qquad \|z\|_\infty=O(\eta^{1-d}). \tag{2}
$$

**Proof.** Choose independent columns $R$ spanning the image and write $A=R[I\ Q]$ after permutation. For rank zero this is immediate. A vector $b=R\alpha$ belongs to $H$ precisely when
$$
 u^\top\alpha\in\mathbb Z\quad\text{for every }u\in\Lambda=\{u\in\mathbb Z^{\operatorname{rank} A}:Q^\top u\text{ integral}\}.
$$
Necessity follows by continuity, and sufficiency follows from the estimate below. A left inverse of $R$ over $K$ recovers $\alpha$. Expand $Q^\top u=v$ in the power basis of $K$, clear denominators and take an integer kernel basis in $(u,v)$. Its projections generate $\Lambda$. If $Q$ has no columns this reduces to $\alpha$ integral.

Use [D. Maksimova, Theorem 2B, pp. 2–3](https://arxiv.org/pdf/2405.07051#page=2). There is a dimension-dependent $\gamma>0$ such that $Qz'$ approximates $\alpha$ modulo one to accuracy $\epsilon$ with integer $\|z'\|_\infty\le X$, $X>1$, provided every integral $u$ satisfies
$$
 \operatorname{dist}(u^\top\alpha,\mathbb Z)\le
 \gamma\max\{X\operatorname{dist}_\infty(Q^\top u,\mathbb Z^{\#\text{columns of }Q}),\ \epsilon\|u\|_\infty\}.
$$
For $u\in\Lambda$ the left side is zero. For $\epsilon\|u\|_\infty\ge1/(2\gamma)$ the right side suffices. Otherwise a nonzero coordinate difference between $Q^\top u$ and its nearest integer vector has size at least $c\epsilon^{d-1}$. Multiply by a fixed denominator to obtain a nonzero algebraic integer. Its other $d-1$ conjugates are each $O(\epsilon^{-1})$, and the absolute norm is at least one. Thus $X=C\epsilon^{1-d}$ suffices. Lift by integer coordinates from the identity block, of size $O(1+X)$ since $\alpha$ is bounded. Choose $\epsilon$ a sufficiently small constant multiple of $\eta$. This gives (2). ∎

## 2. A finite description of the limiting problem

Use the notation of [ONE, §5](ONE.md). Set $G=P-rN$. At charged round $j$ let $F_j$ be the free rows, $L_j$ the charged rows and $B_j$ the remaining rows just after removing $F_j$, including $L_j$. Put $U_j=F_j\cup L_j$, and let $U_{h+1}$ consist of the trailing free rows. Group columns $E_j$ by the last $U_j$ touched. All-zero columns can be omitted. Subscripts $jk$ refer to row block $U_j$ and column block $E_k$. Write $A_j=G_{L_j,E_j}$ and let
$$
 b_j(y)=\big([j=h]\mathbf1-N_{jj}y_j-G_{j,j+1}y_{j+1}\big)|_{L_j}.
$$
The base conditions are nonnegativity, $G_{jj}y_j\ge0$ for $j\le h$, and $y_{h+1}$ integral with $G_{h+1,h+1}y_{h+1}\ge\mathbf1$. Empty trailing blocks are allowed. Minimize $|y_1|$ using the sum norm for nonnegative vectors.

**Free rows may be omitted from the correction inequalities.** Each block has a vector $w_j\ge0$ with
$$
 G_{F_j,E_j}w_j>0,\quad A_jw_j=0,\quad N_{L_j,E_j}w_j>0.
$$
These are the witnesses of ONE. For real corrections a large multiple repairs the free rows without changing the charged rows. For integer corrections, arbitrarily large positive integers $t$ make $tw_j$ arbitrarily close to an integer vector. This follows by compactness modulo the integer lattice, taking widely separated terms of a convergent subsequence of integer multiples. Rounding gives unbounded free gains and charged errors tending to zero. Thus the closed downward correction condition of ONE is equivalent to its counterpart defined directly on $L_j$. At $j<h$ it becomes
$$
 A_j z_j\ge b_j(y),\qquad z_j\ge0\text{ real}, \tag{3}
$$
since projections of real polyhedra are closed.

**The last charged block.** Write $A_h=[A\ D]$. Put in $A$ every column occurring with positive coefficient in some nonnegative solution of $A_hu=0$. Put every other column in $D$. Every $u\ge0$ with $A_hu\ge0$ has $A_hu=0$ because these columns have no effect on later rows and an admissible vector cannot give a strict gain on $B_h$. By addition there is a strictly positive kernel vector on the full column set of $A$. In particular $y_h$ has zero coordinates on $D$.

There exists $p>0$ with $p^\top A=0$, $p^\top D\le-\mathbf1^\top$. Maximize the sum of the $D$ coordinates plus $\mathbf1^\top A_hu$ over $u\ge0$, $A_hu\ge0$. Its value is zero. The nonnegative dual multiplier plus the all-ones vector gives the inequalities. Equality on $A$ follows from its strictly positive kernel vector.

The final correction condition is exactly
$$
 a+Dn\ge b_h(y),\qquad a\in H=\overline{A\mathbb Z^k},\qquad n\in\mathbb Z_{\ge0}^{\#\text{columns of }D}. \tag{4}
$$
First $\overline{A\mathbb Z_{\ge0}^k}=H$ because rounding large near-integral multiples of the positive kernel vector gives unbounded positive shifts with vanishing image. Next, for $a+Dn\ge b$ one has
$$
 |n|\le-p^\top b,\qquad a\ge b-Dn,\qquad p^\top a=0.
$$
On bounded sets of lower bounds $b$ these inequalities bound $n$ and then bound $a$ in both directions since every entry of $p$ is positive. A convergent sequence of lower bounds admitting (4) therefore admits a limiting witness by subselection. This proves closedness even with the unrestricted nonnegative slack variables. It also proves equivalence to the closure in ONE.

**Finite enumeration.** For each charged round the contraction certificate of ONE gives $v_j\ge0$ on $B_j$ with $v_j^\top G_{B_j}\le0$ on every column and $\le-1$ on each column touching a later row. On $E_j$ the later rows contribute zero. On $E_{j+1}$ their contribution against $y_{j+1}$ is nonnegative by the base conditions. Multiplying (3) or (4) by $v_j$ restricted to $L_j$ gives
$$
 |y_{j+1}|\le |v_j|\,|y_j|.
$$
For (4) use continuity of the nonpositive dual pairing on limits of nonnegative integer images. A bound on $|y_1|$ therefore bounds all $y$, the terminal integer vector, $b_h(y)$, $n$, $a$, and every integer form specifying $a\in H$.

All certificates and decompositions above use linear systems over $K$. The cutoff $r$ itself can be found by testing feasibility of a real unit-margin program between successive positive roots of the nonzero square minors of the augmented system, including the constant right side and coordinate constraints, since signs determine basis feasibility. The limiting problem is feasible by ONE. Try successive positive integer objective bounds until the first feasible cutoff. At each cutoff there are only finitely many discrete possibilities, each giving an ordinary linear program. Its finite minimum is in $K$ by elimination. This proves the computation claim.

## 3. Error estimates

**Lower bound.** For optimal counts $x_j$ grouped on $E_j$, put $q_j=h+1-j$, $Y_j=\delta^{q_j}x_j$ including $q_{h+1}=0$. All $Y_j$ stay bounded by the order and contraction estimates in ONE. Scaling the row constraints first by $\delta^{q_j}$ gives the base conditions up to $O(\delta)$. Scaling instead by $\delta^{q_j-1}$ on $L_j$ gives
$$
 A_j(\delta^{q_j-1}x_j)\ge b_j(Y)-O(\delta)\mathbf1.
$$
At $j=h$ the argument is integral and supplies (4) to the same tolerance. The discrete parameters are bounded by the argument for bounded lower bounds. This is a finite union of linear programs with fixed matrices and right sides perturbed by $O(\delta)$. Each infeasible unperturbed case remains infeasible for sufficiently small perturbations by a Farkas certificate. For each feasible case an optimal dual solution bounds the objective below by its optimum minus $O(\delta)$. Thus $\delta^hW\ge |Y_1|\ge c_r-O(\delta)$.

**Upper bound.** Fix an attaining solution including (3) and (4). Choose $w_h$ strictly positive on every coordinate of $A$ by adding a sufficiently small multiple of the positive kernel vector, preserving the strict inequalities on the free rows. Its coordinates on $D$ are zero. Take positive constants $k_j$ backwards so that, restricted to $L_j$,
$$
 N_{jj} k_j w_j+G_{j,j+1} k_{j+1}w_{j+1}\ge4\mathbf1,
$$
where the terminal perturbation is zero. Set $\eta=K_0\delta^{1/d}$ for a sufficiently large **fixed** constant $K_0$, and $y'_j=y_j+\eta k_jw_j$ with unchanged terminal vector.

Keep the terminal counts and for $j<h$ round up $\delta^{-q_j}y'_j+\delta^{1-q_j}z_j$. At $j=h$ use the fixed counts $n$ on $D$. On $A$ set $u=\delta^{-1}y'_{h,A}$ and round to an integer vector $u_0$. Since $Au=0$, the target $a-Au_0$ lies in a bounded part of $H$. By (2) add a signed integer correction to $u_0$ obtaining
$$
 \|x_{h,A}-u\|_\infty=O(\eta^{1-d}),\qquad
 \|Ax_{h,A}-a\|_\infty\le\eta.
$$
All counts are nonnegative when $K_0$ is large, since $u$ is bounded below coordinatewise by a positive constant times $\eta/\delta=K_0^d\eta^{1-d}$.

On each $L_j$, after scaling the margins by $\delta^{q_j-1}$, the leading term $\delta^{-1}A_jy'_j$ vanishes. The correction and the two next terms in (3) or (4) supply the required margin with $4\eta$ slack from the perturbation. The image approximation at $h$ loses at most $\eta$. All remaining errors are $O(\delta+\delta\eta^{1-d})$ because earlier rounded blocks have scaled count error $O(\delta)$ and the last block has error $O(\delta\eta^{1-d})$. This is at most another $\eta$ for sufficiently large $K_0$ and small $\delta$. On each $F_j$ the leading gain is at least a positive constant times $\eta/\delta$, which dominates the bounded other terms and the last-block rounding error $O(\eta^{1-d})$ by the same choice of $K_0$. All constants can be chosen independently of $K_0$ for $\eta\le1$. Trailing rows remain feasible by nonnegativity of $N$. The scaled total cost is $|y_1|+O(\eta)$, proving (1). ∎

## 4. Sharpness at any prescribed algebraic threshold

Fix a positive algebraic $r$, and first take $h=1$. The construction of [ONE, Theorem 6, Steps 1–2](ONE.md) gives strictly positive integer $d\times d$ matrices $D,E$ such that
$$
 M(\lambda)=D-\lambda E,\qquad
 M(r)w=0,\qquad v^\top M(r)=0,\qquad w,v>0.
$$
Here $E$ is invertible and $E^{-1}D$ is rationally similar to a companion matrix of the minimal polynomial of $r$. In particular $r$ is simple. We can choose $w_1=1$ and $w_1,\ldots,w_d$ a rational basis of $K$. Indeed one companion convention has eigenvector $(1,r,\ldots,r^{d-1})^\top$, and rational similarity and common nonzero scaling preserve independence.

For clarity, the cloning in ONE takes $b=s b_0$ copies per row and column, with $b_0\ge\max(D_{ij}+E_{ij})$. Each $b\times b$ block $(i,j)$ has exactly $sD_{ij}$ gains and $sE_{ij}$ losses in each row and in each column, on disjoint entries. Choose the cross-intersection property (7) of ONE so that the constructed array is a closure with all nontarget labels as rivals. The positive null vectors lifted constantly within blocks imply one charged round and threshold $r$.

**Aggregation.** For a word let $n$ be its $d$ column totals, adding the counts within each block. Summing the unit constraints over each block of rows and dividing by $s$ gives
$$
 M(\lambda)n\ge b_0\mathbf1. \tag{5}
$$
Conversely any real nonnegative totals satisfying (5) can be divided evenly within each block to give a feasible real word. Thus the real relaxation is exactly the aggregate problem. For $0<\delta=r-\lambda$ small,
$$
 M(\lambda)^{-1}=\frac1\delta\frac{wv^\top}{v^\top E w}+O(1)
$$
by the simple eigenvalue, or by isolating its projection in $(E^{-1}D-\lambda I)^{-1}E^{-1}$. In particular the inverse is strictly positive. The coordinatewise least aggregate solution $n^*=M(\lambda)^{-1}b_0\mathbf1$ and real optimum $R(\lambda)$ satisfy
$$
 n^*=\frac{c_0}{\delta}w+z+O(\delta),\qquad
 R(\lambda)=|n^*|,\qquad c_0>0.
$$

**Integer and real leading constants agree here.** By §1 the image $M(r)\mathbb Z^d$ is dense in the real image of $M(r)$. In the representation $M(r)=R_0[I\ Q]$, any integral row $u^\top[I\ Q]$ annihilates the correspondingly permuted $w$. Its rational independence forces $u=0$. This includes the rank-zero case directly. Now the real optimum split evenly over clones has expansion $x^*=\delta^{-1}y+z'+O(\delta)$ with $Gy=0$ and $Gz'+Ny=\mathbf1$. All coordinates in each block of $z'$ coincide. The image under $G$ of an integer vector constant within blocks with block values $p$ is $sM(r)p$ repeated within row blocks. Hence $Gz'$ is a limit of integer images. Every column belongs to $A$ in (4) because $G$ has a strictly positive kernel vector. Thus $y$ is feasible in the leading program with correction $Gz'$, and $c_r\le|y|$. The reverse follows from the real relaxation. Therefore
$$
 R(\lambda)=c_r/\delta+O(1).
$$

**A spacing bound for $d\ge2$.** Write $\|x\|_{\mathbb R/\mathbb Z}$ for distance to the nearest integer. There is $c>0$ such that
$$
 \max_{2\le j\le d}\|q w_j\|_{\mathbb R/\mathbb Z}\ge c q^{-1/(d-1)}
 \quad (q=1,2,\ldots). \tag{6}
$$
Take the trace-dual basis $w_j^*$ in $K$. For each embedding $\sigma$ of $K$ into $\mathbb C$,
$$
 \sum_j w_j \sigma(w_j^*)=[\sigma=\mathrm{id}].
$$
Indeed the two matrices with rows indexed by embeddings and columns given by the corresponding basis have transpose product equal to the identity by trace duality, hence also the reverse product with transpose. Let $p_1=q$ and choose $p_j$ nearest $q w_j$ for the others. If the left side in (6) is $\epsilon$, then $\xi=\sum_j p_j w_j^*$ is nonzero, of size $O(q)$ in the given embedding and $O(\epsilon)$ in all other embeddings. A fixed denominator clears the basis to algebraic integers. The norm is therefore bounded away from zero, proving (6).

**Unavoidable error.** Set $u=n_1^*$, increasing and unbounded as $\lambda\uparrow r$, by the simple pole with positive residue in $\delta$. Range over $X\le u\le 2X$, so $\delta\asymp X^{-1}$. Suppose an integer solution costs at most $R(\lambda)+E_0$ with $E_0=\rho X^{1-1/d}$ for a small fixed $\rho>0$. Write $f=M(\lambda)n-b_0\mathbf1\ge0$. By positivity and the inverse expansion, $n-n^*=M(\lambda)^{-1}f\ge0$ implies $|f|=O(\delta E_0)$ and $u\le n_1\le u+E_0$. The singular part of this difference is parallel to $w$. Subtracting $w_j$ times the first coordinate gives
$$
 n_j=w_j n_1+(z_j-w_j z_1)+O(\delta E_0+\delta)\qquad (2\le j\le d).
$$
Consequently the vector of phases $n_1(w_2,\ldots,w_d)$ modulo one lies within $C\rho X^{-1/d}$ of a fixed point for sufficiently large $X$. By (6), phases indexed by integers in $[X,3X]$ are separated in sup distance by at least $c'X^{-1/(d-1)}$. Packing cubes gives at most
$$
 C'\big(1+\rho^{d-1}X^{1/d}\big)
$$
candidate integers $n_1$. Each covers an interval of possible $u$ of length at most $E_0$. Their total length is at most $C'(\rho X^{1-1/d}+\rho^d X)$. All constants can be chosen independently of $\rho\in(0,1]$. For sufficiently small fixed $\rho$ and large $X$ the total is less than $X/2$. Hence on at least half the interval of $u$ the integer excess is greater than $E_0$. This proves sharpness for $d\ge2$ and $h=1$.

## 5. Every number of charged rounds

Use $h$ copies of the same clone block, each column losing on all rows of all strictly earlier groups exactly as in [ONE, Theorem 6, Step 3](ONE.md). The threshold and the marker-free realization persist, and the number of charged rounds is $h$. Each group faces a common right side equal to one plus $\lambda$ times the total count of all later groups.

For any common right side $a>0$ the real minimum in a group is $aR(\lambda)$ and the integer minimum lies between $aR(\lambda)$ and $aR(\lambda)+O(\delta^{-1})$, uniformly in $a$. Increase $a$ by a fixed amount exceeding $r$ times the column count and round the real minimizer up. Since earlier groups depend only on later total cost and their minima are nondecreasing in it, backward minimization is exact. Write $R_h$ for the total real minimum and $W_h$ for the integer one. Unrolling the affine real update $T\mapsto R(\lambda)+(1+\lambda R(\lambda))T$ and propagating the nonnegative rounding errors gives
$$
 W_h-R_h=
 (1+\lambda R(\lambda))^{h-1}(W_1-R(\lambda))+O(\delta^{-h+1}) \tag{7}
$$
for $h\ge2$. The last group alone has amplification of order $\delta^{1-h}$. Hence the leading term agrees with the real one, whose Laurent expansion has error $O(\delta^{-h+1})$ after its leading term. The lower bound from §4 proves sharpness for every $h$ at every prescribed $r$ of degree at least two.

**Degree one.** Now $r$ is positive rational and $R(\lambda)=c_r/\delta$ in a single block. Formula (1) gives $W_1-R=O(1)$. For the earlier blocks the error for right side $a$ is also $O(1)$ uniformly for $a\ge1$ in this special construction. Indeed $d=1$ makes all coordinates of the evenly split real optimum equal. Rounding their common value up increases the margin in every row, as its row sum is $s(D_{11}-\lambda E_{11})>0$. Thus (7) improves to a remainder $O(\delta^{-h+2})$. For $h=1$ take (7) as an identity with no remainder.

If the error in (1) were little-oh of $\delta^{-h+1}$, the Laurent expansion of $R_h$ and this improved (7) would force $W_1-R$ to approach a constant. This is impossible since $W_1$ is integral and $R=c_r/\delta$ sweeps all sufficiently large real values. In particular the sequences on which $R$ is integral and half-integral cannot have the same limiting difference. This proves sharpness for all $r,h$. ∎

## 6. Prescribing the coefficient as well

**Supplementary theorem.** The error exponent in (1) remains best possible when all three parameters are prescribed. More precisely, take **any** positive algebraic $r$, positive integer $h$ and $c\in K=\mathbb Q(r)$ permitted by the following table.
  
| Order | Allowed coefficient |
|---|---|
| $h=1$ | $c>1+r$, with equality permitted as well for rational $r$ |
| $h\ge2$ | $c>0$ |

There exists a closure with every other label a rival, having these exact parameters and
$$
 \limsup_{\delta\downarrow0}
 \delta^{h-1/d}\big|W(r-\delta)-c\delta^{-h}\big|>0. \tag{8}
$$
The classification and normalized construction are in [GAMES, §§1–2, 5–6](GAMES.md). For logical clarity the proof below uses only its matrix construction and parameters. It derives the prescribed leading term directly for those matrices. The arithmetic restriction in GAMES relies only on §§1–3 above.

**Diagonal groups.** Let $\theta=r/(1+r)$. For each group $j$ take the rational pair $D_j,Q_j$ of GAMES, normalized positive probability vectors $x_j,y_j$, and parameter $\mu_j=x_j^\top Q_j y_j$. The aggregate matrix is
$$
 M_j(\lambda)=D_j-\lambda(Q_j-D_j),\qquad
 s_j=x_j^\top(Q_j-D_j)y_j=\mu_j/(1+r).
$$
At $r$ the kernel vectors are $y_j,x_j$ on the right and left respectively. The simple nullity and $s_j>0$ give
$$
 M_j(r-\delta)^{-1}=\frac{y_jx_j^\top}{s_j\delta}+O(1).
$$
For example this follows by splitting domain and range along the kernel and image of $M_j(r)$ and inverting its nonsingular complementary block. The entries of $y_j$ form a rational basis of $K$. Use $b$ clones per coarse coordinate clearing all denominators as in GAMES. For the rational endpoint at $h=1$ use $Q_1=1$, $D_1=\theta$ with no blanks. All stated inverse and basis properties persist.

Let $R_j=\mathbf1^\top M_j(\lambda)^{-1}\mathbf1=(s_j\delta)^{-1}+O(1)$ be the single-group real cost for unit margins. This time the aggregate inequality (5) has right side $\mathbf1$ because the clone densities themselves equal $D_j,Q_j-D_j$. By the proof of §4 the least integer cost $I_j$ has leading constant $1/s_j$, and when $d\ge2$ along a sequence tending to the threshold
$$
 I_j-R_j\ge c'\delta^{-1+1/d}
$$
for some $c'>0$. That proof used only the inverse with positive rank-one residue, the basis property and the clone counts. It did not require the particular companion normalization of ONE.

**Couplings and total real optimum.** For $h\ge2$ use the strictly upper blocks of GAMES with constant rational win and loss densities $a_0,b_0$ and $\kappa_\delta=\lambda b_0-a_0>0$ near the threshold. Set $\kappa=r b_0-a_0$. Below the diagonal every entry is blank. For any word write $n_j$ for the vector of coarse counts in group $j$ and $T_j$ for the total count in groups $j$ through $h$, with $T_{h+1}=0$. Summing the constraints in a fixed coarse row over its $b$ clones and dividing by $b$ gives
$$
 M_j(\lambda)n_j\ge(1+\kappa_\delta T_{j+1})\mathbf1.
$$
This holds even when the original counts are entirely nonuniform. Every single clone column of an upper block has exactly the same two sign counts in that coarse row. Conversely uniform division of real counts within each coarse column realizes the aggregate constraints on every clone row, using the matching row counts. Hence the exact real optimum $\mathcal R_1$ is obtained recursively by
$$
 \mathcal R_{h+1}=0,\qquad
 \mathcal R_j=R_j+(1+\kappa_\delta R_j)\mathcal R_{j+1}.
$$
It is a rational function of $\lambda$ with leading term $\kappa^{h-1}\delta^{-h}/\prod_j s_j$. For every integer word the same recursion is a lower bound. In particular
$$
 W-\mathcal R_1\ \ge\
 \prod_{j=1}^{h-1}(1+\kappa_\delta R_j)\ (I_h-R_h). \tag{9}
$$

For completeness the real leading term is attained to relative $o(1)$ in the integer problem. In the last group take counts constant within each clone block. Such counts with cost $(1+o(1))R_h$ exist by the same density argument as in §4 applied directly to the $d$ common count variables. Indeed the reduced constraints are $b M_h(\lambda)z\ge\mathbf1$, and the unit real optimum has expansion $\delta^{-1}y+z'+O(\delta)$ with strictly positive $y$ and $M_h(r)y=0$. For fixed $\epsilon>0$ round $(1+\epsilon)\delta^{-1}y$ to integers. Its image under $bM_h(r)$ stays bounded. By (2) and density in the real image, a bounded signed adjustment brings that image within $\epsilon/2$ of $bM_h(r)(1+\epsilon)z'$. This gives strictly positive counts and unit margins for small enough $\delta$. Let $\epsilon$ decrease to zero. At each earlier step, for the common demand $1+\kappa_\delta T_{j+1}$ use the even real split after increasing the demand by a fixed rounding allowance, then round up. The cost error at that step is $O(\delta^{-1})$ and its amplification through earlier groups makes it at most $O(\delta^{-h+1})$. Thus the overall leading coefficient is the one displayed above.

For $h=1$ set $\mu_1=(1+r)/c$. For $h\ge2$ fix $\mu_2,\ldots,\mu_h$ rational in $(0,1)$ and take the rational densities so that $\kappa>0$ is small enough for
$$
 \mu_1=\frac{(1+r)^h\kappa^{h-1}}{c\prod_{j=2}^h\mu_j}\in(0,1).
$$
The prescribed coefficient follows. As in GAMES the separation in the first coarse row ensures a realization with all other labels as rivals.

**Sharpness.** When $d\ge2$, (9) and the single-group lower sequence give excess of order at least $\delta^{-h+1/d}$. All lower Laurent terms of $\mathcal R_1$ are $O(\delta^{-h+1})$, proving (8).

When $d=1$, each group has one coarse coordinate and $R_j=1/(s_j\delta)$ exactly. Choose a sequence with $R_h=bk$ for integer $k\to\infty$. The final group then attains the real cost with equal integer counts on every clone. Work backwards keeping the counts uniform in each earlier group, rounding its common real coordinate up at an extra cost less than $b$. This preserves margins since the within-group row sum is positive. Therefore $\delta^{h-1}(W-\mathcal R_1)\to0$ on this sequence, including exact equality when $h=1$. On a second sequence with $R_h=bk+1/2$, integrality forces $I_h-R_h\ge1/2$. Formula (9) now gives a strictly positive lower limit for the same scaled difference. The scaled Laurent term $\delta^{h-1}(\mathcal R_1-c\delta^{-h})$ has a common finite limit on both sequences. Hence both sequences cannot give zero after subtracting only the leading term. This proves (8). ∎

## 7. Comparisons and boundaries

The real relaxation is a parametric linear program. A real optimum near the threshold can be selected from finitely many rational basis functions. The discrete term in (1) comes from integer count corrections. For the analytic input, [Maksimova, Theorem 2](https://arxiv.org/pdf/2405.07051#page=2) gives the linear-form transference implication used in (2), and [Fukshansky, German and Moshchevitin](https://publications.mfo.de/bitstream/handle/mfo/1316/OWP2017_28.pdf?isAllowed=y&sequence=1) give related effective algebraic estimates. The number-field norm arguments and Kronecker approximation are classical. The positive pencil construction used for sharpness is discussed in [ONE, §6](ONE.md) alongside [Asadi and Chatterjee, §§5–6](https://arxiv.org/pdf/2609.11583#page=9). The claims to examine further are the combination with the charged-layer limit, the finite enumeration for $c_r$, and the matching examples at every admissible $(r,h,c)$. This note does not identify the optimal error rate of each individual matrix. Some have smaller remainders.

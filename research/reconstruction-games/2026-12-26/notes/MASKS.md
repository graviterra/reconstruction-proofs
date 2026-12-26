# The price of rapid absorption changes at degree four

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Written research note

Let $\alpha$ be an irrational real algebraic number of degree $m\ge3$. Give each player exactly $m$ actions in a deterministic recursive game with one live state and rational absorbing rewards. We ask for full-support stationary equalizers, each forcing continuation probability at most $\eta$ against every pure opposing move. Write $Q$ for the zero-one absorption mask, $B$ for the reward matrix with zero at every continuation, $G=B-\alpha Q$, and $H=\max|G_{ij}|$. The row and column equalizers are probability vectors $x,y$ satisfying $x^TG=0$ and $Gy=0$. The geometric tail justifies the game interpretation directly.

**Theorem.** As $\eta\downarrow0$, the infimum of $H$ at this minimal action count is
$$
\begin{cases}
\Theta_\alpha(1/\eta),&m=3,\\
\Theta_\alpha(1),&m\ge4.
\end{cases}
$$
In the second case there is a fixed mask for each degree, independent of $\alpha$ and $\eta$. It has just one more continuing pair than the mask of [SMALL, §5](SMALL.md). That one extra pair changes the order of growth. The constants may depend on the algebraic number. In particular this is not a construction with a common binary reward alphabet.

## 1. Why a full-degree mask has to be invertible

For small $\eta<1/m$ at least one row and one column are all ones. Indeed a row containing a zero can carry at most $\eta$ row probability and likewise for columns.


Take $k=\operatorname{rank}G$. A nonsingular $k$-minor has some extension by one row and column whose determinant as a pencil in $t$ has a nonzero derivative at $t=\alpha$. Indeed in block coordinates pivot on that minor. The remaining Schur complement vanishes at $\alpha$. Its derivative is $-L Q R$, where $L=(-G_{21}G_{11}^{-1},I)$ and $R=\binom{-G_{11}^{-1}G_{12}}{I}$. The rows of $L$ and columns of $R$ span the left and right kernels. Since $x^T Q y>0$, some derivative entry is nonzero. The corresponding extended minor is its Schur entry times the pivot determinant. For $k=0$ take a nonzero entry of $Q$. This gives a nonzero rational polynomial vanishing at $\alpha$ of degree at most $k+1$. Hence $k=m-1$, and $\det(B-tQ)$ has degree $m$. In particular $Q$ is invertible. This proof also works for any square size with $m$ replaced by the degree in the lower bound.

There is exactly one all-ones row and one all-ones column, since repetitions contradict invertibility. Move them to the first positions and put $n=m-1$. Write
$$Q=\begin{pmatrix}1&\mathbf1^T\\ \mathbf1&J_n-U\end{pmatrix}.$$
Here $U$ is an invertible binary $n$-square matrix by row subtraction. No row or column of $U$ consists of ones. Otherwise a row or column of $Q$ has a single absorbing entry, whose rational reward would have to equal $\alpha$ by the opposite full-support equalizer. For $n=2$, these conditions force $U$ to be a permutation matrix.

Write $\beta_1,\ldots,\beta_n$ for the other conjugates and $\tau=\sum_j(\beta_j-\alpha)$. It is nonzero, since $m\alpha$ is irrational and the trace of $\alpha$ is rational. Because the degree is full, $\operatorname{tr}(Q^{-1}G)=\tau$. Finitely many masks therefore give a positive lower bound on $H$ depending only on $\alpha$.

For $U=I$, the bottom-right block of $Q^{-1}$ is $-I$ and the same block of $G$ has zero diagonal. Thus the trace uses only the first row and column of $G$. Their entries have magnitude at most $n\eta H/(1-n\eta)$ by the two equalizer equations, because every nonfirst action has probability at most $\eta$. This proves the inverse-linear lower bound for this mask, including all possible masks in degree three after permutations. [SMALL](SMALL.md) gives the matching upper bound.

## 2. A mask with one extra continuation

Let $n\ge3$, choose $U=I+E_{12}$ and keep the same block convention. The following is a bounded real model at the limit of rapid absorption. We will perturb it to get positive equalizers and then enforce rationality.

Put $\delta_j=\beta_j-\alpha$ and $p(s)=\prod_j(s-\delta_j)$. For an $n$-square real matrix $C$ supported away from the ones of $U$, define
$$ G_0=\begin{pmatrix}0&0\\0&C\end{pmatrix},\qquad Z=-U^{-1}C.$$
The lower block of $Q^{-1}G_0$ is $(0,Z)$ and its first row is $(0,-\mathbf1^T Z)$. We construct $Z$ with characteristic polynomial $p$ such that $UZ$ vanishes on the ones of $U$. Take its first two rows to be
$$
(\tau,0,a,0,\ldots,0),\qquad
(-\tau,0,b,0,\ldots,0).
$$
For $3\le j<n$ put a single 1 in column $j+1$ of row $j$. Put $(c_1,\ldots,c_{n-1},0)$ in the last row. The required zeros hold. Take $a\ne0,\ a+b\ne0$.

**Polynomial assignment.** In the eigenvector equations at $s$ normalize coordinate 3 to 1. Away from $0,\tau$ the other coordinates are
$$
 z_1=\frac{a}{s-\tau},\qquad z_2=\frac{b-\tau z_1}{s},\qquad
 z_j=s^{j-3}\quad(3\le j\le n).
$$
Elimination or a determinant expansion gives
$$
 \det(sI-Z)=s(s-\tau)\left(s^{n-2}-\sum_{j=1}^{n-1}c_j z_j\right).
$$
The coefficient polynomials for $c_1,c_2$, up to sign, are $as$ and $b(s-\tau)-\tau a$. They span constants and linears. The remaining ones have successive degrees 2 through $n-2$. Thus the last row uniquely assigns the lower coefficients. Varying $\tau$ in the first two rows as an additional parameter assigns the trace as well. The Jacobian in these $n$ parameters is invertible.

We also require a nonzero coordinate sum of each $Z$-eigenvector. No $\delta_j$ equals $\tau$. Otherwise $\beta_j=\operatorname{Tr}(\alpha)-(m-1)\alpha$. Iterating an automorphism of the splitting field sending $\alpha$ to $\beta_j$ would produce a finite orbit under this affine map of slope $-(m-1)$, whose only periodic point is its rational fixed point. This contradicts irrationality. Now
$$
 \mathbf1^T z=\frac{a+b}{s}+\sum_{j=0}^{n-3}s^j.
$$
Choose $a+b$ avoiding zero and the finitely many forbidden values at the conjugate differences before assigning the last row. Consequently every right eigenvector of $\alpha I+Q^{-1}G_0$ has nonzero first coordinate. For a nonzero difference it is proportional to $(-\mathbf1^T z,z)$, and for the zero difference it is the first unit vector.

## 3. Turn on the small probabilities and keep the roots

For $e>0$ take unnormalized target laws $(1,e\mathbf1)$ on both sides. Write $u=e\mathbf1$ and
$$
 G_e=\binom{-u^T}{I}C\,(-u,\ I).
$$
It has the required two null vectors, and all forced zeros remain in its bottom-right block $C$. The nonzero spectrum of $Q^{-1}G_e$ comes from the $n$-square matrix
$$
 (-u,\ I)Q^{-1}\binom{-u^T}{I} C,
$$
which at $e=0$ is $Z$. By the invertible Jacobian above and the real implicit function theorem, vary the trace parameter and last-row parameters continuously near $e=0$ so this smaller characteristic polynomial stays exactly $p$. The entries stay bounded. The first coordinate property persists by simple spectrum. Take $e$ so small that the continuation probabilities are strictly less than $\eta$, e.g. $2e<\eta$, since each action loops against at most two actions.

For completeness, $T=\alpha I+Q^{-1}G_e$ now has the prescribed simple spectrum. The condition that $QT$ vanish at every loop is rational linear in each column separately and imposes no condition on its first column. Approximate all other columns rationally within their constraint subspaces, then solve for the first column to restore the exact characteristic polynomial. This is possible by [SMALL, equation (11)](SMALL.md). Indeed the first-column variation $h$ changes the polynomial by $-e_1^T\operatorname{adj}(sI-T)h$, which is injective by evaluating at the simple eigenvalues and using the nonzero first coordinates. Thus it is an isomorphism. It stays so under approximation and the restored first column is rational and close to the original one. This makes $B=QT'$ rational for the perturbed matrix $T'$. The strict probability and sign conditions persist for sufficiently close approximation at each fixed $e$. Boundedness is uniform as $e$ decreases by choosing perturbations of norm at most one.

This proves the second case and the theorem. The simple spectrum also forces uniqueness of the optimal strategies on live histories by [GAMES, §4](GAMES.md). Padding the minimal polynomial by distinct rational linear factors up to degree four is allowed. A new rational root cannot equal the sum of all four roots minus three times the irrational target, and the finite-orbit argument still handles the true conjugates. No bit bound is asserted for this perturbation argument.

## 4. One extra action removes every positive lower bound

The following generalizes the quadratic construction in [SMALL, §7](SMALL.md). Here $m$ denotes the algebraic degree, including $m=2$.

**Localization theorem.** Given any irrational real algebraic $\alpha$ and any $\rho,\eta>0$, there is a rational deterministic recursive game on $m+1$ actions per side with all these properties simultaneously.

* The value is exactly $\alpha$, and **every absorbing reward** lies in $(\alpha-\rho,\alpha+\rho)$.
* The only continuing pairs are the last $m-1$ diagonal cells.
* Each player has a unique optimal strategy on feasible live histories. It has full support and makes the conditional continuation probability below $\eta$ against any opponent.

Both sides need at least $m+1$ actions to permit arbitrarily small $\rho$ with positive equalizers, even if the other side has arbitrarily many actions. Indeed if one side has at most $m$ actions, the rectangular version of the minor argument in §1 forces a size-$m$ minor with a full-degree determinant and an invertible restricted mask. The trace bound applies on that minor independently of support there. Section 8 of [SMALL](SMALL.md) supplies the lower bound of $m-1$ continuing pairs. Thus even the number of exceptional cells is minimal.

### The auxiliary coordinate

Begin on $m$ actions with $n=m-1$, $U=I_n$ and $Q$ as in §1. Duplicate the first action on each side, so both of its copies are universally absorbing. In dimension $m+1$ choose a rational change of coordinates $S$ with columns the average of these two unit vectors, then the other $n$ unit vectors, then half the difference of the first two. This maps abstract strategy coordinates to physical ones. The transformed absorption mask is $\operatorname{diag}(Q,0)$. A transformed centered matrix of the form
$$
 \begin{pmatrix}G+fg^T/l & f\\ g^T & l\end{pmatrix},\qquad l\ne0, \tag{A}
$$
has Schur complement $G$. A null probability direction $y$ for $G$ lifts to $(y,-g^Ty/l)$ and a left direction $x$ lifts to $(x,-f^Tx/l)$. If each last entry in absolute value is less than the corresponding first entry, the physical strategies are positive provided the original strategies were positive. Centered physical entries are obtained by multiplying (A) on the left by $S^{-T}$ and on the right by $S^{-1}$. Thus all physical errors are small if all entries of (A) are small. Every loop uses an unchanged coordinate on each side.

### A nearly rank-one centered matrix

At the limit of concentrated equalizers take $G_0=\operatorname{diag}(0,C)$, with $C=-Z$. Choose the first $n-1$ rows of $Z$ with a single entry $a>0$ in column $j+1$ of row $j$. The last row is free. Prescribe the roots $\delta_j=\beta_j-\alpha$ as before. The characteristic polynomial with last row $(c_1,\dots,c_n)$ is
$$
 s^n-\sum_{j=1}^n c_j a^{n-j}s^{j-1}.
$$
Hence the assignment is invertible even for arbitrarily small $a>0$. For $n=1$ there are no upper rows and just one last entry. At each $\delta_j$ the right eigenvector has entries $1,\delta_j/a,\ldots,(\delta_j/a)^{n-1}$. Its sum is nonzero if $a$ is sufficiently small, since $\delta_j\ne0$. As in §2 the resulting $T=\alpha I+Q^{-1}G_0$ has the required first-coordinate property.

Replace $G_0$ by $G_e$ as in §3, allowing just the last row of $C$ to vary to retain the spectrum. Here $G_e$ is an **effective** matrix. Its last diagonal entry is allowed to be nonzero. The invertible coefficient map at zero gives the necessary continuous perturbation by the implicit function theorem. As $e\to0$ the two unnormalized null directions are $(1,e\mathbf1)$ and all but the last row approach entries of magnitude at most $a$. Other than its last entry the diagonal of $C$ is zero.

Let $L_e^T$ be the full last row of $G_e$, and $e_m$ the last unit vector in the coarse space. Set
$$
 f=t e_m,\qquad g^T=-l L_e^T/t.
$$
Then $G_e+fg^T/l$ is exactly $G_e$ with the last row erased. **All physical loop entries are now zero.** Also $g^Ty=0$ and $f^Tx=te$ for the unnormalized null directions. Choose parameters in this order. Take $a$ and $t>0$ sufficiently small, then $l>0$ sufficiently small compared with $t$ and the fixed bound on the last row near $e=0$. Finally take $e>0$ sufficiently small that $te/l<1/2$, the first-coordinate property persists, and the continuation probabilities are strictly less than $\eta$. Every entry of (A) can in this way be made small enough to give the strict reward window after the fixed transformation. The large coefficients in the last row create no obstruction because $l$ is chosen after them.

### Exact rational rewards

The real construction specifies the **uncentered** transformed rewards
$$
 \begin{pmatrix}D& f\\g^T&l\end{pmatrix},
 \qquad D=\alpha Q+G_e+fg^T/l .
$$
Approximate $f,g,l$ rationally and approximate all but the first column of $D$ rationally, keeping its prescribed loop zeros. The effective uncentered matrix is now $D-fg^T/l$. Its first column is still free. Solve for that column so that $Q^{-1}(D-fg^T/l)$ has the exact monic minimal polynomial of $\alpha$. This is the rational first-column restoration of §3 with the invertible factor $Q^{-1}$. Then recover the first column of $D$ rationally. All changes can be made arbitrarily small. Transforming back gives a rational physical reward matrix with all loop zeros intact.

At $\alpha$ the effective pencil has nullity one by simple spectrum. The enlarged centered pencil has nullity one by its invertible scalar corner. Its two lifted strategies remain positive by continuity, and the strict bounds on rewards and continuation probabilities persist. Equalization and uniqueness now follow by [GAMES, §4](GAMES.md). ∎

Thus for an algebraic target in $(0,1)$ we may insist on rational absorbing rewards strictly inside that same interval, concentrated arbitrarily tightly around the target. This is a different constraint from requiring only the two terminal values 0 and 1.

## 5. The lower bounds apply beyond equalizer constructions

Take the recursive convention in [SMALL, §8](SMALL.md), with zero reward until absorption. Suppose the smaller menu has size $m$, the degree of the irrational value. The discounted determinant from that section must be a size-$m$ minor. Its first nonzero coefficient in the discount parameter **must have order zero**. In fact at the value variable $z=0$ the determinant is a scalar $(1-\lambda)^m$ times the determinant of the restricted reward matrix, or just that determinant when the absorbing reward is paid already on the transition. If its order in $\lambda$ were positive, its first nonzero polynomial in $z$ would vanish also at zero. This is impossible for a nonzero polynomial of degree at most $m$ with a root of degree $m>1$. Thus a restricted undiscounted determinant has full degree and the trace obstruction in §1 applies. In particular the $m+1$ necessity in §4 holds even without assuming equalizers.

When both menus have size $m$, this also forces positive equalizers. Indeed the discounted kernels from §8 use every row and column. Take limits of the two null probability vectors along a subsequence. They give nonnegative null vectors at the limit. The full determinant is proportional to the minimal polynomial, hence has simple root and invertible absorption mask. Each null probability vector has rationally independent coordinates, since the right vector is an eigenvector of $Q^{-1}B$ and the left vector of $BQ^{-1}$, and multiplication by $\alpha$ preserves the rational span of its entries. Thus no entry vanishes. Positive equalizers force a geometric absorption tail against every opponent since every row and column has an absorbing cell. Uniqueness on live histories follows from nullity one. This explains why the minimal-square conclusions in §§1–3 control the whole recursive model at full algebraic degree.

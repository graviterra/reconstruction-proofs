# Exact action counts for deterministic recursive absorbing games

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra · 25 December 2026

**Main result (Section 5).** The smallest number of actions needed on each side for degree *m* is one for rational values, three for quadratic irrationals, and exactly *m* in every degree at least three. The upper bounds use deterministic transitions and zero payoffs before absorption, with polynomial bit length. For degrees at least three, the game has a single absorbing diagonal pair and absorbs at every unequal pair.

Written proof. No formal replay, submission, or priority claim.

**Theorem 1.** Every real algebraic number \(\alpha\) of degree \(m\ge2\) over the rationals is the uniform and limiting discounted value of a rational deterministic recursive absorbing game with **\(m+1\) actions per player**. Every equal-action pair continues with payoff zero. Every unequal pair immediately absorbs at a rational payoff. Both players have full-support stationary strategies each of which ensures expected terminal payoff exactly \(\alpha\) against every opponent and forces a geometric tail for absorption time. The rational data have bit lengths polynomial in the degree and the bit height of the primitive minimal polynomial. For rational values one absorbing action suffices.

This addresses the deterministic question posed in [Asadi and Chatterjee, *Values of Absorbing Recursive Games Express All Real Algebraic Numbers*, §8, p. 21](https://arxiv.org/pdf/2609.11583#page=21). They obtain degree-exact size with stochastic transitions. Here the deterministic mask is fixed by dimension alone. The game permits perpetual continuation if both players choose the same fixed action forever. This distinction is essential because strict deterministic absorption at every pair reduces the problem to a one-shot rational matrix game.

## 1. A certificate and a short construction with twice the degree

For a deterministic absorption mask \(Q\) with entries zero or one, let \(B\) contain the absorbing payoffs and have zeros at nonabsorbing pairs. Suppose
\[
           (B-\alpha Q)u=0,\qquad z^T(B-\alpha Q)=0,\qquad u,z>0.   \tag{1}
\]
If no row or column of \(Q\) vanishes, the normalized strategies \(u\) for the column player and \(z\) for the row player each force a conditional absorption probability bounded below by some \(\epsilon>0\) at every unabsorbed history. Fresh randomization is used at each simultaneous move. Against any opponent, (1) gives conditional mean payoff \(\alpha\) whenever absorption occurs at that stage. Thus absorption time \(T\) has tail bounded by \((1-\epsilon)^n\) after \(n\) stages and the expected terminal payoff is \(\alpha\). Uniformly against all opponents, the expected \(n\)-stage average differs from this by at most a constant times \(1/(n\epsilon)\), by bounding the missing initial payoffs by the maximum absolute absorbing payoff times \(T/n\). For normalized geometric discount weights \(\delta(1-\delta)^{s-1}\), the analogous bound is a constant times \(\delta/\epsilon\). Using each player in turn proves the value statements.

A short proof with \(2m\) actions gives a useful comparison. Let \(C_0\) be the rational companion matrix for \(\alpha\). A real similarity can give it right and left eigenvectors at \(\alpha\) both proportional to the all-ones vector, by mapping the eigenline and an invariant complementary hyperplane to the constant and zero-sum spaces. Simplicity of the root guarantees this decomposition. Approximate the change of basis by an invertible rational one, obtaining a rational matrix \(C\) with right eigenvector \(v>0\) and left row \(l^T\) such that \(l^T R^{-1}>0\), where \(R=(I+J)/2\) and \(J\) is all ones. This holds by continuity since \(\mathbf1^T R^{-1}>0\).

Use actions \((i,b)\) for \(b=0,1\). Absorb whenever the indices agree or the bits agree, with payoff \((RC)_{ij}/R_{ij}\). Splitting each player's mass equally between its two bits makes the effective absorption probability \(R_{ij}\) against *each* opposing bit. The effective centered matrix is \(R(C-\alpha I)\), giving (1) after splitting the right vector \(v\) and left row \(l^TR^{-1}\). This already proves universality without any dependence of action count on coefficient denominators.

## 2. A fixed mask with only one extra action

In the rest of the proof \(Q=J-I\) has size \(m+1\). The notation \(\mathbf1\) below denotes a column of \(m\) ones. Fix a positive rational vector \(a\in\mathbb Q^m\), put \(b=\mathbf1+a\), and take a rational matrix \(C\) similar to \(C_0\). Set
\[
 D=(\mathbf1 b^T-I)C,\qquad f_i=D_{ii}/a_i,\qquad
 B=\begin{pmatrix}D-f a^T&f\\ \mathbf1^T C&0\end{pmatrix}.          \tag{2}
\]
The diagonal of \(B\) is zero. Write \(E=C-\alpha I\), \(d=f-\alpha\mathbf1\). Then
\[
 B-\alpha Q=
 \begin{pmatrix}
 (\mathbf1 b^T-I)E-da^T&d\\ \mathbf1^TE&0
 \end{pmatrix},\qquad
 d_i=\frac{[(\mathbf1b^T-I)E]_{ii}}{a_i}.                         \tag{3}
\]
Let \(Ev=0\) and \(l^TE=0\). A right null vector of (3) is \((v,a^Tv)\). A left null vector is \((y,\eta)\) provided
\[
 Y=\mathbf1^Ty,\qquad y=Yb+\eta\mathbf1-l,\qquad y^Td=0 .
\]
These equations reduce to two scalar unknowns,
\[
 \begin{pmatrix}
 \mathbf1^Tb-1&m\\ b^Td&\mathbf1^Td
 \end{pmatrix}
 \binom{Y}{\eta}=\binom{\mathbf1^Tl}{l^Td}.                        \tag{4}
\]
We first construct a **real** similarity with \(v,y,\eta>0\) and invertible (4). An arbitrary sufficiently close rational change of basis then works by continuity. In particular we approximate the similarity matrix before conjugating \(C_0\), preserving the eigenvalue exactly.

## 3. Choosing the real similarity

### Degree two

Take
\[
 a=(1,4)^T,\quad b=(2,5)^T,\quad v=(14,1)^T,\quad l=(6,9)^T.
\]
Choose the real similarity sending the right eigenline to \(\mathbb Rv\) and its invariant complement to \(\ker l^T\). This is possible since \(l^Tv\ne0\). Then \(E=c(9,-6)^T(1,-14)\) for some nonzero \(c\), by its two kernels and its rank. Formula (3) gives \(d=c(-21,21)^T\). In (4) the determinant is \(-126c\ne0\), and the solution gives \(y=(1/2,1/2)^T,\ \eta=9/2\).

### Degree at least three

Take
\[
 a=(1,\ldots,1,2)^T,\quad b=\mathbf1+a,\quad v=\mathbf1,\quad l=b,
 \qquad \tau=\operatorname{tr}(C_0)-m\alpha .
\]
We have \(\tau\ne0\) since \(\alpha\) is irrational. We require a real similarity attaining these eigenvectors and the additional identity
\[
                              E_{mm}=2\tau .                     \tag{5}
\]
Indeed \(b^TE=0\) implies \(d_i=-E_{ii}/a_i\). Equation (5) gives \(\mathbf1^Td=0\) and \(b^Td=-\tau\). The determinant in (4) is \(m\tau\ne0\), and its solution gives \(y=\mathbf1/m,\ \eta=1/m\).

To prove (5), take the companion convention with ones on the superdiagonal and the negatives of the lower monic polynomial coefficients in the last row. Thus
\[
 v_0=(1,\alpha,\ldots,\alpha^{m-1})^T,\qquad C_0v_0=\alpha v_0 .
\]
Let \(l_0^T\) be its left eigenvector normalized by \(l_0^Tv_0=1\). Take the source basis \(U\) consisting of \(v_0\) followed by
\[
                 e_j-v_0(l_0)_j,\qquad 2\le j\le m.
\]
These latter vectors form a basis of \(\ker l_0^T\), since the first coordinate of \(v_0\) is one. In this basis \(C_0-\alpha I\) is the direct sum of zero and an \((m-1)\)-square block \(H\). The coordinate of any vector \(z\) along the basis vector corresponding to \(e_j\) is \(z_j-(v_0)_j z_1\). Applying this to \((C_0-\alpha I)e_3\) gives \(H_{12}=1\).

Take a target basis \(V\) consisting of \(v\), then \(w=e_m-v b_m/(b^Tv)\), then a basis of \(\ker b^T\) with last coordinate zero, for example \(e_j-e_1\) for \(2\le j\le m-1\). Write \(\rho=w_m=(2m-2)/(2m+1)>0\). In the complementary block take the shear
\[
       L=I+t e_2 e_1^T,\qquad t=2\tau/\rho-H_{11}.
\]
Conjugating \(C_0\) by \(S=V\operatorname{diag}(1,L^{-1})U^{-1}\), i.e. putting \(C=SC_0S^{-1}\), replaces the complementary block of \(C_0-\alpha I\) by \(L^{-1}HL\). Its first diagonal entry is \(H_{11}+tH_{12}=2\tau/\rho\). Since \(e_m=w+v b_m/(b^Tv)\), and the other complementary basis vectors have zero last coordinate, this gives (5). The target eigenvectors are \(v,b\) as required.

This completes the real construction. For a rational matrix \(S'\) sufficiently close to \(S\), use \(C=S'C_0(S')^{-1}\), right vector \(S'v_0\), and left row \((l^Tv)l_0^T(S')^{-1}\) in (2)–(4). At \(S'=S\) these vectors are exactly \(v,l\) with the target normalization, also in degree two when we take \(S=VU^{-1}\) for \(V=[v,(9,-6)^T]\). Positivity and the nonzero determinant persist. Equations (1)–(4) prove the theorem except for the bit bound.

## 4. Polynomial bit length

Let \(F\in\mathbb Z[t]\) be the primitive minimal polynomial with leading coefficient \(a_m>0\), and let \(h=\lceil\log_2(2+\max |a_i|)\rceil\). Below, “bounded” means bounded in absolute value by \(2^{\mathrm{poly}(m,h)}\), with an absolute polynomial. Products of polynomially many bounded factors remain bounded.

All roots are bounded by \(1+2^h\) by comparing the leading term to the sum of lower terms. Since the roots are distinct, the nonzero integer discriminant
\[
                  a_m^{2m-2}\prod_{j<k}(\alpha_j-\alpha_k)^2
\]
has absolute value at least one. Bounding the other factors gives bounded inverses of all nonzero root differences and hence of \(F'(\alpha)\). Also \(1/\tau\) is bounded. To see this, evaluate \(F\) at the rational number \(s=\operatorname{tr}(C_0)/m\). Its nonzero absolute value is at least \((ma_m)^{-m}\). The derivative is bounded on the segment from \(s\) to \(\alpha\), so the mean value theorem gives the assertion.

The entries of \(l_0\) are the coefficients, in ascending order, of \(F(t)/((t-\alpha)F'(\alpha))\). This polynomial evaluates to one at \(\alpha\) and zero at the other eigenvalues, proving the left-eigenvector statement by the Vandermonde basis. Thus \(U,U^{-1}\) have bounded entries by the coordinate formulas above. The rational \(V\) and its inverse are bounded by the explicit basis and minors. The shear and inverse are bounded. Consequently \(S,S^{-1},C,E,d\) are bounded, and the inverse of (4) is bounded as well. In degree two \(\operatorname{tr} E=93c=\tau\), so \(1/c\) is bounded.

Round \(S\) entrywise to dyadic rationals with error \(2^{-P(m,h)}\), where \(P\) is a sufficiently large polynomial. To make the continuity assertion quantitative, a perturbation of an invertible matrix \(A\) by \(R\) with \(\|A^{-1}\|\|R\|\le1/2\) changes its inverse by norm at most \(2\|A^{-1}\|^2\|R\|\), by summing the geometric series. Apply this first to \(S\), then to (4). Between these inversions, the operations in (2)–(4) and the eigenvector transport are fixed-depth sums and products of bounded matrices and vectors of dimension at most \(m+1\). Their perturbation amplification factors are bounded, by the product rule for differences. Thus polynomially many fractional bits suffice to change every desired positive coordinate by less than \(1/(2m)\). The original positive coordinates are at least \(1/m\).

Finally, the inverse of the dyadic rational matrix has polynomial bit length by the adjugate formula after clearing its common denominator. The rational products in (2) retain polynomial bit length. This proves an encoding-size bound without assuming unit-cost operations on algebraic numbers.


## 5. Exact degree from degree three onward

**Theorem 2.** For every real algebraic number \(\alpha\) of degree \(m\ge3\), **\(m\) actions per player suffice**. One can fix the same deterministic absorption pattern throughout each degree,
\[
               Q=J-\operatorname{diag}(0,1,\ldots,1).
\]
The two full-support stationary equalizers and the polynomial bit bound are retained. For the lower bound on each player separately, even with unequal action sets, use [Oliu-Barton, Proposition 3.3](https://arxiv.org/pdf/1810.13019#page=10), with the smaller number of pure stationary strategies equal to the smaller action count. The square-game conclusion also follows from [Asadi and Chatterjee, Corollary 1](https://arxiv.org/pdf/2609.11583). For degree two, three actions per player are necessary by [Oliu-Barton and Vigeral, *Absorbing games with irrational values*](https://doi.org/10.1016/j.orl.2023.09.006) and sufficient by Section 3.

The one absorbing diagonal pair frees a whole column for assigning the characteristic polynomial. This permits a different rationalization argument.

### Reduction to a smaller real matrix

Write \(n=m-1\ge2\). In this section \(\mathbf1\) and \(J_n=\mathbf1\mathbf1^T\) have dimension \(n\). Let \(\mu\) be the monic minimal polynomial, with roots \(\alpha,\beta_1,\ldots,\beta_n\), and put
\[
 \delta_j=\beta_j-\alpha,\qquad p(s)=\prod_{j=1}^n(s-\delta_j),\qquad
 \tau=\sum_j\delta_j.
\]
The polynomial \(p\) is real. As before \(\tau\ne0\) since the sum of all roots is rational and \(\alpha\) irrational.

We seek a real \(m\times m\) matrix \(T\) with characteristic polynomial \(\mu\), such that \(B=QT\) vanishes wherever \(Q\) does. The last condition is exactly
\[
               \sum_{i\ne j} T_{ij}=0\qquad (2\le j\le m).        \tag{6}
\]
In particular the first column is unrestricted. To enforce positive solutions of (1) at the same time, take a small real \(0<\epsilon<1/n\), and write
\[
 u=\epsilon\mathbf1,\quad w=(1-\epsilon)\mathbf1,\quad
 D=I-\epsilon J_n,\quad K=I+u w^T.
\]
For a real \(n\times n\) matrix \(H\), define
\[
   A=\binom{-w^T}{I},\qquad L=\begin{pmatrix}-u&I\end{pmatrix},
   \qquad T=\alpha I+AHL.                                       \tag{7}
\]
Then \(v=(1,u^T)^T\) is a positive right eigenvector of \(T\) at \(\alpha\). A left eigenvector is \(l^T=(1,w^T)\), and \(l^T=z^T Q\) for the positive vector
\[
                          z=(1-n\epsilon,\epsilon,\ldots,\epsilon)^T.
\]
The matrix \(Q\) is invertible by subtracting its first row from all others. Thus (1) holds for \(QT\).

Put \(F=DH\). Equation (6) says precisely that \(F\) has zero diagonal. Indeed the sum excluding its own row in a complementary column of \(A H\) is the corresponding entry of \(\epsilon\mathbf1^T H\) minus the diagonal entry of \(H\). Also \(LA=K\) and
\[
          Z=F K D^{-1}=D(HK)D^{-1}.
\]
The nonzero eigenvalues of \(T-\alpha I\) will therefore be the desired \(\delta_j\) if \(Z\) has characteristic polynomial \(p\). More explicitly each \(Z\)-eigenvector \(\psi\) gives the \(T\)-eigenvector \(A D^{-1}\psi\) at the shifted eigenvalue.

Since
\[
 (KD^{-1})^{-1}=I-bJ_n,\qquad
      b=\frac{\epsilon(2-\epsilon)}{1+n\epsilon(1-\epsilon)},
\]
we need only find \(Z\) with characteristic polynomial \(p\) and
\[
                    Z_{jj}=b\sum_k Z_{jk}\quad(1\le j\le n).      \tag{8}
\]
We then set \(F=Z(I-bJ_n)\), \(H=D^{-1}F\). Notice \(0<b<1/n\) and \(b\downarrow0\) as \(\epsilon\downarrow0\).

### A single scalar equation

Choose a nonzero real \(r\) and set \(c=r(1-b)/b\). Give the first \(n-1\) rows of \(Z\) diagonal entries \(r\), superdiagonal entries \(c\), and zeros elsewhere. These rows satisfy (8). Write its last row as \((z_1,\ldots,z_n)\), temporarily reusing the letter \(z\) for entries of this row. The characteristic polynomial is
\[
  (s-r)^{n-1}(s-z_n)-
          \sum_{j=1}^{n-1} z_j c^{n-j}(s-r)^{j-1}.               \tag{9}
\]
This follows by expanding the determinant on the last row. There is a unique real last row making (9) equal \(p(s)\), by comparing powers of \(s-r\). In particular \(z_n=\tau-(n-1)r\). At \(s=r+c=r/b\), (9) reads
\[
                    p(r/b)=c^{n-1}(r/b-\sum_j z_j).
\]
The sole pending condition (8) is therefore equivalent to
\[
      r\prod_{j=1}^n(1-b\delta_j/r)
                  =(1-b)^{n-1}(nr-\tau).                        \tag{10}
\]
At \(b=0\) the root \(r_0=\tau/(n-1)\) is nonzero and simple. By continuity and the change of sign on either side, all sufficiently small positive \(b\) admit real solutions near \(r_0\), tending to \(r_0\). Hence \(|c|\to\infty\).

In particular the eigenvectors of \(Z\) at \(\delta_j\) can be taken as
\[
       \psi_j=(1,t_j,\ldots,t_j^{n-1})^T,\qquad t_j=(\delta_j-r)/c .
\]
The first \(n-1\) eigenvector equations give this form and the last is (9). For sufficiently small \(\epsilon\), \(|t_j|<1/3\) for all \(j\). The first coordinate of \(A D^{-1}\psi_j\) is
\[
              -\frac{1-\epsilon}{1-n\epsilon}\sum_{k=0}^{n-1}t_j^k ,
\]
nonzero even for nonreal conjugates since the sum of the absolute values after the first term is less than \(1/2\). Also the first coordinate of \(v\) is one. Thus we have a real model satisfying (6) and possessing a full eigenbasis in which every vector has nonzero first coordinate.

### Rationalizing without moving a single root

Hold the last \(m-1\) columns of \(T\) fixed. Varying its first column by \(h\in\mathbb R^m\) changes the characteristic polynomial by exactly
\[
        -e_1^T\operatorname{adj}(sI-T)h .                         \tag{11}
\]
This is linear, by determinant multilinearity in that column. It maps onto all polynomials of degree at most \(m-1\). Indeed, for each root \(\gamma\) of \(\mu\), choose a right eigenvector \(x_\gamma\) just constructed, and let \(y_\gamma^T\) be its dual row in the inverse eigenbasis. At \(s=\gamma\),
\[
 \operatorname{adj}(\gamma I-T)=
                   \mu'(\gamma)x_\gamma y_\gamma^T .
\]
This follows by diagonalization. If (11) vanishes identically, \(y_\gamma^Th=0\) at every root since the derivative and first coordinate are nonzero. Hence \(h=0\), proving the isomorphism by dimension.

Approximate the last \(m-1\) columns by rational columns satisfying the linear equations (6), for instance by computing their first entries from all the others. The map (11) depends only on those columns and stays invertible. There is therefore a unique first column restoring \(\mu\) exactly. This column is rational by solving a nonsingular rational linear system, and it tends to the original first column by continuity. Call the resulting matrix \(T'\).

The eigenvectors at \(\alpha\) can be taken continuously near \(T\) among matrices with this same simple spectrum. Explicitly set
\[
 P(X)=\prod_{j=1}^n\frac{X-\beta_j I}{\alpha-\beta_j}.
\]
This is the real spectral projection onto the \(\alpha\)-eigenline for such \(X\). Use \(P(T')v\) on the right and \(l^T P(T')Q^{-1}\) on the left of \(Q(T'-\alpha I)\). At \(T'=T\) these are \(v,z^T\) from (7), both strictly positive. Positivity persists. The rational matrix \(B=QT'\) has exactly the required structural zeros and supplies (1). Here structural zeros refer to the positions required to be zero. An absorbing payoff may itself be zero.

### Bit bound for the exact-degree construction

Use the convention of Section 4. Choose \(\epsilon>0\) dyadic with polynomially many bits so small that \(n\epsilon<1/2\) and
\[
              nb\left(1+\max_j|\delta_j|/|r_0|\right)<1/100 .
\]
This is possible by the bounds there. On the interval with endpoints \(r_0/2,3r_0/2\), one has
\[
 \left|\frac{\prod_j(1-b\delta_j/r)}{(1-b)^{n-1}}-1\right|<1/10 .
\]
Indeed each factor differs from one by \(b|\delta_j/r|\) or \(b/(1-b)\), with the sum of these errors below \(4/100\). Expanding the product bounds the error by \(e^{4/100}-1\). Thus in the equation \(nr-\tau-r\prod_j(1-b\delta_j/r)/(1-b)^{n-1}=0\) the error from the limiting linear function is at most \(3|r_0|/20<|\tau|/2\), preserving opposite signs at the endpoints. Choose any such root \(r\). The same smallness condition ensures \(|t_j|<1/3\).

All of \(r,c,\epsilon\) and their reciprocals are bounded. The entries of the last row in (9) are bounded by expanding \(p\) about \(r\) and dividing by powers of \(c\). Hence \(T\) and the displayed eigenvectors are bounded, with their first coordinates bounded away from zero by \(1/2\). The inverse linear map of (11) has bounded norm as well. For a prescribed polynomial change \(g\), the solution is
\[
             h=-\sum_{\mu(\gamma)=0}
                    \frac{g(\gamma)x_\gamma}{\mu'(\gamma)(x_\gamma)_1}.
\]
The factors are bounded for unit coefficient norm by the root and derivative bounds of Section 4.

Perturbing the complementary columns changes both the characteristic coefficients and the matrix in (11) by at most the perturbation norm times a bounded factor. This follows by expanding minors into at most \(m!\) products with at most \(m\) factors and telescoping their differences. The same estimate holds for the projection polynomial. Thus the inverse perturbation estimate of Section 4 ensures that rounding these columns to a sufficiently fine dyadic grid of polynomial bit length, enforcing (6), then solving for the first column preserves positivity. The positive coordinates before perturbing are at least \(\epsilon\). The rational linear system for the first column has polynomial bit length by the same minor expansions and denominator clearing. Its solution and the final payoffs therefore have polynomial bit length. This finishes Theorem 2.


## 6. The price of near-immediate absorption

The single mask of Section 5 also works for quadratic irrationals, using the cubic polynomial \(\mu(s)(s-a)\) where \(a\) is any rational number. The proof only needs distinct roots, an irrational target, and a rational polynomial. The determinant and coefficient estimates in Section 4 still apply after clearing denominators, taking for the trace bound the distance from the target to the rational mean of the roots. This distance can be bounded below by evaluating the **minimal** polynomial there. Taking \(a=0\) suffices.

Let \(0<\eta<1/2\). In all irrational degrees, use the optimal size and the mask from Section 5. Each player can independently guarantee that the probability of continuing another step is at most \(\eta\) at every unabsorbed history. Indeed take \(\epsilon\) in Section 5 smaller than \(\eta/(4n)\) and take the rational approximation close enough. Then each normalized strategy puts probability greater than \(1-\eta\) on action 1, which always absorbs. Polynomially many bits in \(m,h,\log(1/\eta)\) suffice by the same estimates.

**Theorem 3.** Fix the number \(\alpha\) of degree \(m\ge3\) and the optimal \(m\)-action mask of Section 5. Among rational payoffs admitting the two exact stationary equalizers (1) with worst-opponent continuation probability at most \(\eta\) each, the minimum possible order of
\[
                    M=\max_{i,j}|B_{ij}-\alpha Q_{ij}|
\]
is \(\Theta_\alpha(1/\eta)\) as \(\eta\downarrow0\). At degree two, with the same three-action mask, bounded payoffs suffice.

**Upper bound for \(m\ge3\).** Take \(\epsilon\) proportional to \(\eta\) for sufficiently small \(\eta\), and \(r\) from Section 5 near \(r_0\). Then \(c=O_\alpha(1/\eta)\), diverging in magnitude. The last row in (9) stays bounded because its entries are obtained from the coefficients of \(p(s)\) about \(r\) by division by nonnegative powers of \(c\), or from the trace. The other matrices multiplying \(Z\) in (7) stay bounded. A sufficiently close rationalization gives the assertion.

**Lower bound.** Put \(W=B-\alpha Q\). A strategy satisfying the continuation requirement must put at most \(\eta\) on each action beyond the first, by testing the matching opponent action. Then (1) implies
\[
                |W_{i1}|,\ |W_{1i}|\le n\eta M/(1-n\eta)
\]
for all \(i\) and sufficiently small \(\eta\). On the other hand \(Q^{-1}B\) is a rational \(m\)-square matrix with eigenvalue \(\alpha\). Its characteristic polynomial must be \(\mu\) by degree. Solving the equations for \(Q^{-1}\) and using \(W_{ii}=0\) for \(i>1\) gives
\[
       0\ne\tau=\operatorname{tr}(Q^{-1}W)
           =(1-n)W_{11}+\sum_{i=2}^m(W_{i1}+W_{1i}).
\]
Thus \(M\gg_\alpha 1/\eta\). This argument is for the stated mask and equalizer requirement.

**Bounded quadratic construction.** Let \(\beta\) be the other quadratic root and put \(\delta=\beta-\alpha\ne0\). Take \(n=2\), \(b\) as in Section 5 and \(a=b/(1-b)\). We can now choose the extra real eigenvalue before rationalizing. Set
\[
 c=2|\delta|,\qquad r=ac,\qquad
 Z=\begin{pmatrix}r&c\\ z&az\end{pmatrix},\qquad
 z=\frac{\delta(\delta-r)}{c+a(\delta-r)} .
\]
Condition (8) holds and \(\det(\delta I-Z)=0\). As \(\epsilon\downarrow0\), the second eigenvalue tends to \(-\delta\), all entries stay bounded, and the eigenvector ratios used in Section 5 tend to \(1/2\) and \(-1/2\) in some order. In particular neither sum of coordinates tends to zero. The first-column map (11) is invertible for small positive \(\epsilon\). Approximate both the last two columns subject to (6) and the extra shifted eigenvalue \(\gamma=\alpha+\operatorname{tr}Z-\delta\) by rationals, restoring the polynomial \(\mu(s)(s-\gamma')\) for the rational approximation \(\gamma'\) with the first column. The linear system and projection vary continuously since the three roots stay distinct. For each \(\epsilon\) one can approximate closely enough to retain positivity and the required absorption chance while keeping all payoffs bounded independently of \(\epsilon\).

### A three-action cubic example

With \(Q=J-\operatorname{diag}(0,1,1)\), use
\[
          B=\begin{pmatrix}0&2&2\\2&0&0\\2&1&0\end{pmatrix}.
\]
Let \(\alpha\) be a root in \((1,2)\) of \(s^3-8s^2+12s-4\). The endpoint signs are opposite and the rational root test proves irreducibility. The vectors
\[
 \left(1,\frac{2-\alpha}{\alpha-1},\frac{2-\alpha}{\alpha}\right)^T,
 \qquad
 \left(1,\frac{2-\alpha}{\alpha},\frac{2-\alpha}{\alpha-1}\right)^T
\]
are the positive right and left null vectors of \(B-\alpha Q\), respectively. In both cases the first equation reduces to
\[
             -\alpha+(2-\alpha)^2\left(\frac1\alpha+
                                        \frac1{\alpha-1}\right)=0.
\]
The example distinguishes the absorbing zeros from the two nonabsorbing diagonal pairs. Adding \(Q\) to \(B\) shifts the value by one and makes every absorbing payoff strictly positive.


## 7. A quadratic with only one continuing pair

There is an elementary bounded construction for a different three-action mask, \(Q=J-e_3e_3^T\), which has just one continuing pair. Let \(\alpha\) be quadratic irrational with other root \(\beta\), and choose a rational \(r\) close to \(\alpha\) on the side making \(\alpha-r\) and \(\alpha-\beta\) have the same sign. Define
\[
 K=2r-\alpha-\beta,\qquad a=(r^2-\alpha\beta)/K,\qquad
 P=\begin{pmatrix}1/2&0&1/2\\1/2&0&-1/2\\0&1&0\end{pmatrix}.
\]
Here \(K,a\) are rational, and \(K\to\alpha-\beta\ne0\). Choose the rational payoff matrix \(B\) by
\[
     P^T(B-tQ)P=
     \begin{pmatrix}
        a-t&r-t&0\\ r-t&0&1\\ 0&-K&1
     \end{pmatrix}.                                             \tag{12}
\]
This identity is consistent for all \(t\), since the displayed coefficient of \(-t\) is \(P^TQP\). Also \(B_{33}=0\), because the second column of \(P\) is \(e_3\). The determinant on the right is
\[
                 K(a-t)-(r-t)^2=-(t-\alpha)(t-\beta).
\]
With \(x=(\alpha-r)/K>0\), the positive right and left vectors in the original coordinates are respectively
\[
  P(1,x,Kx)^T=\left((1+Kx)/2,(1-Kx)/2,x\right)^T,\qquad
  P(1,x,-x)^T=\left((1-x)/2,(1+x)/2,x\right)^T .
\]
Direct multiplication in (12) proves (1). Both strategies put mass \(x/(1+x)\) on the only action that can continue. This tends to zero and all payoffs remain bounded. In fact (12) has the explicit solution
\[
       B=\begin{pmatrix}a+1&a-1&r-K\\a-1&a+1&r+K\\r+1&r-1&0\end{pmatrix}.
\]
This illustrates how a single zero in the mask can admit very different behavior when one extra action beyond the algebraic degree is available.


**Arbitrarily small spread.** We may simultaneously require every absorbing payoff to be arbitrarily close to \(\alpha\). In (12), replace the bottom-right block by
\[
               \begin{pmatrix}0&d\\-Kd&d^2\end{pmatrix}
\]
for positive rational \(d\downarrow0\). This amounts to multiplying the last row and column by \(d\), so the transformed right and left vectors now have last coordinates \(Kx/d\) and \(-x/d\). Choose \(r\) on the same side with \(|\alpha-r|<d^2\). Both vectors remain strictly positive in the original coordinates for small \(d\). The continuation chance is unchanged. In the displayed formula for \(B\) the top two-by-two block becomes \(a\pm d^2\), its right-hand neighbors become \(r\mp Kd\), and the bottom row becomes \((r+d,r-d,0)\). Since \(a\to\alpha\), every absorbing payoff tends to \(\alpha\). In particular all absorbing payoffs can be positive for every positive quadratic irrational.

## 8. Minimum number and placement of continuing pairs

**Theorem 4.** Consider any finite rational absorbing game, with one nonabsorbing state, \(s\) row actions and \(t\) column actions there. Let \(Q\) be its matrix of absorption probabilities and \(Z=J-Q\) its matrix of continuation probabilities. Allow arbitrary rational stage payoffs, including before absorption. If its limiting discounted value has algebraic degree \(m\), then
\[
       m\le \min\bigl(s,t,\ 1+\operatorname{rank}Z,\
                                  1+\operatorname{rank}Q\bigr).     \tag{13}
\]
In particular **every deterministic realization needs at least \(m-1\) continuing pairs**, even with arbitrarily many actions or nonzero payoffs before absorption. For \(m\ge3\), Section 5 attains this simultaneously with minimum action counts. For quadratic irrationals Section 7 attains it with the minimum three actions. At degree one a single absorbing pair suffices.

Whenever there are precisely \(m-1\) continuing pairs in a deterministic realization, their row indices must be distinct, as must their column indices. Thus the mask is unique up to independent permutations at any fixed sizes. The bound is sharp at every pair of action counts at least the respective minima. Add duplicate copies of an everywhere-absorbing row or column of the minimum construction. Duplicate actions change neither the value nor the number of continuing pairs, and such rows and columns exist in each of the minimum constructions.

**Proof.** For discount \(\lambda>0\), the discount-normalized auxiliary matrix at candidate value \(z\) has form
\[
 W_\lambda(z)=A_\lambda-zD_\lambda,\qquad
 A_\lambda=\lambda g+(1-\lambda)(Q\circ w),\qquad
 D_\lambda=\lambda J+(1-\lambda)Q=J-(1-\lambda)Z.
\]
Here \(g\) is the immediate payoff matrix, \(w\) contains the subsequent absorbing payoffs, and \(\circ\) is entrywise product. The matrix game at \(z=v_\lambda\), the discounted value, has value zero by the one-state discount recursion. A square minor has determinant vanishing at \(v_\lambda\) and nonconstant as a polynomial in \(z\). This is the kernel step of [Oliu-Barton, equation (1) and Lemma 4](https://arxiv.org/pdf/2307.03570#page=4).

For completeness, choose a vertex \(x\) of the row player's optimal polytope at the zero value, with support \(I\) of size \(k\). The binding columns restricted to \(I\) span \(x_I^\perp\). Otherwise there is a nonzero direction of coordinate sum zero annihilating all binding columns, so both signs of a sufficiently small displacement preserve optimality. An optimal column mixture is supported on binding columns and their restricted weighted sum is zero, by the two optimality inequalities and equality in expectation. Choose such a convex representation of zero of minimum support. Its vectors are affinely independent, and the only linear relation up to scaling among them is that positive representation. Extend their span to \(x_I^\perp\) with additional binding columns. This uses exactly \(k\) columns in total. The resulting square matrix has rank \(k-1\), with left null vector \(x_I>0\) and a nonzero nonnegative right null vector \(y\). Its adjugate is a nonzero scalar multiple of \(y x_I^T\), so its determinant has nonzero derivative in \(z\) at \(v_\lambda\), since every entry of \(D_\lambda\) is strictly positive.

Choose a sequence \(\lambda\downarrow0\) along which the same minor works, by finiteness. Its determinant \(P(\lambda,z)\) is a nonzero rational polynomial. In its column expansion any term taking more than \(\operatorname{rank}D_\lambda\) columns from the linear coefficient matrix vanishes. The two expressions for \(D_\lambda\) give both rank bounds in (13), and of course the size of the minor bounds the degree too. These bounds hold identically in \(\lambda\). Write \(P=\lambda^a(P_0(z)+\lambda R(\lambda,z))\) with \(P_0\not\equiv0\). Dividing before taking the limit gives \(P_0(v)=0\). This handles a possible identically zero undiscounted determinant. Thus the degree of \(v\) is bounded by (13).

Finally rank cannot exceed the number of nonzero rows, nonzero columns, or nonzero entries. With \(m-1\) continuing pairs equality in these three counts forces the claimed placement. In particular the sharp price law of Theorem 3 applies, after relabeling, to **every** deterministic realization of degree \(m\ge3\) having both minimal action counts and minimal continuation count and satisfying its equalizer hypothesis.


### A second sparsity obstruction specific to recursive games

An irrational value of degree \(m\) in a rational **recursive** absorbing game requires
\[
                   \operatorname{rank}Q\ge m
           \quad\text{and at least }2m\text{ absorbing pairs}.   \tag{14}
\]
Here an absorbing pair means \(Q_{ij}>0\). More precisely there is a submatrix with at least \(m\) rows and columns where each row and column has at least two such entries, one with absorbing payoff above and one below the value. This conclusion uses no equalizer assumption. It concerns a different sparsity question from minimizing continuation.

**Proof.** Transpose and negate payoffs if necessary so that \(v>0\). The undiscounted pencil is \(W(z)=Q\circ w-zQ\). In the convention of immediate absorbing payoff and zero otherwise, \(W_\lambda(z)=W(z)-\lambda z Z\). Its value at \(v_\lambda\) is zero, hence the value of \(W(v)\) is zero by continuity. For \(z_\lambda=\min(v,v_\lambda)-\lambda\), the difference
\[
 W(z_\lambda)-W_\lambda(v_\lambda)
      =(v_\lambda-z_\lambda)Q+\lambda v_\lambda Z
\]
is strictly positive entrywise for sufficiently small \(\lambda\). Thus a mixture of rows strictly improves in every column at \(z_\lambda\to v\).

Choose an inclusion-minimal nonempty set \(J_0\) of columns with no simultaneously strict improvement at \(v\), dropping rows that have no absorbing entry there. This deletion changes neither the possibility of strict improvement on these columns nor on any nonempty subset of them. Taking a convergent subsequence of winning mixtures on the retained rows at \(z_\lambda\) produces a weakly nonnegative mixture at \(v\). Thus the restricted game at \(v\) has value zero. Every optimal column mixture has full support on \(J_0\), since its support alone would obstruct strict improvement.

Take an extreme optimal row mixture with support \(I\) of size \(k\). Every column is binding by the full-support dual, and each row in \(I\) has expectation zero against that dual. Discard any columns untouched by the rows of \(I\). Each retained row and column has an absorbing entry by construction, and every nonzero entry of \(W(v)\) is strictly signed since \(v\) is irrational and payoffs are rational. The zero expectations with positive mixing weights require both signs in each such row and column.

The retained column vectors on \(I\) span a space of dimension \(k-1\), by the vertex argument in Section 8. They are nonzero and their convex hull contains zero by restricting and renormalizing the full-support dual. Pick a minimal convex representation of zero and extend its span as before to get \(k\) columns. Their determinant vanishes at \(v\) with nonzero derivative, because the positive left null vector and nonnegative right null vector have \(x^TQ_{I,J} y>0\) on these selected columns \(J\). Hence that rational determinant has degree at least \(m\), and at most \(\min(k,\operatorname{rank}Q)\) by expansion. This gives \(k\ge m\), at least \(m\) touched columns, and at least \(2m\) absorbing entries. The submatrix with both signs uses **all** touched columns prior to the determinant selection.


For deterministic recursive games of even degree \(m\) the absorbing-pair bound rises to \(2m+1\). Indeed equality at \(2m\) would force precisely \(m\) touched rows and \(m\) touched columns, each of degree two in the bipartite incidence graph. They form one connected cycle since otherwise the extreme row mixture would split as a convex combination of its normalized restrictions to components, each still giving zero in every column of \(J_0\). There are no further absorbing entries anywhere. Up to permutations the nonzero part of \(Q\) is therefore \(I+P\) for a cyclic permutation of length \(m\). Alternating signs give a null vector when \(m\) is even, contradicting (14).

# Freedom of the optimal laws with one extra action

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Research note extending [MASKS, §4](MASKS.md). Written proofs, without formal verification or a priority claim.

## 1. Statement

Fix a real irrational algebraic number $\alpha$ of degree $m\ge2$. Let $n=m-1$ and $K=\mathbb Q(\alpha)$. There are $m+1$ actions per side, indexed by $+,-,1,\dots,n$. The only continuing pairs are $(j,j)$ for $1\le j\le n$. All other pairs absorb with their specified rewards. Moves are simultaneous, monitoring is perfect, the live reward is zero and absorbed rewards persist. Let $\widehat Q$ be the zero-one absorption mask, $\widehat B$ the reward matrix with zeros at continuing pairs, and
$$
 \widehat G=\widehat B-\alpha\widehat Q,\qquad H=\max_{ij}|\widehat G_{ij}|.
$$

**Theorem 1.** For **any two prescribed strictly positive probability vectors** $\widehat x_*,\widehat y_*$ and any $\rho,\epsilon>0$ there are rational absorbing rewards with $H<\rho$ for which the value is exactly $\alpha$. Each player's unique optimal behavioral strategy on feasible live histories is stationary, fully supported and within $\epsilon$ in sup norm of that player's prescribed law. The two nominal laws may differ arbitrarily. For real rewards one can attain the prescribed laws exactly while retaining the precise characteristic polynomial specified below.

Thus the optimal pairs from rational localized games are dense in the product of the two simplices even for a fixed arbitrarily narrow reward window. One may insist on any strict continuation bound respected by the prescribed distributions. Indeed the worst conditional continuation probability for either player is the largest mass that player places on one of the last $n$ actions. Choosing the laws concentrated on the first two actions recovers rapid absorption. In general one cannot prescribe both arbitrary distributions and a conflicting bound on their continuation probabilities.

The construction also gives the sharp scale of the difference
$$
 \Delta=\widehat B_{++}-\widehat B_{+-}-\widehat B_{-+}+\widehat B_{--}.
$$
For any rational table of this mask with positive equalizers at $\alpha$ one has $|\Delta|\le C_\alpha H^m$. In Theorem 1 we can achieve $H\asymp\rho$ and $|\Delta|\asymp\rho^m$ as $\rho\downarrow0$, with constants depending on the nominal laws and $\alpha$. Section 5 gives an exact arithmetic test for prescribed laws in the rational problem.

## 2. Coordinates and a matrix lemma

Use the coarse $m$-square mask and inverse, with first index 0,
$$
 Q=\begin{pmatrix}1&\mathbf1^T\\\mathbf1&J-I\end{pmatrix},\qquad
 Q^{-1}=\begin{pmatrix}1-n&\mathbf1^T\\ \mathbf1&-I\end{pmatrix}.
$$
For $0<\pi<1$, let $S_\pi$ have columns $\pi e_++(1-\pi)e_-$, then $e_1,\ldots,e_n$, then $e_+-e_-$. Use a separate fraction $\pi$ for rows and $\sigma$ for columns. These maps preserve total mass in the coarse coordinates and satisfy $S_\pi^T\widehat Q S_\sigma=\operatorname{diag}(Q,0)$. Write the transformed centered matrix as
$$
 S_\pi^T\widehat G S_\sigma=
 \begin{pmatrix} G+fg^T/l&f\\g^T&l\end{pmatrix},\qquad l\ne0. \tag{1}
$$
Thus $l=\Delta$, independently of the fractions. The Schur complement is $G$. Right and left kernel vectors $y,x$ of $G$ lift in these coordinates by appending $-g^Ty/l$ and $-f^Tx/l$ respectively.

Normalize the two prescribed coarse laws by their first masses to obtain $x=(1,u)^T$, $y=(1,v)^T$ with $u,v>0$ (vertical stacking). Take $\pi,\sigma$ equal to the prescribed conditional probabilities of $+$ among $+,-$. Define
$$
 P_u=\binom{-u^T}{I},\qquad P_v=\binom{-v^T}{I},\qquad
 A=P_v^TQ^{-1}P_u=-I-\mathbf1u^T-v\mathbf1^T-(n-1)vu^T.
$$
Every trailing principal submatrix of $A$ is invertible. In fact for any index set $I_0$ of size $k$, writing $u',v'$ for the corresponding subvectors, the determinant of the restriction of $-A$ is
$$
 (1+\mathbf1^Tu')(1+\mathbf1^Tv')+(n-1-k)u'^Tv'.
$$
This follows from the determinant identity for a rank-two update. It is positive also when $k=n$, since the product of the two sums bounds the dot product.

**Weighted shift lemma.** For any real $n$-square $A$ with invertible trailing principal submatrices, there exists a matrix $S$ with positive entries immediately above the diagonal and all other entries zero such that
$$
 b,\ Fb,\ldots,F^{n-1}b\quad\text{are independent},\qquad F=AS,\quad b=Ae_n.
$$

**Proof.** Multiplying on the left by $A^{-1}$ reduces the claim to independence of $e_n,(SA)e_n,\ldots,(SA)^{n-1}e_n$. It is immediate at size one. Choose the last $n-2$ weights by induction on the trailing block $A'$ obtained by dropping row and column one. Write $S'$ for the smaller shift, $T=S'A'$ and $e$ for the last unit vector in dimension $n-1$. Thus $e,Te,\ldots,T^{n-2}e$ are independent. Put a variable $t>0$ in position $(1,2)$ of $S$.

Divide the first row of the displayed array of powers for $SA$ by $t$ and let $t\downarrow0$. The bottom block tends to $[e,Te,\ldots,T^{n-1}e]$. The top row tends to $[0,r e,rTe,\ldots,rT^{n-2}e]$ where $r$ is the first row of $A'$. This follows by a single multiplication at each step, since at $t=0$ the first coordinate stays zero. Write the monic characteristic polynomial of $T$ as $s q(s)$, possible because its last row vanishes. The only column dependence in the bottom block is given by the coefficients of $s q(s)$. Its evaluation on the top row is $r q(T)e$. This is nonzero. The vector $q(T)e$ is nonzero by independence and belongs to $\ker T$, so every row of $A'$ except the first annihilates it. Invertibility forces the first row to be nonzero on it. The limiting array is invertible, so small positive $t$ works. ∎

## 3. Holding both laws fixed

Let $\beta_1,\ldots,\beta_n$ denote the other conjugates of $\alpha$. Put $p(s)=\prod_{j=1}^n(s-(\beta_j-\alpha))$, a real monic polynomial with nonzero constant term. Apply the lemma with the prescribed $u,v$. For $a>0$ set
$$
 C=aS+e_n c^T,\qquad G=P_u C P_v^T.
$$
These choices give $x^TG=0$ and $Gy=0$. We choose the last row $c^T$ so that the characteristic polynomial of $AC=aF+bc^T$ is $p$. This is ordinary single-input pole assignment. For clarity,
$$
 \det(sI-aF-bc^T)=\det(sI-aF)-c^T\operatorname{adj}(sI-aF)b.
$$
The coefficient vectors of $\operatorname{adj}(zI-F)b$ in descending order are $b,Fb,\ldots,F^{n-1}b$ plus linear combinations of earlier vectors. This follows by multiplying by $zI-F$ and comparing coefficients. They are independent. For $aF$ the coefficient at $s^{n-1-j}$ is $a^j$ times the original vector. Hence the assignments are uniquely solvable for every $a>0$ and $\|c\|=O(a^{1-n})$ as $a\downarrow0$. The constant term has fixed nonzero target and $\det F=0$, so also $\|c\|\gtrsim a^{1-n}$. This argument includes $n=1$.

The matrix $T=\alpha I+Q^{-1}G$ has the monic minimal polynomial of $\alpha$ as characteristic polynomial, since the rectangular product identity gives the shifted characteristic polynomial $s p(s)$. Its right eigenvectors all have nonzero first coordinate for sufficiently small $a$. At $\alpha$ use $y$. For a fixed nonzero root $\delta$ of $p$, an eigenvector of $AC$ is proportional to $(\delta I-aF)^{-1}b$ for small $a$, because the other term in $AC$ has rank one. Normalize this vector to have the displayed value and call it $z$. The corresponding eigenvector of $Q^{-1}G$ is
$$
 Q^{-1}P_u C z = \delta Q^{-1}P_u A^{-1}z
 \ \longrightarrow\ Q^{-1}P_u e_n.
$$
The limit has first coordinate $1+(n-1)u_n>0$. There are only finitely many roots.

**Remove the entire large term.** In (1) take
$$
 l=a^{n+1},\qquad f=aP_u e_n,\qquad g^T=-a^n c^TP_v^T.
$$
Then
$$
 G+fg^T/l=aP_u S P_v^T,\qquad f^Tx=g^Ty=0.
$$
All entries of (1) are $O(a)$ and the last $n$ diagonal entries of its coarse block are zero. The physical loops therefore have precisely zero reward. The lifted null directions have last coordinate zero. Applying the two changes of basis and normalizing gives exactly the prescribed laws. For fixed fractions and vectors $u,v$ the physical error is $\asymp a$ by norm equivalence, since $f$ contains an entry $a$. The contrast is $a^{n+1}=a^m$.

## 4. Rational rewards and the sharp scale

If necessary approximate the fractions $\pi,\sigma$ by rationals in $(0,1)$ before the physical change of basis, keeping $u,v$ fixed. This changes only the conditional split of the prescribed laws and can be done to any desired accuracy. The norms of the basis matrices and inverses remain bounded.

At fixed sufficiently small $a$ approximate the **uncentered** transformed matrix
$$
 \begin{pmatrix}D&f\\g^T&l\end{pmatrix},\qquad
 D=\alpha Q+G+fg^T/l
$$
rationally in all entries except the first column of $D$, preserving the exact loop zeros. Restore the first column so that the characteristic polynomial of $Q^{-1}(D-fg^T/l)$ is the monic minimal polynomial of $\alpha$. Indeed varying the first column of $T$ by $h$ changes its characteristic polynomial by $-e_0^T\operatorname{adj}(sI-T)h$. At a simple eigenvalue the adjugate is a nonzero multiple of the right eigenvector times a left eigenvector. The first coordinate property proved above and independence of the left eigenvectors make this map injective, hence an isomorphism onto the polynomials of degree at most $m-1$. The additional factor $Q^{-1}$ is invertible. The coefficient map is independent of the first column, so its invertibility persists after the other entries are perturbed. The solution is rational and arbitrarily close to the starting column by continuity.

The effective centered matrix has nullity one and the lifted matrix has nullity one by (1). The two normalized physical null vectors vary continuously. Keep them strictly positive and within the prescribed tolerance. For each fixed $a$ require also that $|l-a^m|<a^m/2$ and that physical errors change by $o(a)$ as $a\downarrow0$, for example by at most $a^2$. Choosing $a$ a sufficiently small fixed multiple of $\rho$ as $\rho\downarrow0$ proves the claimed scales. Uniqueness and optimality follow as in [GAMES, §4](GAMES.md). Either equalizer alone forces a geometric upper bound on the tail of the absorption time. Full support and nullity one force equality of the laws at the initial move by a one-stage deviation followed by equalization. Repeating this argument inductively on feasible live histories gives behavioral uniqueness.

**Universal upper bound on the contrast.** In these bases $|\det S_\pi|=|\det S_\sigma|=|\det Q|=1$. Write $q(t)=\det(\widehat B-t\widehat Q)$. The coefficient of $t^m$ has absolute value $|\Delta|$ by expansion in the transformed coordinates, and there is no higher term. If $\Delta\ne0$, rationality and the root $\alpha$ imply $q$ is its leading coefficient times the monic minimal polynomial of $\alpha$. Thus $|q'(\alpha)|=|\Delta||p(0)|$. Each derivative term contains an $m$-square cofactor of $\widehat G$, bounded by $m!H^m$. Since $p(0)\ne0$ this proves $|\Delta|\lesssim_\alpha H^m$. At $\Delta=0$ the inequality holds trivially.

## 5. Exactly which laws can rational rewards support?

From here take the rational bases $S_{1/2}$ on both sides and normalize all physical laws to total mass one. For a prescribed pair $\widehat x,\widehat y$ let
$$
 x=(\widehat x_++\widehat x_-,\widehat x_1,\ldots,\widehat x_n)^T,\qquad
 \chi=(\widehat x_+-\widehat x_-)/2,
$$
and define $y,\psi$ in the same way. In these bases the prescribed coordinates are $(x,\chi)$ and $(y,\psi)$. All entries of the physical laws are assumed positive.

**Theorem 2.** There is a rational reward table on this mask with the given laws as equalizers at $\alpha$ and with centered matrix of nullity one exactly under the following tests.

1. The coordinates of $x$ form a rational basis of $K$, and the same is true of $y$. Both $\chi$ and $\psi$ belong to $K$.
2. Find the unique rational matrix $E$ with $Ey=\alpha Qy$ by expansion in the basis $y$. Require $x^T E=\alpha x^T Q$.
3. Find the unique rational vectors $F_0,G_0$ with $F_0^T x=-\chi$, $G_0^T y=-\psi$. There must be a rational $l\ne0$ satisfying the simultaneous equations
$$
 E_{jj}+l(F_0)_j(G_0)_j=0,\qquad 1\le j\le n. \tag{2}
$$

All solutions, in uncentered transformed coordinates, are precisely
$$
 S_{1/2}^T\widehat B S_{1/2}=
 \begin{pmatrix}
 E+lF_0G_0^T & lF_0\\
 lG_0^T & l
 \end{pmatrix}. \tag{3}
$$
Thus one nonzero product in (2) determines the whole game uniquely if it exists. To impose a reward window as well, add the corresponding strict affine inequalities in $l$ obtained by transforming (3) back. This gives an exact test with the requested window.

**Proof of necessity.** At corank one the adjugate of $\widehat G$ is a nonzero scalar times $\widehat y\widehat x^T$. The derivative of $\det(\widehat B-t\widehat Q)$ at $\alpha$ is nonzero since $\widehat x^T\widehat Q\widehat y>0$. Thus this rational polynomial has degree exactly $m$, forcing $\Delta\ne0$. The unique null directions normalized to probability vectors lie in $K$ by solving linear equations there. In (1) let $E$ be the uncentered rational Schur complement. Then $Ey=\alpha Qy$ and $x^T E=\alpha x^T Q$. The rational span of the entries of $y$ is nonzero and stable under multiplication by $\alpha$, using $Q^{-1}Ey=\alpha y$. As a subspace of $K$ it is all of $K$. The same proof uses $x^TEQ^{-1}=\alpha x^T$ for the left law. There are exactly $m$ entries each, hence two bases. The lift equations in (1) now identify $f/l=F_0$, $g/l=G_0$. The loop zeros force (2), proving necessity.

**Proof of sufficiency.** The transformed table (3) has all loop zeros by (2) and is rational after transformation back. The matrix $Q^{-1}E$ is rational of size $m$ and has eigenvalue $\alpha$, so its characteristic polynomial is the monic minimal polynomial. Simplicity gives corank one at $\alpha$. By its nonzero corner the enlarged table also has corank one. Its prescribed null directions follow from (1). Strict positivity gives the required game conclusions as in §4. ∎

**When the nullity restriction is automatic.** Put $\tau=\operatorname{Tr}_{K/\mathbb Q}(\alpha)-m\alpha\ne0$ and $h_* = |\tau|/(4n-1)$. In any rational game with positive equalizers and $H<h_*$ the centered matrix has corank one. Indeed if its rank is $k$, the minor argument of [MASKS, §1](MASKS.md) uses $\widehat x^T\widehat Q\widehat y>0$ to produce a nonzero rational determinant of size $k+1$ vanishing at $\alpha$. Therefore $k\ge m-1$. At $k=m-1$ this determinant has degree $m$ and its mask is invertible. It selects one duplicate on each side and all remaining actions, so up to permutations its mask is $Q$. For the centered restriction $G'$ the trace of $Q^{-1}G'$ must then be $\tau$. The sum of absolute entries of $Q^{-1}$ is $4n-1$, contradicting $H<h_*$. Thus $k=m$.

In particular, in a sufficiently small reward window no exact optimal law can have even one rational coordinate among its **aggregate** probabilities. That would give a rational dependence against the sum-one equation. This excludes the uniform distribution itself while still permitting arbitrarily close approximations.

## 6. A sharp cost for the laws themselves

**Theorem 3.** Let rational reward tables on this mask have positive equalizers at $\alpha$. As $H\downarrow0$, both rational vectors measuring the split of the duplicate probabilities in Theorem 2 necessarily satisfy
$$
 \|F_0\|_\infty\ \gtrsim_\alpha\ H^{1-m},
 \qquad
 \|G_0\|_\infty\ \gtrsim_\alpha\ H^{1-m}. \tag{4}
$$
The construction in Theorem 1 attains both orders simultaneously near any prescribed pair of laws. In particular **neither one** of the two laws may stay exactly fixed along a sequence of windows shrinking to zero.

**Proof.** Use the half-split bases as in §5, possible for small $H$ by the automatic nullity result. Write $R$ for the top-left block of $S_{1/2}^T\widehat G S_{1/2}$ and use $f,g,l$ from (1). Every entry of $R,f,g$ is $O(H)$. The effective centered matrix is $R-fg^T/l$. With $A_0=Q^{-1}R$, its shifted characteristic identity reads
$$
 s p(s)=\det(sI-A_0)+
 \frac{g^T\operatorname{adj}(sI-A_0)Q^{-1} f}{l}.
$$
Take the coefficient of $s^1$. The left side gives $p(0)\ne0$. The first term on the right contributes $O(H^{m-1})$. In the adjugate the linear coefficient has entries $O(H^{m-2})$, since its minors have size $m-1$. Consequently
$$
 \|f\|_\infty\|g\|_\infty/|l|\gtrsim_\alpha H^{2-m}.
$$
Using the individual upper bounds on $f,g$ and the equations $F_0=f/l$, $G_0=g/l$ proves (4). In the construction $|l|=|\Delta|\asymp H^m$ independently of the choice of splitting fractions. The same $O(H)$ bounds thus give matching upper bounds in the half-split coordinates. The vectors $F_0,G_0$ are determined separately by their own laws. This proves the assertion about fixing even one law. ∎

## 7. Exact order of the arithmetic precision in bits

**Theorem 4.** For fixed $\alpha$ and any prescribed strictly positive laws, the least bit length of a common reward denominator for $H<\rho$ and law errors less than $\rho$ is $\Theta(\log(1/\rho))$ as $\rho\downarrow0$. The same order holds with any fixed positive precision tolerance on the laws. Here the bit length of a positive integer $D_*$ is $\lfloor\log_2 D_*\rfloor+1$.

**Lower bound.** A common denominator for the rewards is also a denominator for $\Delta$. In a sufficiently small window $\Delta$ is nonzero by §5, so §4 gives $D_*\ge c_\alpha H^{-m}$.

**Upper bound.** All the free inputs of §4 along the real construction are polynomial functions of $a$ with fixed real coefficients. These inputs are the two splitting fractions, the nonfirst columns of $D$, and $f,g,l$. Indeed $D=\alpha Q+aP_uSP_v^T$. In §3 the coefficient system for $c$ divides fixed polynomial entries by powers $a^j$ with $0\le j\le n-1$ and then applies a constant inverse matrix. Thus $a^n c$ has polynomial coordinates. The splitting fractions are constant along the nominal path.

The restored physical rewards are rational functions of the free inputs with **rational** coefficients. This follows by solving the first-column system with the prescribed rational minimal polynomial and applying the two inverse basis matrices. The normalized kernel directions are rational functions over $K$ by taking a fixed column and row of the adjugate at $\alpha$ and dividing by their coordinate sums. These sums are nonzero along the path because of corank one and full support. Include all intermediate denominators so that definedness of every step is preserved.

After substitution on the nominal path, every denominator is a nonzero polynomial in $a$ and hence bounded below in absolute value by a positive constant times some finite power of $a$ for small $a>0$. Let $b_*$ be the maximum order of vanishing among these finitely many denominators. The free inputs stay bounded. Perturbing them by $O(a^L)$ therefore changes each numerator and denominator by $O(a^L)$, and each final output by $O(a^{L-2b_*})$ for $L>b_*$. Take any fixed integer $L>2b_*+m+2$.

Set $a=1/N$ with $N$ an integer comparable to $1/\rho$ and the constant large enough to meet the reward window. Round every free input to the nearest multiple of $N^{-L}$, preserving the required loop zeros. The change is $o(a^2)$ in all outputs, so both laws are within $\rho$ and all strict conditions persist. Each physical reward now comes from a fixed rational function over $\mathbb Q$ evaluated at bounded rationals of common denominator $N^L$. Clearing denominators in that function gives numerator and denominator of size $N^{O(1)}$. The number of entries is fixed, so the product of their denominators is also $N^{O(1)}$. This proves the bit bound. ∎

The argument does not determine the least possible power of $1/\rho$ for the common denominator itself. The bit assertion concerns existence of rational tables, without assuming an algorithm for exact access to arbitrary real nominal laws.

**Finite checks.** Thirty exact rational instances with $n=1,\ldots,6$ (five per size) verified the trailing determinant formula, independent columns in the shift lemma, coefficient assignment, the Schur cancellation and both lifted null equations. The test used rationally selected positive ratios and prescribed test roots $1,\ldots,n$ to exercise the algebra. The irrational-target and rational restoration statements rest on the proofs.

## 8. Scope

The mask, auxiliary coordinate and rational first-column restoration are from [MASKS, §4](MASKS.md) and [SMALL](SMALL.md). Feedback assignment is classical control theory, see [Wonham, On pole assignment in multi-input controllable linear systems](https://doi.org/10.1109/TAC.1967.1098739). The weighted shift argument addresses the extra mask zeros imposed here. [Asadi and Chatterjee, §§5–6 and p. 21](https://arxiv.org/pdf/2609.11583) give rational matrix constructions and discuss deterministic absorbing games. The conclusions here concern the attainable **pairs of optimal probability vectors** for this fixed deterministic mask, their arithmetic restrictions and the orders of the two contrast estimates. The entire argument assumes an irrational target. Rational targets may have different nullity and dependence behavior.

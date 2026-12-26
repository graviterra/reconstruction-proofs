# The largest spectral radius at full algebraic degree

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Written research note

The game calculation leads to a matrix problem that needs no game terminology.

**Theorem.** Among $m\times m$ zero-one matrices with characteristic polynomial irreducible over $\mathbb Q$, $m\ge3$, the spectral radius is uniquely maximized up to simultaneous permutation of rows and columns by the following matrix $Q$. Start with all ones and erase these entries.

* For odd $m$, erase $(1,2),(2,3),\ldots,(m-1,m)$.
* For even $m$, erase $(1,2),(2,3),\ldots,(m-2,m-1)$ and $(m,m)$.

Both spectral radii are Pisot numbers. If every diagonal entry is required to be one, the first pattern wins for **all** $m\ge3$. The irreducibility condition is equivalent to the Perron root having algebraic degree exactly $m$. This is stronger than irreducibility of a nonnegative matrix in the directed graph sense.

## The two contenders

Let $Z=J-Q$ denote the erased positions. Normalize a positive right Perron vector $y$ to have sum one and write $t=1/\rho(Q)$. The eigenvector equation is
$$y=t(\mathbf1-Zy).$$
Along a directed path of erasures the masses from the terminal end are $a_k(t)=\sum_{j=1}^k(-1)^{j-1}t^j$. On a directed cycle they all equal $t/(1+t)$ for $0<t<1$. Put $S_l(t)=\sum_{k=1}^l a_k(t)$.

The full path has $S_m(t)=1$ and $1/m<t=\theta_m<1/(m-1)$ by [BINARY, §1](BINARY.md). For the path on $m-1$ vertices and one isolated erased loop the equation is
$$
 S_{m-1}(t)+t/(1+t)=1
 \quad\Longleftrightarrow\quad
 g_m(t)=1-(m-1)t-t a_{m-1}(t)=0.
$$
Again this has a root between $1/m$ and $1/(m-1)$. At $1/m$ each mass is at most $1/m$ with some strictly less, and at $1/(m-1)$ the polynomial is negative. Any root in $(0,1)$ supplies a positive eigenvector, so is the reciprocal Perron root and is unique there.

Both roots have full degree. A common proof uses the monic transforms
$$
\begin{aligned}
 F(u)&=u^m(1-S_m(-1/u))=u^m+\sum_{k=1}^m k u^{k-1},\\
 L(u)&=u^m g_m(-1/u)=u^m+(m-1)u^{m-1}-\sum_{k=0}^{m-2}u^k .
\end{aligned}
$$
On the unit circle $u=e^{is}$,
$$
\begin{aligned}
\Re(F(u)/u^{m-1})&=\cos s+\tfrac12\left(m+|1+u+\cdots+u^{m-1}|^2\right)>0,\\
\Re(L(u)/u^{m-1})&=1+\sum_{j=2}^{m-1}(1-\cos(js))>0.
\end{aligned}
$$
The first identity follows by counting differences of indices in the square. The quotients have winding number zero around zero. Each numerator therefore has exactly $m-1$ roots inside the unit circle and one outside. A proper monic integer factorization would force one factor to have all roots strictly inside, incompatible with its nonzero integer constant term. Both polynomials are irreducible. The outside root is the negative of the respective spectral radius, giving the Pisot assertion. As each spectral radius has degree $m$, the corresponding characteristic polynomial is irreducible.

The two normalization functions differ by
$$
 S_m(t)-S_{m-1}(t)-t/(1+t)=(-1)^{m+1}t^{m+1}/(1+t).
$$
Since both functions start at zero, have unique unit-level crossings in $(0,1)$ and exceed one at $1/(m-1)$, the larger function gives the smaller crossing and the larger spectral radius. This gives the asserted parity.

## Why there are only two contenders

A maximizing $Q$ has a positive left and right Perron vector. Otherwise the directed graph would be reducible and the integer characteristic polynomial would factor by block triangularization. Its determinant is nonzero. Compare with the full path to obtain $t\le\theta_m$. Since $\mathbf1^TZy=m-1/t<1$, at least one column of $Z$ is empty. Likewise a row is empty by the left eigenvector. Neither can occur twice by invertibility. The rank of $Z$ is at least $m-1$ by $Q=J-Z$, so a nonzero minor supplies a matching of $m-1$ erased entries.

Call the column weight of the unique empty column $y_0$ and the sum of the column weights of the erasures outside the matching $E$, including multiplicities. Summation gives
$$
 y_0-E=1/t-(m-1)\ge a_m(\theta_m)\ge t-t^2.
$$
Here the first inequality uses the full path, and the second uses $\theta_m<1/2$ and the alternating mass formula. Since all masses are at most $t$, this implies $E\le t^2$ while every mass is at least $1-(m-1)t\ge t^2(1-t)$. Thus there is at most one excess erasure. If there were one then every row would have at most two erasures, giving every mass at least $t(1-2t)>t^2$ for $m\ge4$. At $m=3$ instead use $E\le t+2-1/t<1-2t$. The strict inequality follows from $t\le\theta_3<13/30$ by direct substitution into $1-S_3$ and $1/t-1-3t$. This also excludes any excess.

The erasures form a matching of size $m-1$, hence one directed path and some disjoint directed cycles, allowing loops. If the path has $l$ vertices then
$$ (1+t)(1-S_l(t))-(m-l)t=0.$$
The left side has constant 1 and degree at most $l+1$. Since $t$ has degree $m$, at most one vertex can lie off the path. This permits only the two cases already treated, and the loop case is unavailable when the diagonal is fixed to one. ∎

## Checks and scope

At sizes 3, 4 and 5 we enumerated every erasure matrix, retaining candidates with an empty row, distinct rows and exactly one empty column. Simultaneous permutation left 10, 140 and 6,379 representatives. Testing characteristic polynomials over the rationals left 5, 56 and 2,393 irreducible cases. Root isolation found the stated unique winner at each size. The argument above does not depend on this enumeration.

The matrices may be nonsymmetric. This is a different class from simple undirected graphs with irreducible characteristic polynomials, studied for example in [this graph-theoretic paper](https://www.sciencedirect.com/science/article/abs/pii/S0024379521002780). A targeted search did not locate this extremal result. Its historical priority remains open.

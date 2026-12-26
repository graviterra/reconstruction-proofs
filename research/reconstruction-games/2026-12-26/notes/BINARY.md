# An extremal game whose continuing pairs form a path

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Written research note

With terminal rewards restricted to zero and one, which values are closest to the endpoints while using the full algebraic degree available at a given size? The extremizers have an exact description. The path below is a graph on **actions**. The game still has only one nonabsorbing state.

## Theorem

For $m\ge3$ let $\theta_m$ be the unique root in $(0,1)$ of
$$
 f_m(t)=1-mt+(m-1)t^2-(m-2)t^3+\cdots+(-1)^m t^m.
$$
Every deterministic recursive zero-sum game with $m$ actions per player, a single live state, zero live reward, binary absorbing rewards and value of algebraic degree $m$ satisfies
$$\boxed{\theta_m\ \le\ v\ \le\ 1-\theta_m.}$$
Both endpoints occur and each has just one realization up to independent row and column permutations.

At the lower endpoint the players choose integers in $\{1,\ldots,m\}$ simultaneously. Matching choices win for the row player. If the column choice is the row choice plus one, play repeats. Every other pair loses for the row player. For the upper endpoint interchange the two terminal rewards. Both strategies are uniquely determined at every feasible live history. Moreover $1/\theta_m$ is a Pisot number of degree $m$.

For example the minimum cubic has value approximately $0.4301597090$. With $*$ denoting continuation its table is
$$\begin{pmatrix}1&*&0\\0&1&*\\0&0&1\end{pmatrix}.$$
The only permitted entries are $0,1,*$. The full-degree hypothesis excludes constant games, small effective games and rational values.

## 1. The path attains full degree

Write $Z$ for the zero-one continuation matrix, $Q=J-Z$ for the absorption mask, and $P$ for the indicator of immediate wins. In the path game $P=I$. An equalizing column probability vector $y$ must satisfy
$$ y_i=t(1-y_{i+1})\quad(i<m),\qquad y_m=t. $$
Thus in reverse order the masses are
$$ a_k(t)=t-t^2+\cdots+(-1)^{k-1}t^k,\qquad 1\le k\le m.$$
For $0<t<1$ all are strictly positive and at most $t$. The sum condition is $f_m(t)=0$. The reversed law gives the left equalizer. Absorption is geometrically forced by either law since continuation uses at most one action in each row or column. Hence a solution is the game value, immediately giving uniqueness among roots in $(0,1)$.

Set $S_m(t)=\sum_k a_k(t)$. At $1/m$ its value is less than one. At $1/(m-1)$ it exceeds one, since
$$
 (1+t)S_m(t)=mt+t a_m(t).
$$
Thus $1/m<\theta_m<1/(m-1)$.

**Irreducibility.** The transformed polynomial
$$
 F_m(u)=u^m f_m(-1/u)=u^m+q'(u),\qquad q(u)=u+u^2+\cdots+u^m,
$$
is monic with integer coefficients and constant 1. All roots of $q'$ lie strictly inside the unit disk. This follows from Gauss–Lucas since $q$ has a zero at 0 and its remaining zeros are distinct points on the unit circle. No simple zero of $q$ is a zero of $q'$.

For $|u|=1$, $u\ne1$, the geometric sum formula gives
$$
 |q'(u)|=\frac{|1-u^m((m+1)-mu)|}{|1-u|^2}
 \ \ge\ \frac{m(m+1)}{\sqrt{1+m(m+1)|1-u|^2}+1}
 \ \ge\ m/2>1.
$$
The same strict bound holds at 1 directly. By Rouché, $F_m$ has exactly $m-1$ roots inside the unit disk, none on the boundary. A factorization into two positive-degree monic integer factors would give one factor with every root strictly inside, impossible for a nonzero integer constant term. Thus $F_m$ and $f_m$ are irreducible. The outside root is $-1/\theta_m$, so $1/\theta_m$ is a real algebraic integer greater than one whose other conjugates all have absolute value less than one. This proves the Pisot assertion.

## 2. Why no other table can lie as far out

By [MASKS, §5](MASKS.md), full degree guarantees an invertible absorption mask and positive equalizers $x,y$ with
$$
 Py=v(\mathbf1-Zy),\qquad x^TP=v(\mathbf1^T-x^TZ).
$$
They are unique on live histories by [GAMES, §4](GAMES.md). These facts apply to the limiting discounted value as well. Each row and column has a win and a loss since $0<v<1$, the mask is invertible and the opposite equalizer has full support.

Suppose $v\le\theta_m$. Every $y_j\le v$ because some row wins at column $j$. If any row won twice, its two winning probabilities together would be at most $v$, giving $1\le(m-1)v$, impossible. Hence $P$ is a permutation matrix and can be set to $I$. View $Z$ as directed edges on these matched vertices, with no self-loops.

Summing the equalities gives
$$ \mathbf1^TZy=m-1/v<1.$$
There must be an empty column of $Z$, and by symmetry an empty row. Neither can occur twice by invertibility of $Q$. Also $\operatorname{rank} Z\ge m-1$ since $Q=J-Z$. Choose a matching of $m-1$ edges from a nonzero minor. Call the remaining $e$ edges excess, let $E$ be the sum of their column masses counted with multiplicity, and let $y_0$ denote the mass of the empty column. Then
$$
 1-(m-1)v=v(y_0-E).
$$
At the path value the right-hand side is $\theta_m a_m(\theta_m)$. The function $1/v-(m-1)$ decreases, and $t-t^2$ increases up to $1/2$. Thus
$$
 y_0-E\ \ge\ a_m(\theta_m)\ \ge\theta_m-\theta_m^2\ \ge\ v-v^2 .
$$
It follows that $E\le v^2$. Every coordinate is at least $1-(m-1)v\ge v^2(1-v)$ since all the others are at most $v$. Two excess edges already exceed the bound since $v<1/2$. If $e=1$, each row has at most two edges and therefore $y_j\ge v(1-2v)$ for every $j$. For $m\ge4$ this exceeds $v^2$ since $v<1/3$. For $m=3$ an extra edge would give a row with two continuations, leaving only its win and no loss. This also is impossible.

Hence the graph is a partial permutation with $m-1$ edges, a single path (possibly one isolated vertex) and disjoint directed cycles. Each cycle forces all its masses to be $v/(1+v)$ by iterating the contraction $z\mapsto v(1-z)$. If the path has $l$ vertices, normalization becomes
$$ (1+v)(1-S_l(v))-(m-l)v=0. $$
If a cycle exists then $l\le m-2$, giving a nonzero integer polynomial of degree at most $m-1$, a contradiction. We are left with exactly the path.

Interchanging wins and losses takes $P-vQ$ to its negative at $1-v$. The positive equalizers force geometric absorption so perpetual plays do not affect the equalization argument. This proves the other endpoint as well. ∎

## Scope

The cubic illustration recovers [Oliu-Barton and Vigeral’s Theorem 2](https://www.sciencedirect.com/science/article/abs/pii/S0167637723001554) after reversing the order of the rows and subtracting one from each **absorbing** reward, keeping continuation rewards zero. Under the equalizers absorption is geometrically certain, so this shifts the limiting value by one. Their published article also establishes attainment of full degree in general rational absorbing games. We make no priority claim for the cubic or for general attainment. [Asadi and Chatterjee](https://arxiv.org/pdf/2609.11583) give the degree restriction for rational absorbing games and a construction with stochastic transitions. The short path construction shows the degree bound is attained in every degree $m\ge3$ even with binary terminal rewards and deterministic transitions. It also classifies both extremes in that regime. This does not classify the entire binary value set at each size. The polynomial argument uses classical results about derivatives and zeros. Priority of the polynomial family or the game characterization has not been established.

# Unique play and the exact spectrum of critical costs

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Research manuscript · Written proofs for review

A closure gives a matrix of gains, ties and losses. A game gives a matrix of wins, continuations and defeats. The same signs can serve **both** purposes.

## The two theorems

**Game theorem.** Let $0<\theta<1$ be real algebraic and $0<\varepsilon<1$. There is a finite two-player zero-sum recursive game with one live state. Every simultaneous action pair deterministically wins, loses or repeats. The two terminal rewards are 1 and 0. The live payoff and payoff of perpetual play are zero. The value is $\theta$. Moreover

* Each player has a unique optimal behavioral strategy on feasible live histories under perfect monitoring. It is stationary and fully mixed. Either player alone, playing optimally, makes the conditional probability of continuation at most $\varepsilon$ each round against every opponent.
* With $n$ actions per player, every optimal probability lies between $(1-\varepsilon)/n$ and $(1+\varepsilon)/n$. Either probability vector generates exactly $\mathbb Q(\theta)$.
* The centered matrix at the value has rank $n-1$. Each pair of distinct columns admits a row winning against one and losing against the other, in either order. The dual property holds for rows. Thus the signs also realize a closure on just the rows and a single target.

There may be a pure pair that loops forever. A deterministic game forced to absorb under every action pair is just a matrix game.

**Cost theorem.** In the capped, unit-margin model of [ONE](ONE.md), let $0<r<\infty$ be the critical loss and write
$$W(r-\delta)\sim c\,\delta^{-h}\qquad(\delta\downarrow0).$$
Put $K=\mathbb Q(r)$. The following is the exact list, with the ordinary real ordering.

| Parameter | Possibilities |
| --- | --- |
| $r$ | Any positive real algebraic number |
| $h$ | Any positive integer |
| $c$ for $h=1$ | Every element of $K$ greater than $1+r$, and the endpoint $1+r$ exactly when $r$ is rational |
| $c$ for $h\ge2$ | Every positive element of $K$ |

Every triple occurs with **all** labels other than the target serving as rivals. The restriction to the number field uses [THREE-LIMIT](THREE-LIMIT.md). The uniqueness, near-uniformity and rapid absorption in the game theorem are separate guarantees. Exact prescription of $c$ does not require them.

## 1. A rational matrix pair with a prescribed normalization

Write $\theta=r/(1+r)$, $d=[K:\mathbb Q]$ and $J=\mathbf1\mathbf1^T$ of size $d$. Fix any $\mu\in K$, $0<\mu<1$. We construct rational matrices $D,Q$ with
$$0<D<Q<J,\quad Q\text{ invertible},\qquad
D y=\theta Q y,\quad x^TD=\theta x^TQ,\quad x^T Q y=\mu. \tag{1}$$
Here $x,y$ are positive probability vectors, each a rational basis of $K$ in the sense that its $d$ entries form a basis. We can approach $Q=\mu J$, $D=\mu\theta J$ and uniform $x,y$ as closely as desired. The pencil $D-\theta Q$ has nullity one.

Take a rational companion of the minimal polynomial of $\theta$. By a real similarity its simple right and left eigenvectors at $\theta$ can be set to $\mathbf1/d$ and $\mathbf1^T$ by matching the eigenline and complementary kernel. Approximate that similarity by rational ones. For the resulting rational matrix $T$ normalize its positive eigenvectors by
$$Ty=\theta y,\quad v^TT=\theta v^T,\quad \mathbf1^Ty=v^Ty=1.$$
They have entries in $K$ by linear solution and approach the indicated uniform and constant vectors. For either vector the rational span of its entries is nonzero and stable under multiplication by $\theta$, so is all of $K$. Hence there is a unique **rational** vector $t$ with $v^Tt=1/\mu$.

Set $u=\mathbf1/(d\mu)$. Begin with $Q_0=\mu\mathbf1 v^T$. It satisfies $Q_0t=\mathbf1$ and $u^T Q_0=v^T$. Add an arbitrarily small linear map with kernel the line of $t$ and image $\ker u^T$. This makes the matrix invertible while preserving both equations, by the direct sums on source and target. In dimension one no addition is needed. Now approximate this invertible matrix by a rational $Q$ in **just** the affine space $Qt=\mathbf1$. This space is defined over the rationals. For sufficiently close approximation $v^T Q^{-1}$ is positive and close to $u^T$, and
$$v^TQ^{-1}\mathbf1=v^Tt=1/\mu.$$
Set $x^T=\mu v^T Q^{-1}$, $D=QT$. Since $Q_0T=\theta Q_0$, first choosing the similarity, then the perturbation and last the approximation gives all open inequalities and approximations claimed. The basis property for $x$ follows by invertible rational transformation and nonzero field scaling. This proves (1). The added affine constraint prescribes the coefficient in the cost problem.

## 2. From counts to disjoint signs

Use $b$ copies of each coarse action. In block $(i,j)$ put a word indexed modulo $b$ containing $bD_{ij}$ wins, $b(Q-D)_{ij}$ losses and $b(1-Q_{ij})$ continuations. Use its symbol at row index minus column index, cyclically. Take common multiples clearing all denominators. Denote by $P,N$ the disjoint win and loss indicators. Spread $x,y$ uniformly over their respective copies to give probabilities $X,Y$. By row and column counts
$$G=P-rN,\quad GY=0,\quad X^TG=0,\quad X^TNY=\mu/(1+r). \tag{2}$$
The game matrix at $\theta$ is $(1-\theta)G$. These counts survive arbitrary cyclic translation of each word.

**Separation lemma.** When both sign densities in each block are bounded below by a positive constant, for all sufficiently large admissible $b$ one can ensure the following even after arbitrary independent translations. In any common coarse row any two distinct clone columns have a witness row of each ordered pair of opposite signs. The transposed condition holds too.

Choose independent uniform arrangements with the prescribed counts. For two different words consider every relative translation. For a word compared to itself consider every nonzero relative translation. In the latter case the displacement permutation has at least $b/3$ disjoint pairs by a matching on each cycle. For different words all $b$ comparisons are disjoint within each word. If both sign densities are at least $\gamma$, reveal $\lfloor\gamma b/4\rfloor$ disjoint trials. The conditional chance of the specified signs in each trial is at least $\gamma^2/4$ by the remaining counts, including draws without replacement in one word. Failure is exponentially unlikely and there are only polynomially many tests, including the transposed tests. This proves the lemma. For closures use $X_e=P_e$ and $H_e=\{i_*\}\cup(A\setminus N_e)$ for each column $e$ and target $i_*$. Separation ensures the marker-free condition of [ONE, §1](ONE.md).

## 3. Removing extraneous null vectors

For the game we may vary $\mu$. Start with (1) very close to complete absorption and uniform play. Clear denominators by $L$. Take a sufficiently large prime $p$, set $b=p$ and replace $D,Q$ by $\lfloor p/L\rfloor L/p$ times themselves. This preserves $x,y,\theta$ and changes $\mu$ by the same factor. The sign lower bounds persist. Choose separated words by §2.

Take $p$ such that the $p$th cyclotomic polynomial is irreducible over $K$. All but finitely many primes work. Indeed distinct prime cyclotomic fields have intersection $\mathbb Q$, by the degree of the cyclotomic field for the product of the primes. The finite extension $K$ has only finitely many intermediate fields, by passing to its normal closure. Hence for all but finitely many primes the intersection with $K$ is trivial and the degree is unchanged since the cyclotomic extension is Galois.

On complex Fourier modes in the cyclic coordinate, $G$ splits into $p$ matrices of size $d$. At frequency zero this is the coarse pencil times a nonzero constant, of rank $d-1$. At any other frequency $k$ every entry is nonzero. Indeed the word with numerical symbols $1,-r,0$ evaluated at a primitive $p$th root cannot vanish. Its polynomial has degree at most $p-1$ and a nonconstant list of $p$ coefficients. A multiple of the cyclotomic polynomial in that range has constant list.

Translate just the diagonal words, one at a time. Inductively make each leading principal minor of a given size nonzero at every nonzero frequency. At size $j$ the new diagonal entry is multiplied by $\zeta^{ks}$ under translation by $s$, up to the Fourier sign convention, with $\zeta$ a primitive root. The coefficient of this factor in the determinant is nonzero by the preceding minor, starting with empty minor 1. Each frequency forbids at most one of $p$ translations. There are only $p-1$ frequencies, so a choice always exists. Smaller minors are unchanged. Thus $G$ has rank $dp-1$ and all separations survive.

## 4. Optimality and uniqueness

Here rows maximize and columns minimize. A stationary player using $X$ or $Y$ equalizes the conditional expectation of the terminal payoff minus $\theta$, multiplied by the event of absorption on that stage, to zero against every opposing move. By the counts either equalizer forces conditional absorption probability at least $\min Q_{ij}>1-\varepsilon$, using the rescaled $Q$. Summing over time gives expected reward $\theta$ against any history-dependent opponent. This works for the terminal payoff and for the limiting average with the indicated absorbing rewards. For rational rewards $l<u$ use the same construction with $\theta=(\alpha-l)/(u-l)$ for any algebraic $\alpha$ strictly between them. On perpetual play the running reward stays zero. The equalizers still force absorption, so no affine-change assumption on perpetual histories is needed.

Any optimal row strategy has initial law $a$ satisfying $a^T G\ge0$. Otherwise the opponent plays one profitable pure response and reverts to the column equalizer, giving strictly less than $\theta$. Since $Y$ is positive, $a^TGY=0$ forces equality on every column. Nullity one gives $a=X$. The same argument holds at each feasible live history. If the law differs there, play the opposite equalizer before that history, deviate for one round there, then return to the equalizer. By induction all earlier laws coincide with the fully supported optimal ones, so the given feasible history has positive probability. The deviation strictly improves the opponent's expectation, a contradiction. The column argument is symmetric. Either probability vector generates $K$ by §1. This proves the game theorem.

The endpoints 0 and 1 for binary rewards are realized by constant absorption. For necessity of algebraicity even for general rational absorbing games see [Asadi and Chatterjee](https://arxiv.org/pdf/2609.11583). For our equalizers it also follows from the rational determinant pencil of corank one with nonzero derivative, since $X^T(P+N)Y>0$.

## 5. A sharp endpoint for the cost

For clarity the cost is the minimum of $\mathbf1^Tz$ over **nonnegative integers** with $(P-(r-\delta)N)z\ge\mathbf1$, and infinity if infeasible. The threshold means feasibility at all sufficiently small positive $\delta$ but no strict positive output at $\delta=0$. [ONE, §1](ONE.md) proves that this is exactly the worst unit-margin cost over all admissible realizations of the given closure.

At the threshold choose a probability row $a^T$ with $a^TG\le0$ by separation. Since
$$G+\delta N=(1-\delta/(1+r))G+\delta(P+N)/(1+r),$$
every feasible vector costs at least $(1+r)/\delta$. If $h=1,c=1+r$, pass to a limit $b_*$ of optimal vectors divided by their lengths. Then $G b_*\ge0$ and $a^T(P+N)b_*=1$ by the same inequality. On the product of the two supports all entries are signed and $a^TG b_*=0$. On these supports the row and column averages of $P$ against $b_*,a$ are all $\theta$, by the two saddle inequalities. Thus a rational finite matrix game has value $\theta$, which must be rational by linear programming. Consequently $r$ is rational too. Conversely for rational $r$ use the one-block construction with win fraction $\theta$ and loss fraction $1-\theta$ and no blanks. The separation lemma still works. Taking equal integer counts per column reaches the lower bound to within the fixed number of columns.

### Every interior simple coefficient

For prescribed $c>1+r$ in $K$, set $\mu=(1+r)/c$ and use (1)–(2) without prime rescaling. Put $s=X^TNY=1/c$. The rank on vectors constant in each coarse block is $d-1$ and the two kernels there are the lines of $X,Y$. For any feasible $z$, $X^T(G+\delta N)z=\delta X^TNz\ge1$. Along a subsequence with $\delta |z|$ bounded, a limit of $\delta z$ must have nonnegative $G$-output. This output vanishes by positivity of $X$. Averaging over simultaneous cyclic translations therefore makes the limit a multiple of $Y$ with the same mass and same $X^TN$ evaluation. Its mass is at least $1/s$.

For the matching **integer** upper bound take any $\eta>0$. There exists a real correction $w$, constant within each block, with
$$Gw=(1+\eta)(\mathbf1-NY/s),$$
by the rank assertion and annihilation by $X^T$. The vector $(1+\eta)Y/(s\delta)+w$ has margins approaching $1+\eta$. Its entries need not be integral. But the line of $Y$ on the $d$ block coordinates is dense modulo one by rational independence of the entries of $y$ and the continuous Kronecker theorem. For any prescribed accuracy, compactness supplies a **bounded** adjustment of the line parameter sending our vector to within that accuracy of integers, uniformly over starting points. Indeed a finite segment of the orbit is a net for the torus. The adjustment has zero $G$-effect and $O_\eta(\delta)$ margin effect at the current parameter. Use accuracy small enough that rounding loses less than $\eta/2$. All entries are eventually positive. Letting $\eta$ go to zero gives the limit $1/s$, with the lower argument applied to minimizing counts. The constructed counts can be taken constant within each clone block.

## 6. Coupling layers gives every positive coefficient

Take $h\ge2$. Build $h$ diagonal blocks as in §5 with $s_j=\mu_j/(1+r)$ and common clone count $b$. Below the diagonal put all zeros. In **every** strictly upper block put cyclic signs with rational win and loss densities $a_0,b_0>0$ in each coarse pair, $a_0+b_0<1$, such that
$$\kappa=r b_0-a_0>0.$$
Clear denominators with $b$. Choose rational $0<b_0<1/(1+r)$, then take positive rational $a_0$ approaching $r b_0$ from below. Thus $\kappa$ can be arbitrarily small. The first coarse row has positive densities of both signs in every coarse column, so the separation lemma applied there makes the entire assembly a marker-free closure. These two signs in the couplings are useful. Small propagation of a deficit by itself need not preserve the copoint conditions.

At the critical parameter the first left equalizer excludes any use of later columns by a vector with nonnegative output. Thus strict positivity is impossible. The upper construction below works at all slightly smaller losses, so $r$ is exactly the threshold. The coefficient is
$$c=\frac{\kappa^{h-1}}{\prod_{j=1}^h s_j}. \tag{3}$$

To see this, use $z_j$ for the counts on group $j$, $T_j=|z_j|$, $q_j=h+1-j$, and $\kappa_\delta=\kappa-\delta b_0$. Multiplying row block $j$ by its positive left equalizer gives
$$\delta X_j^TN_j z_j\ge1+\kappa_\delta\sum_{k>j}T_k. \tag{4}$$
For a lower limit it suffices to treat sequences with $\delta^h\sum T_j$ bounded. Then (4) implies $T_j=O(\delta^{-q_j})$ successively. Take limits of all $\delta^{q_j}z_j$ along a subsequence. The contributions of later blocks vanish at that scale, so every limiting vector has nonnegative diagonal output. As in §5 the output is zero and averaging gives $t_jY_j$, where $t_j=\lim\delta^{q_j}T_j$. Scaling (4) by $\delta^{q_j-1}$ and passing to the limit gives $s_h t_h\ge1$ and $s_jt_j\ge\kappa t_{j+1}$ for $j<h$. This proves the lower bound.

For the upper bound use counts constant within clone blocks, starting with §5 on layer $h$. Every preceding layer $j$ now has uniform required margin
$$R_j=1+\kappa_\delta\sum_{k>j}T_k.$$
There exist real nonnegative constant-within-block counts of cost $(1+o(1))/(s_j\delta)$ giving unit margins, by §5. Multiply by $R_j+C$ and round up within each block, with $C$ exceeding $r$ times the number of diagonal columns. The rounding cannot lose more than $C$ per row and $R_j$ diverges for $j<h$. Thus the displayed recursions for the limiting masses are achieved with equality, using the limit in §5 for the final group. This proves (3).

Finally choose any rational $\mu_2,\ldots,\mu_h$ in $(0,1)$. For the desired $c\in K_{>0}$ take $\kappa$ small enough that
$$\mu_1=\frac{(1+r)^h\kappa^{h-1}}{c\prod_{j=2}^h\mu_j}\in(0,1).$$
This lies in $K$ and (1) realizes it exactly. The threshold and exponent restrictions follow from [ONE, §§5–6](ONE.md). The arithmetic restriction on the coefficient uses the separate argument in [THREE-LIMIT](THREE-LIMIT.md). This completes the spectrum.

## 7. Credit and scope

[Asadi and Chatterjee, §8](https://arxiv.org/pdf/2609.11583#page=21) explicitly ask about deterministic absorbing games. Their rational matrix method underlies §1. [Chatterjee, Doyen, Gimbert and Henzinger](https://lsv.ens-paris-saclay.fr/~doyen/papers/Randomness_for_Free_J.pdf) already use cyclic randomness simulation. For the basic existence statement one can simply clone actions and use the simultaneous offsets, as in [ONE, §7](ONE.md). The additional steps here are the prescribed field normalization, the separation and rank conditions together, uniqueness with arbitrary proximity to immediate absorption and uniform play, and the full leading-coefficient classification. None of these arguments gives a minimal action count for binary terminal rewards. See [SMALL](SMALL.md) for a different size result with rational rewards. These are proposed proofs, without formal replay or a historical priority claim.

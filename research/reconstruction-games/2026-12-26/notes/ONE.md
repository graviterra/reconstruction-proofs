# The cost of forced release at finite and infinite score thresholds

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Research note · Written proofs, no formal verification or priority claim

## What changes when scores have a cap?

Suppose we know all the one-probe inferences, have lost the scores, and must guarantee that a target wins against a fixed set of rivals. The [two-copy preprint, Theorem 5](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/closure-rigidity/2026-12-25/article.pdf) distinguishes eventual release from possible permanent hiding. The cost can depend on the available scores even if eventual release is guaranteed.

The main results here give two different exponents determined by the one-probe closure.

* **Infinite threshold.** With integer scores between 0 and $M$, the worst first win has degree $D-1$ in $M$, where $D$ is the number of simultaneous deletion rounds. We obtain sharp finite bounds for every layer profile, the leading coefficient, and its entire spectrum. Every positive rational occurs at every depth $D\ge3$. Periodic fluctuations of arbitrary least period can already enter the second coefficient.
* **Finite threshold.** Allow a real cap, normalize a favorable gap to at least one and ask for a total margin of one. At a finite positive breakdown threshold $r$ for the loss parameter $\lambda=M-1$, the worst cost is asymptotic to $c(r-\lambda)^{-h}$. A second deletion procedure at the single point $r$ computes $h$. Each counted round uses at least two rivals. We give a formula for $c$ that retains the integer effects even for irrational $r$.

The second result also applies to arbitrary rectangular matrices whose entries are $1,0,-\lambda$ in a fixed pattern. The integer condition concerns how often an action can be used.

**Threshold spectrum.** Section 6 realizes every positive real algebraic threshold independently of the positive integer exponent, using only the target and its rivals. Section 7 applies the same signed matrices to deterministic recursive absorbing games.

## 1. A single worst table

Let $C$ be a closure on finite $V$ fixing the empty set. Fix $i\in V$ and $\varnothing\ne A\subseteq V\setminus\{i\}$, with $m=|A|$. A finite nonempty family of score columns realizes $C$ if $b\notin C(S)$ exactly when one column puts $b$ strictly above every member of $S$. A word adds columns, with repetitions. We require the total score of $i$ to exceed each rival's by at least one.

For $\lambda\ge0$ let $W(\lambda)$ be the worst minimum word length over realizations with scores in $[0,1+\lambda]$, subject to the convention that every positive difference $s_i-s_a$ on a column is at least one. We may require this for all $a\ne i$. Infinity means impossibility. For integer $\lambda$ the answer is unchanged if all scores must be integers, in which case this is exactly the first strict win. For real scores the normalization and unit total margin are part of the question.

Let $X$ range over the family $\mathcal X_i$ of copoints at $i$, the inclusion-maximal closed sets omitting $i$. Put
$$
 H_X=C(X\cup\{i\}),\qquad P_X=A\cap X,\qquad N_X=A\setminus H_X.
$$
Let $P,N$ be their incidence matrices with rows indexed by $A$. Write $G(t)=P-tN$. All vector inequalities are componentwise and $|x|$ denotes the sum of the coordinates of a nonnegative vector.

**Proposition 1.** We have the exact formula
$$
 W(\lambda)=\min\{ |x|: x\in\mathbb Z_{\ge0}^{\mathcal X_i},\quad G(\lambda)x\ge\mathbf1\}. \tag{1}
$$
One table attains the worst values for all $A$ at a fixed $i$ and cap. The same statement holds for arbitrary strictly positive required margins in place of $\mathbf1$.

**Proof.** For each $X$ with $P_X\ne\varnothing$, every realization has a column beating $X$ at $i$. Its strict lower section is closed and therefore exactly $X$ by maximality. Its weak lower section contains $H_X$. As the target scores at least one, the vector of advantages dominates the column $P_X-\lambda N_X$. Copoints with empty $P_X$ cannot help in (1) and may be discarded.

Conversely use a column for every closed $Z$, scoring $0$ on $Z$, $1$ on $C(Z\cup\{i\})\setminus Z$ and $1+\lambda$ elsewhere. All lower cuts are closed and every $Z$ occurs, so the table realizes $C$. Columns with $i\in Z$ have nonpositive advantages. Every other column is dominated in advantages by the column of any copoint extending $Z$, by monotonicity of closure. Deleting useless columns and replacing the others therefore gives (1). This is an optimization consequence of the preprint's three-level construction. ∎

**Realization lemma.** Any finite nonempty menu of disjoint pairs $(P_e,N_e)$ of subsets of $A$ can be used in (1) for some closure. Give each column its own extra label $b_e$. Generate the closed sets by intersections from $V,\varnothing$ and
$$
 X_e=P_e\cup\{b_e\},\qquad H_e=(A\setminus N_e)\cup\{i,b_e\}.
$$
The $X_e$ are incomparable. Every closed set omitting $i$ lies in one of them. The only generators containing $X_e\cup\{i\}$ are $H_e$ and $V$, as required. The extra labels are excluded from $A$. Without auxiliary labels the same intersection construction works whenever the nonempty $X_e=P_e$ are incomparable and $X_e\subseteq H_f$ implies $H_e\subseteq H_f$, with $H_e=\{i\}\cup(A\setminus N_e)$.

Feasibility of (1) is equivalent to $G(\lambda)x>0$ for some nonnegative real $x$, by rational approximation and rescaling. It is monotone in $\lambda$ and open relative to $[0,\infty)$. Thus either there is never a win, or the feasible interval is $[0,r)$ with $0<r\le\infty$.

## 2. Infinite threshold and two sharp bounds

Start with $B=A$. Simultaneously remove
$$
 L= B\cap\bigcup_{X:N_X\cap B=\varnothing}P_X.
$$
Repeat on the remainder, numbering the nonempty layers $L_0,\ldots,L_{D-1}$. If deletion stalls at nonempty $B$, every action helping on $B$ also hurts there. Summing its margins over $B$ gives a nonpositive result for $\lambda\ge |B|-1$. Conversely the upper construction below works for every cap if the process exhausts $A$. This recovers the qualitative obstruction in the preprint’s Theorem 5.

Assume exhaustion. Write $m_j=|L_j|$ and give column $X$ level $k=0$ if $N_X=\varnothing$, otherwise one plus the greatest layer index of a loss. Its gains occur only in layers $\le k$. A positive level $k$ incurs a loss in $L_{k-1}$. Each row of $L_j$ is gained by a level $j$ column. Columns at level $D$ are allowed.

**Theorem 2.** For integer $M=1+\lambda\ge2$, let $R$ be the minimum of $T_0$ over nonnegative integer counts $t_0,\ldots,t_D$, with
$$
 T_j=\sum_{k=j}^D t_k,\qquad T_j\ge1+M\left\lceil t_{j+1}/m_j\right\rceil\quad(0\le j<D).
$$
Then
$$
 R\ \le\ W(M-1)\ \le \frac{\prod_{j=0}^{D-1}(1+(M-1)m_j)-1}{M-1}
 \ \le\ 1+M+\cdots+M^{m-1}. \tag{2}
$$
Both profile bounds are exact for every fixed positive list $(m_0,\ldots,m_{D-1})$. The upper bound needs no extra labels. The lower construction allows extra labels.

**Proof of the upper bound.** Work backwards. If the later layers have cost $T$, choose one witnessing column per row of layer $j$ and use it $1+(M-1)T$ times. The columns do no harm to their own or later layers, and each current row recovers even the largest possible deficit. The update $T\mapsto T+m_j(1+(M-1)T)$ gives the product starting from zero. Use $1+(M-1)m_j\le M^{m_j}$ for the last inequality.

For equality at the specified profile use exactly one column per rival, gaining that rival alone and losing on every strictly earlier layer. This menu satisfies the realization lemma without extra labels. Each row now requires exactly the displayed number of its own columns once all later counts are fixed, so backward minimization attains equality. Singleton layers attain the absolute maximum.

**Proof of the lower bound.** For a winning word let $t_j$ count columns at level $j$. Only the $T_j$ columns at levels at least $j$ can help on $L_j$. Of the $t_{j+1}$ columns at the next level, each harms at least one member of $L_j$. Some rival suffers at least $\lceil t_{j+1}/m_j\rceil$ such losses. Its margin is at most $T_j$ minus $M$ times this number, as a loss replaces a potential $+1$ by $1-M$. This proves the constraints. Higher levels may skip losses on $L_j$, so the numerator uses the single count $t_{j+1}$.

For sharpness, the safe column gains all of $L_0$. At each level $1\le k\le D$ provide one option per $a\in L_{k-1}$, losing just on $a$ and gaining all other rivals in layers of index at most $k$. There are no other losses. Use the realization lemma with markers. The deletion process has exactly the specified layers. At each level distribute its count as evenly as possible among its options. Every row now has the required margin by the constraints. ∎

At fixed $m,D$, the upper endpoint is largest for layer sizes differing by at most one. Moving one rival between factors, from a layer of size $u$ to one of size $v$ when $u\ge v+2$ increases their two-factor product by $(M-1)^2(u-v-1)$.

## 3. The leading coefficient and the limiting proportions

Write $E_j$ for the columns of level $j$. For row set $L_j$ use $P_{jj}$ and $N_{j,j+1}$ for the blocks with column sets $E_j$ and $E_{j+1}$, respectively.

**Theorem 3.** Suppose deletion exhausts $A$. Let $c_\infty$ be the minimum of $|y_0|$ subject to
$$
 \begin{aligned}
 &y_j\ge0\quad (0\le j<D),\quad y_{D-1}\text{ integral},\\
 &P_{D-1,D-1}y_{D-1}\ge\mathbf1,\qquad
 P_{jj}y_j\ge N_{j,j+1}y_{j+1}\quad(0\le j<D-1).
 \end{aligned} \tag{3}
$$
As $\lambda\to\infty$ through real values,
$$
 W(\lambda)\sim c_\infty\lambda^{D-1}.
$$
For integer $\lambda$ the function is eventually a quasi-polynomial. Every constituent polynomial has degree $D-1$ and leading coefficient $c_\infty$. When $D=1$, $W$ is eventually the exact safe-cover number.

**Proof.** The program is feasible by covering backwards and positive since each column at level $j+1$ incurs a loss in layer $j$, giving $|y_{j+1}|\le m_j|y_j|$. Thus cost sublevels are bounded, the minimum exists and is rational by fixing the last integer vector and solving a rational linear program.

The upper construction in (2) with ceilings for real $\lambda$ gives cost $O(\lambda^{D-1})$. Given any winning counts of that order, set $T_j=\sum_{k\ge j}|x_k|$ by level. On the residual set $B_j=\bigcup_{\ell\ge j}L_\ell$, every column of higher level incurs at least one loss, while gains are confined to levels at least $j$. Summing the rows gives
$$
 \lambda T_{j+1}\le |B_j|T_j.
$$
Consequently $T_j=O(\lambda^{D-1-j})$ and $T_D=0$ eventually by integrality. Along a subsequence $x_j/\lambda^{D-1-j}$ converges to $y_j$, with the last block eventually constant. For a row in $L_j$ the only gains surviving this scaling come from level $j$ and the only losses from level $j+1$. This proves (3) and the lower limit.

Conversely start at the terminal block of any solution of (3). Work backwards, rounding $\lambda^{D-1-j}y_j$ up coordinatewise. On $L_j$ for $j<D-1$, the unfilled deficit after rounding and all previous repairs is at most $O(\lambda^{D-2-j})$ per row. Indeed the leading terms satisfy (3), the losses from levels $j+2$ and higher have this smaller order, and the repair error in the next level is multiplied by $\lambda$. At the last level there is no rounding error. Supply each deficit by copies of its own level witness, doing no harm to the same or deeper layers. This inductive construction realizes the prescribed limits and proves the upper limit.

For positive integer $\lambda$, impose the polynomial upper bound in (2) as an extra bound on the sum of counts. The continuous region is bounded and the integer optimum unchanged. [Shen, Theorem 1.3](https://arxiv.org/pdf/1510.01343#page=2), applied to the negative objective, gives eventual quasi-polynomiality. The limit just proved forces the common degree and coefficient. ∎

Thus (3) describes every accumulation point of scaled optimal words. Every optimum of (3) can in turn be reached by asymptotically optimal words. In particular the last layer retains integer counts, even as the length tends to infinity.

For $D\ge2$ the **smallest and largest** possible leading coefficients at the prescribed profile are
$$
 \frac{1}{\prod_{j=0}^{D-3}m_j}
 \quad\text{and}\quad \prod_{j=0}^{D-1}m_j
$$
with empty product one. Indeed, a positive integral count at the last level incurs a full unit loss on some preceding rival, forcing $|y_{D-2}|\ge1$. Then $m_j|y_j|\ge |y_{j+1}|$ gives the first bound. The lower construction of Theorem 2 attains it in (3) by one last column and unit total mass at level $D-2$, followed by equal distribution of each level's losses over the preceding layer. The upper bound and its equality case follow from (2).

## 4. Every possible coefficient and arbitrary second-order periods

**Theorem 4.** With no additional labels beyond $A\cup\{i\}$, the possible leading coefficients at $D=1$ are the positive integers, at $D=2$ exactly the rationals at least one, and at every $D\ge3$ all positive rationals.

In fact for positive integers $p,q$, with $p\ge q$ when $D=2$, one can realize for every integer $M\ge\max(2,q)$
$$
 \boxed{W(M-1)=1+M+\cdots+M^{D-2}
                  +M^{D-2}\left\lceil\frac{pM}{q}\right\rceil.} \tag{4}
$$
In lowest terms the least eventual period is precisely $q$.

**Proof.** Necessity follows from Theorem 3 and the lower coefficient bound. A single layer of singleton gains realizes every positive integer at depth one.

For depth two use $p$ base rivals and one last rival. Safe columns gain all possible $q$-subsets of the base. The final column gains the last rival and loses to the whole base. Its count can be taken to be one, since more copies only harm earlier rows. Each base row needs $M$ gains. The minimum number of columns is $\lceil pM/q\rceil$ by counting and by splitting consecutive cyclic lists of the $p$ labels into groups of $q$, extending the last group if necessary. No group repeats a label. The realization lemma needs no markers here.

For depth three take $q$ base rivals $a$, $p$ middle rivals $b$, and one last rival $z$. Use the following menu.

| Type | Gains | Losses |
|---|---|---|
| Safe | All base rivals | None |
| Middle, one per $(a,b)$ | All base rivals except $a$, and $b$ | $a$ |
| Last | $z$ | All base and middle rivals |

Each middle enlarged set is $V\setminus\{a\}$. The last enlarged set is $\{i,z\}$. The copoints are incomparable and the containment condition in the realization lemma holds, so this too uses no markers.

Use the last column once. Each middle rival requires $M$ of its own columns. Among $s\ge pM$ middle columns, some base rival receives at least $\lceil s/q\rceil$ losses. With $u$ safe columns, the base constraints are exactly $u+s\ge M+M n_a$ for each $a$, where $n_a$ is its number of middle losses. Thus minimum cost is attained at $s=pM$ with losses distributed as evenly as possible. Indeed $u+s\ge\max(s,M+M\lceil s/q\rceil)$ is nondecreasing in $s$, and the second term dominates when $M\ge q$. This gives (4) for $D=3$.

To prepend one layer add a new rival, one safe singleton gain on it and a loss to it on every old column. Preserve all other incidences. The realization lemma still applies without markers. The old optimum $T$ becomes $1+MT$, giving all greater depths.

Finally the bounded term $\lceil pM/q\rceil-pM/q$ vanishes precisely at multiples of $q$ for coprime $p,q$. In (4) it multiplies $M^{D-2}$. Any eventual quasi-polynomial period must preserve this coefficient, by comparing polynomials on infinite common residue classes. Hence it is divisible by $q$. ∎

## 5. What happens at a finite threshold?

Assume now $0<r<\infty$. Write $G=G(r)$ and $\delta=r-\lambda>0$, so the current matrix is $G+\delta N$. All constructions below need only $P,N$ with disjoint binary supports. For a current nonempty row set $S$, call a vector $x\ge0$ admissible if $G_Sx\ge0$. Say a column touches a row if it has a gain or loss there.

Repeat the following round starting with $S=A$.

1. Remove the set $F$ of rows with $(Gx)_a>0$ for some admissible $x$ on $S$. Put $B=S\setminus F$. If $B$ is empty, stop without charging a round.
2. Compute admissibility anew on $B$. Remove the set $L$ of rows in $B$ touched by some column used with positive weight in some admissible vector on $B$. Charge one round, and continue on $S=B\setminus L$.

All questions in a round are linear feasibility tests at $r$, by scaling a positive entry to at least one. At the initial step a free set equal to $A$ would contradict the threshold, because witnesses add.

**Theorem 5.** The procedure terminates, and the number $h$ of charged rounds satisfies
$$
 1\le h,\qquad h\left(1+\max(r,1/r)\right)\le m.
$$
For a positive finite constant $c_r$,
$$
 W(r-\delta)\sim c_r\delta^{-h}\qquad(\delta\downarrow0). \tag{5}
$$
In particular $h\le\lfloor m/2\rfloor$. The sharper bound is attained for every integer $r\ge1$ and every reciprocal of such an integer, with arbitrarily many rounds.

### Structure of a round

One vector can witness all strict gains on $F$, by addition. Every admissible vector on $B$ satisfies $G_Bx=0$. Otherwise adding a sufficiently large multiple of the free witness repairs $F$ without losing any strict gain on $B$, contradicting its definition.

When $B$ is nonempty, there exists such a neutral vector using a column that touches $B$. Indeed take feasible words as $\delta\downarrow0$, discard columns not touching $B$, normalize their mass to one and take a converging subsequence. Hence $L\ne\varnothing$. By addition choose a neutral vector touching all of $L$. Since $r>0$, each touched row sees both a gain and a loss. All its used columns that touch $B$ are supported on $L$ within $B$, and each has at least one loss there, or that column would give a free gain. Writing $\ell=|L|$, summing the neutral balances gives $r\le\ell-1$. Also select one of these columns gaining each row of $L$. Their sum has gains at least one per row and losses at most $\ell-1$ per row, so $r<1/(\ell-1)$ would give free gains. Here $\ell\ge2$ follows already from $0<r\le\ell-1$. This proves the bound and termination.

Add enough of the free witness to the neutral vector to obtain a vector $w$ with
$$
 G_Fw>0,\qquad G_Lw=0,\qquad N_Lw>0.
$$
It uses only columns untouched on the residual rows $B\setminus L$. Indeed both witnesses are admissible on $B$, so every touched row of $B$ belongs to $L$.

### Why each charged round costs a factor of $1/\delta$

For the lower bound let $T$ be the total count of columns touching $B$, and $T'$ the total touching $B\setminus L$. Write $s$ for the indicator of columns touching $B\setminus L$. Every $x\ge0$ satisfying $G_Bx\ge0$ has $s^\mathsf{T}x=0$ by definition of $L$. By the cone form of Farkas' lemma there exists $v\ge0$ with $v^\mathsf{T}G_B\le -s^\mathsf{T}$. Equivalently apply linear programming duality to maximizing $s^\mathsf{T}x$ under $-G_Bx\le0,x\ge0$, whose optimum is zero. Thus for any winning counts,
$$
 T'\le -v^\mathsf{T}G_Bx
 \le \delta v^\mathsf{T}N_Bx\le\delta |v|T.
$$
In the last charged round at least one row of $B$ has $(Gx)_a\le0$, requiring $T\ge1/\delta$. Chaining the estimates gives $\Omega(\delta^{-h})$.

For the upper bound first use real counts. Any trailing free rows can be served at bounded cost by their free witness. Work backwards through the charged rounds. The vector $w$ above gives margin at least a fixed positive multiple of $\delta$ throughout its own round and has no effect later. A multiple of order $(1+T)/\delta$ compensates a later word of length $T$. This gives $O(\delta^{-h})$. Multiply the real solution by a fixed factor greater than $1+r$ times the number of columns plus one, and round up. The total rounding loss on any row is at most $r$ times the number of columns. This proves the same order for integer counts.

### Exact leading limit with integer counts

We prove convergence in (5), including a variational description of the limit. Number the charged rounds $1,\ldots,h$ and group their rows as $U_j=F_j\cup L_j$. Write $U_{h+1}$ for any trailing free rows. Discard columns touching no rows and group all others into $E_j$ by the **last** $U_j$ they touch. Here $G_{jk},N_{jk}$ denote blocks on $(U_j,E_k)$. Blocks with $k<j$ vanish. The witness $w_j$ above can be restricted to $E_j$, since earlier columns have no effect on $U_j$.

For $1\le j\le h$, set $q_j=h+1-j$. Define the closed downward sets
$$
 \mathcal D_j=\overline{\{G_{jj}z-u:z\in Z_j,\ u\in\mathbb R_{\ge0}^{U_j}\}},
 \qquad
 Z_j=\begin{cases}
 \mathbb R_{\ge0}^{E_j}&j<h,\\
 \mathbb Z_{\ge0}^{E_j}&j=h.
 \end{cases}
$$
The bar denotes ordinary Euclidean closure. It permits arbitrarily accurate correction at an irrational critical value. This formula is a characterization, with no assertion that the integer closure is polyhedral.

**Leading constant.** Minimize $|y_1|$, with $y_j\ge0$ real for $j\le h$, $y_{h+1}\ge0$ integral, and impose
$$
 \begin{aligned}
 G_{h+1,h+1}y_{h+1}&\ge\mathbf1,\\
 G_{jj}y_j&\ge0 &&(1\le j\le h),\\
 [j=h]\mathbf1-N_{jj}y_j-G_{j,j+1}y_{j+1}&\in\mathcal D_j &&(1\le j\le h).
 \end{aligned} \tag{6}
$$
Empty final blocks are interpreted in dimension zero. The minimum equals $c_r$.

**Necessity.** Take a sequence of optimal integer counts realizing the lower limit in (5) after multiplication by $\delta^h$. The contraction in each charged round bounds all counts touching $U_j$ or later by $O(\delta^{-q_j})$, and all trailing counts by $O(1)$. Passing to a subsequence gives $\delta^{q_j}x_j\to y_j$ and $x_{h+1}=y_{h+1}$ eventually. Scaling the $U_j$ constraints by $\delta^{q_j}$ gives $G_{jj}y_j\ge0$. Scaling them instead by $\delta^{q_j-1}$ retains, apart from terms tending to zero,
$$
 G_{jj}(\delta^{q_j-1}x_j)+N_{jj}y_j+G_{j,j+1}y_{j+1}
 \ \ge\ [j=h]\mathbf1+o(1).
$$
The first term has the allowed form, integral in its argument at $j=h$. Subtract nonnegative slack and take limits to obtain (6). The terminal condition follows directly. The limit of scaled lengths is $|y_1|$.

**Sufficiency.** Fix any tuple in (6). We construct feasible counts whose scaled cost is arbitrarily close to $|y_1|$. Let $\epsilon>0$. Choose fixed positive constants $a_j$ backwards, with $a_{h+1}=0$ and the terminal perturbation interpreted as zero, so that on $L_j$
$$
 a_jN_{jj}w_j+G_{j,j+1}a_{j+1}w_{j+1}\ \ge\ 4\mathbf1.
$$
This is possible since $N_{jj}w_j$ is strictly positive there. Put $y'_j=y_j+\epsilon a_jw_j$ for $j\le h$ and $y'_{h+1}=y_{h+1}$. Then $G_{jj}y'_j$ is strictly positive on $F_j$ and zero on $L_j$. For the zero assertion use admissibility of $y_j$ on $B_j$, as it touches no later group.

Choose $z_j\in Z_j$ by (6) so that
$$
 G_{jj}z_j+N_{jj}y_j+G_{j,j+1}y_{j+1}
 \ \ge\ [j=h]\mathbf1-\epsilon\mathbf1.
$$
Replacing $y$ by $y'$ therefore supplies slack at least $3\epsilon$ on $L_j$. All these choices are fixed independently of $\delta$.

Use $x_{h+1}=y_{h+1}$. For $j<h$ round up the vector
$$
 \delta^{-q_j}y'_j+\delta^{1-q_j}z_j.
$$
For $j=h$ the bounded rounding error could consume the slack. Instead choose $t=\delta^{-1}+O_\epsilon(1)$ and a nonnegative integer vector $b$ with $\|b-ty'_h\|_\infty$ so small that $G_{hh}(b-ty'_h)$ has absolute entries less than $\epsilon$. Set $x_h=b+z_h$.

To justify this choice, in the compact torus modulo the integer lattice take the closure of $\{uy'_h:u\in\mathbb R\}$. For any desired accuracy finitely many points $u_l y'_h$ of the orbit form a net of that closure. Approximate $\delta^{-1}y'_h$ by one such point, and take $t=\delta^{-1}-u_l$. This is positive for small $\delta$. Rounding $ty'_h$ to nearest integers gives the assertion, including nonnegativity.

Now inspect each $U_j$ after scaling by $\delta^{q_j-1}$. The leading term on $F_j$ diverges positively, and on $L_j$ it is zero. On $L_j$ the next terms are the corrected expression above with $y'$ and $z_j$, up to $o(1)$ and the error less than $\epsilon$ at $j=h$. For $j<h$ the scaled rounding errors vanish since $q_j\ge2$. All terms from groups beyond $j+1$ vanish at this scale. The required right side tends to $[j=h]\mathbf1$, so the positive slack ensures feasibility for all sufficiently small $\delta$. Trailing constraints persist because $N\ge0$. Thus the upper limit of scaled costs is at most $|y'_1|$. Letting $\epsilon$ tend to zero and applying this conclusion to the tuple obtained from the lower limit proves convergence, attainment in (6), and (5). Positivity and finiteness follow from the order bounds. ∎

### Sharpness and examples

**Every possible number of charged rounds.** Take $h$ ordered groups of $k+1$ rows each, $k\ge1$. In each group make one column per row. The column gains its own row and loses on the other $k$ rows in that group. In addition it loses on every row of every strictly earlier group, if present. These are all entries. The threshold is $1/k$. Interchanging the gains and losses *inside* each group gives threshold $k$.

Indeed at the stated threshold every column sums to zero on its own group. Summing margins over the first group rules out any use of later columns in an admissible vector. The uniform first-group mixture is neutral there and touches every first-group row. Thus the first group is exactly the first charged layer, and the argument repeats. For smaller parameters each uniform mixture is strictly positive in its own group and affects only earlier groups, so backwards construction gives feasibility. The realization lemma supplies closures for these matrices. Hence the bound in Theorem 5 is sharp.

**A persistent integer penalty.** Use five rivals, one hub and four leaves. One column gains the hub and loses on all leaves. Each other column gains just its own leaf and loses on the hub. With hub count $n$ and leaf counts $n_j$, the constraints are
$$
 n-\lambda\sum_j n_j\ge1,\qquad n_j-\lambda n\ge1.
$$
Both real and integer counts have threshold $r=1/2$, with $h=1$. For real counts the least $n$ is $(1+4\lambda)/(1-4\lambda^2)$, with all leaf constraints tight. Thus $\delta$ times the fractional optimum tends to $9/4$.

For integer counts take all $n_j=\lceil 1+\lambda n\rceil$ at their smallest value. Write $x=\delta n$, $z=n_j-n/2\in\tfrac12\mathbb Z$. The inequalities are
$$
 x+z\ge1,\qquad 2x-4\lambda z\ge1.
$$
If $z\le0$ then $x\ge1$, and if $z\ge1/2$ then $x\ge1/2+\lambda$. Conversely an even $n$ just above $1/\delta$ and $z=0$ work. Since $\sum n_j\ge4\lambda n+4$, the scaled integer optimum tends to $3$. The limiting cost ratio is **$4/3$**. Real mixture values alone therefore lose part of the answer.

**An irrational threshold.** With two leaves in place of four the same elimination gives $r=1/\sqrt2$. More generally a hub and $k$ leaves have $r=1/\sqrt k$. All these examples are single charged layers. For non-square $k$ the integer and real leading constants here agree. To see this, real optimal counts are $n^*=(1+k\lambda)/(1-k\lambda^2)$ and $n_j^*=1+\lambda n^*$. For fixed small $\eta>0$ scale this solution by $1+\eta$. A bounded adjustment of the hub count to an integer $n$ can make every $\lambda n+1+\eta$ within $\eta/(2k)$ of an integer. Indeed finitely many integer multiples of $1/\sqrt k$ form an $\eta/(4k)$-net modulo one by irrational rotation, and the same multiples of $\lambda$ give an $\eta/(2k)$-net for all sufficiently small $\delta$. Start at the nearest integer to $(1+\eta)n^*$ and add one of those bounded offsets. The adjustment changes the hub margin before leaf rounding by $(1-k\lambda^2)O_\eta(1)=o(1)$. Rounding the common leaf count now costs at most $\eta/2$ in hub margin and less than $\eta$ on each leaf. This proves the matching upper limit as $\eta\downarrow0$.

## 6. Which finite thresholds exist?

**Theorem 6.** The pairs $(r,h)$ that occur in (5), even when $A=V\setminus\{i\}$, are exactly
$$
 \{\text{positive real algebraic numbers}\}\times\mathbb Z_{\ge1}.
$$
Moreover every charged layer has at least $[\mathbb Q(r):\mathbb Q]$ rows, giving the additional bound $h[\mathbb Q(r):\mathbb Q]\le m$.

**Necessity.** In one charged layer restrict to its rows $L$ and all columns touching $L$ but no remaining row of $B\setminus L$. Their critical matrix has no strictly positive output, since this would give free gains on $B$. It has a neutral vector touching every row and hence gives strictly positive output for every lower parameter. Minimize real cost for unit margins on this restricted matrix. Along any sequence increasing to $r$, optimum costs diverge by compactness of bounded sublevels. At each parameter take an optimal vertex. On its $k\le |L|$ positive coordinates it solves a square system formed by $k$ independent tight rows, the remaining coordinates being zero. Pass to a subsequence with the same square submatrix. Its determinant is a nonzero integer polynomial of degree at most $k$. It vanishes at $r$, since otherwise the solutions stay bounded. This proves necessity and the degree bound.

**Step 1 for sufficiency.** We use the positive rational matrix conclusion of [Asadi and Chatterjee, Sections 5–6](https://arxiv.org/pdf/2609.11583#page=9). Here is a short independent derivation. For a positive real algebraic number $r$ take a rational companion matrix $C$ of its minimal polynomial. It has a simple eigenvalue $r$. Choose right and left eigenvectors $u,v$ with $v^\mathsf{T}u=1$. By a real change of basis make both strictly positive, for example by mapping $u$ to the all-ones vector and the kernel of $v^\mathsf{T}$ onto the hyperplane of vectors with coordinate sum zero. A sufficiently close rational change of basis still gives strict positivity. Rename the resulting rational matrix and its positive eigenvectors $C,u,v$.

For $R=I+tuv^\mathsf{T}$ with large $t>0$, both $R$ and $RC=C+truv^\mathsf{T}$ are entrywise positive, and $v^\mathsf{T}R^{-1}=v^\mathsf{T}/(1+t)>0$. Perturb $R$ to a rational invertible matrix keeping these inequalities. Clearing denominators simultaneously in $RC$ and $R$ gives positive integer matrices $D,E$ such that $D-rE$ has strictly positive right and left null vectors $u$ and $v^\mathsf{T}R^{-1}$.

**Step 2. Disjoint binary matrices with a closure.** Choose $b_0\ge\max_{ab}(D_{ab}+E_{ab})$, an integer. For a large integer $s$ put $b=sb_0$. Replace each row and each column by $b$ copies indexed cyclically modulo $b$. In block $(a,j)$ color $sD_{aj}$ offsets positive, $sE_{aj}$ offsets negative, and leave the rest blank. The entry in clone row $x$ and clone column $y$ takes the color of $x-y$. Let $P,N$ indicate the two colors. By row and column counts the original positive null vectors, made constant on copies, are positive right and left null vectors of $P-rN$.

We can additionally ensure
$$
 P_e\cap N_f\ne\varnothing\qquad\text{for all distinct clone columns }e,f. \tag{7}
$$
Use just the first original row block. Choose its colorings uniformly with the prescribed counts, independently across original columns. Each color of interest has density at least $\gamma=1/b_0$. For columns from different blocks reveal the two colors at successive clone rows. For columns within one block, comparisons use ordered pairs of offsets at a fixed nonzero displacement. Take a matching of at least $b/3$ such pairs, by taking alternate edges on every cycle of the displacement permutation, dropping an edge on odd cycles. Each revealed pair uses fresh offsets. In the first $\lfloor\gamma b/4\rfloor$ trials at least $\gamma b/2$ of each requested color remain before each trial. The conditional probability of the ordered colors positive and negative is at least $\gamma^2/4$, also within one block by sampling without replacement. The failure probability is exponentially small in $b$. A union bound over quadratically many ordered column pairs proves (7).

Now $X_e=P_e$ and $H_e=\{i\}\cup(A\setminus N_e)$ satisfy the realization lemma without markers by (7). At $r$ the positive left null vector excludes any free gain and the positive right null vector touches every row. Below $r$ that right vector gives strict positivity. This is one charged layer.

**Step 3. Prescribing the order of divergence.** Use $h$ copies of this system in sequence, each column losing also on every strictly earlier row and having no effect on later rows. Within a group (7) still holds. An earlier copoint cannot lie inside a later enlarged set, and a later enlarged set lies inside every earlier enlarged set. The gain sets of different groups are nonempty and disjoint. Thus the same marker-free realization works. Multiplication by the first group's positive left null vector rules out any positive count on later columns in a neutral or admissible vector. The first group alone is therefore removed, and the argument repeats. Backwards construction below $r$ gives positive margins. This proves the claim. ∎

## 7. Consequence for deterministic absorbing games

[Asadi and Chatterjee, page 21](https://arxiv.org/pdf/2609.11583#page=21) raise the characterization of deterministic absorbing games, particularly deterministic recursive ones. The distinction between deterministic transitions and forced immediate absorption matters. The following construction enlarges the action sets. It does not preserve their degree-optimal sizes.

**Corollary 7.** Every real algebraic number in $[0,1]$ is the undiscounted value of a finite zero-sum game with one nonabsorbing state, deterministic transitions, zero running reward and just two possible terminal rewards, zero and one. Both players have fully supported stationary strategies each of which, against any opposing play, forces a geometric upper bound on the tail of the absorption time. Allowing two arbitrary rational terminal rewards gives every real algebraic value.

**Proof.** For $0<\theta<1$ algebraic take $r=\theta/(1-\theta)$ and the single block of Step 2. The maximizing player chooses a column, the minimizing player a row, simultaneously. A positive entry absorbs with reward one, a negative entry absorbs with reward zero, and a blank returns to the same state. After absorption the chosen terminal reward is paid forever. Normalize the positive right and left null vectors to probability distributions.

If either player uses their designated distribution freshly each round, conditional on every live history and any action of the other player the probabilities of a one and a zero are in the ratio $r:1$. Absorption probability is uniformly bounded below by a positive constant, since all rows and columns have colored entries and the distributions have full support. Thus the terminal reward has expectation $\theta$ against any strategy of the opponent. The expected time to absorption is uniformly bounded. The expected average through $n$ stages differs from $\theta$ by $O(1/n)$ and the normalized discounted expectation with weights $\eta(1-\eta)^{k-1}$ differs by $O(\eta)$, by bounding the weight of all stages through absorption. This gives the uniform and undiscounted values. Endpoints use immediate constant absorption. For any real algebraic target choose rational endpoints enclosing it and normalize to $(0,1)$, then replace the two terminal rewards accordingly. The same geometric tail argument applies with zero running reward. ∎

The converse for rational game data follows from the known algebraicity theorem for finite stochastic games, as recalled in [Asadi and Chatterjee, p. 2](https://arxiv.org/pdf/2609.11583#page=2). Here deterministic refers to the next state given the two actions. A blank pair repeated forever can prevent absorption. Forcing absorption for *every* pair of pure strategies would make a deterministic single-state game absorb immediately.

For this game corollary alone any offset colorings of the specified sizes suffice. Each player's independent uniform choice of the clone coordinate forces a uniform offset. The extra cross-intersections (7) make the same matrix arise from a closure with every other label a rival.

The cyclic simulation principle is established prior work. [Chatterjee, Doyen, Gimbert and Henzinger, Randomness for Free, equation (1)](https://lsv.ens-paris-saclay.fr/~doyen/papers/Randomness_for_Free_J.pdf) use addition modulo the number of outcomes at a separate probabilistic state. Here the clone coordinates are submitted simultaneously with the original actions, keeping exactly one live state. The rational pencil is also prior work. This makes the game corollary a short synthesis of earlier tools, while the cross-intersection requirement and independent prescription of the exponent concern the closure problem.

## 8. Scope and comparisons

The qualitative deletion rule at infinity is the Börgers dominance condition in the terminology of [Gafarov and Salcedo, Definition 1 and Proposition 3](https://brunosalcedo.com/docs/ordinal.pdf). The fixed-target extremal table is inherited from [the two-copy preprint, Theorems 2 and 5](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/closure-rigidity/2026-12-25/article.pdf). The [earlier Graviterra three-score study](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/reconstruction/2026-12-22/research/replication-reconstruction/TERNARY.md) maximizes over tables whose target happens to win eventually. A table with that property can have a one-probe closure admitting another table with permanent hiding. Here the closure stays fixed and we require a guarantee over all of its capped realizations.

The eventual quasi-polynomial theorem for integer optimization is [Bobby Shen's](https://doi.org/10.1137/16M1102458). Its use in Section 3 isolates what still requires proof, including the degree, the common coefficient, the coefficient spectrum and the location of periodicity. The finite feasibility threshold is closely related to [the von Neumann growth problem](https://www.jstor.org/stable/3690174), with strict improvement required in every coordinate here. The fractional value is also a perturbed zero-sum game, since its reciprocal is the largest worst-row advantage on the probability simplex whenever positive. [Altman, Feinberg, Filar and Gaitsgory](https://www-sop.inria.fr/members/Eitan.Altman/PAPERS/eugene-perturbed-annals2001.pdf) treat limiting optimal strategies and lexicographic games. [Cohen's perturbation analysis](https://doi.org/10.1016/0024-3795(86)90297-1) includes completely mixed games and matrix inverses.

The closest distinctions found in this limited search are the two combinatorial procedures for the exact growth exponents, the sharp cap-dependent profiles, and the integer correction that survives at a finite threshold. Further comparison with singular linear optimization, positive systems and matrix pencils would be warranted before any historical priority claim. The results above are mathematical arguments, with no Lean replay or independent referee review.

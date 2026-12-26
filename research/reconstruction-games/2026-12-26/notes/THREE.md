# Any finite simplicial complex can govern who stays hidden after two copies

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Research note · Written proofs. No Lean check or priority claim.

## A single rival set and many targets

Fix the complete one-probe closure $C$ of a finite additive score experiment. The scores, the alphabet and even its size may change. For one fixed set $B$ of rivals, which targets can be kept hidden **together**?

**Any downward-closed pattern occurs at budget two.** All targets share exactly the same $B$. We can prescribe an arbitrary list of minimal forbidden groups. In every realization at least one member of each forbidden group first wins at budget two. Subject only to that rule, we can assign every target its own exact first win at any finite time $2,3,4,\ldots$. Every target must eventually win. The entire spectrum is attainable while keeping the original three-level weak orders fixed. We give the sharp integer score cap for every time vector over unrestricted realizations.

If the question asks which inferences can survive **forever**, one table attains every possible permanent inference, across all targets and all rival sets. It can use the minimum possible number of one-probe columns. We prove this separately in §5.

Throughout, $C^s_n(A)$ contains $i$ if on every nonempty word of length at most $n$ some member of $A$ scores at least as much as $i$. Scores add by label, and probes may repeat. A realization of $C$ has $C^s_1=C$. The first win against $B$ is $t_i=\min\{n:i\notin C^s_n(B)\}$, with empty minimum $\infty$. See the [two-copy article](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/closure-rigidity/2026-12-25/article.pdf), especially Theorems 2 and 5.

## 1. The joint spectrum

**Theorem 1.** Let $P$ be a finite nonempty set and $K$ a simplicial complex on $P$ containing every singleton. There exist a finite set $B$ disjoint from $P$ and a closure $C$ on $P\cup B$ with $C(B)=P\cup B$ such that, over all real additive realizations, the set of vectors of first wins is exactly
$$
 \left\{t\in\{2,3,\ldots\}^P:\ \{i:t_i>2\}\in K\right\}. \tag{1}
$$
The same set is obtained by restricting to integer scores and fixing every probe order of a single three-level presentation. There is no coordinate with an attainable infinite value.

**Cycle construction.** Take each minimal nonface $e$ of $K$ and arrange its members in an arbitrary directed cycle. Include a separate two-cycle on $i$ and a new auxiliary symbol $*$ for each vertex $i$ that belongs to no minimal nonface. We can use the same symbol in different cycles. A star incidence is a terminal column, with no additional label in the experiment. An incidence $v=(e,i)$ is a separate vertex of the disjoint union of all these cycles. Let $s(v)$ be its successor and $a(v)=i$ its owner. A two-cycle has the two opposite directed edges. Let $L$ be the number of incidences. Each owner appears at most once per cycle.

Choose a finite family $\mathcal I$ of independent subsets of the underlying undirected cycle graph. We require the following members.

* All singleton sets $\{v\}$.
* For each owner $i$, the set $J_i=\{s(v):a(v)=i\}$.
* For every $v$ owned by $i$, the set $\{v\}\cup(J_i\setminus\{s(v)\})$.

These sets are independent because they use at most one incidence per cycle. Include one rival $b_I$ for each $I\in\mathcal I$, and write $H_v=\{b_I:v\in I\}$. Let $B$ be this rival family. Thus $H_v$ and $H_{s(v)}$ are disjoint, every $H_v$ is nonempty, and $H_w\setminus H_v$ is nonempty for $w\ne v$.

Use one probe $d_v$ per incidence. In increasing order the levels are
$$
\begin{array}{c|l}
0 & B\setminus H_v\text{ and every owner other than the two below}\\
1 & a(v)\\
2 & H_v\text{ and the owner of the predecessor of }v.
\end{array} \tag{2}
$$
Omit the star wherever it appears, allowing the middle level to be empty. Take the one-probe closure. The nonempty high rival block on each column makes every owner initially hidden.

**What every realization must contain.** For a real owner write $i=a(v)$, $w=s(v)$, $j=a(w)$. For a star incidence $w$ use any member of $H_w$ as $j$, choose $p_w$ with this $j$ strictly beating $B$ outside $H_w$ as on $d_w$, and put $h_w=0$. In any realization choose a probe $p_v$ where $i$ beats all of $B\setminus H_v$. This is possible by (2) and equality of the one-probe closures. Define
$$
 h_v=\max_{b\in H_v}\big(s_b(p_v)-s_i(p_v)\big)\ge0.
$$
The sign follows from initial hiding. On $p_w$, $i$ weakly beats $j$ and every rival. Indeed for $x\in B\cup\{j\}$ we have
$$
 x\in C(\{i\}\cup(B\setminus H_w)).
$$
On the original column $d_w$, $i$ is high. On every other column a rival from $B\setminus H_w$ is high. Applying this inference first to $j$, which strictly beats $B\setminus H_w$ on $p_w$, gives $i\ge j$ there. Applying it to each rival gives the rest. In particular $s_i(p_w)\ge s_j(p_w)+h_w$, and $j$ strictly beats every member of $H_v$ there.

Consequently on $p_v+k p_w$ for $k\ge1$ owner $i$ beats every rival outside $H_v$, and its margin against each member of $H_v$ is strictly greater than $k h_w-h_v$. The gain per copy on $H_v$ is strictly positive, so finitely many copies suffice even when $h_w=0$. If $t_i>2$, necessarily $h_v>h_w$. A whole directed cycle of such strict inequalities is impossible. This proves necessity in (1) for the original owners.

**Programming every allowed time.** Give the star symbol time two. Let $M_v$ be positive integers assigned around each cycle by
$$
 M_v=2\quad(t_i=2),\qquad
 M_v=1+(t_i-2)M_{s(v)}\quad(t_i>2),\qquad i=a(v).
 \tag{3}
$$
Every cycle has a starting value two, so working backwards gives all values unambiguously. Replace the high score on $d_v$ by $M_v$ and keep the other levels. All weak orders are unchanged.

If a word has no column owned by $i$, the rival indexed by $J_i$ matches $i$ everywhere it is high and covers it elsewhere. If it contains an owned column $d_v$, use the rival indexed by $\{v\}\cup(J_i\setminus\{s(v)\})$. On that copy the target loses $M_v-1$. On any other letter its gain is at most $M_{s(v)}$. Indeed it scores at most one except when high, and then the rival matches it except possibly on $d_{s(v)}$. Hence no word of length below $t_i$ wins. Conversely
$$
 d_v+(t_i-1)d_{s(v)}
$$
wins. On $B\setminus H_v$ there is already a strict gain and no subsequent loss. On $H_v$ the total gain is $(t_i-1)M_{s(v)}-(M_v-1)>0$ by (3). This proves exact attainment. ∎

## 2. Exact price of an arbitrary schedule

**Theorem 2.** Among all integer realizations of this same closure with a prescribed vector in (1), even allowing a change of alphabet, the least possible maximum column span is $\max_v D_v$, where
$$
 D_v=1+(t_{a(v)}-2)D_{s(v)}, \qquad D_v=1\text{ at time two, including stars}. \tag{4}
$$
The span is maximum minus minimum, so this is also the least cap for scores shifted into nonnegative integers.

**Proof.** In the necessity argument above the gain against $H_v$ on $p_w$ is at least $h_w+1$. Using $k=t_i-2$ copies after $p_v$ cannot give a win. Hence
$$
 h_v\ge (t_i-2)(1+h_w).
$$
For $k=0$ this is simply $h_v\ge0$. The span on $p_v$ is at least $1+h_v$ since some rival is strictly below $i$. Backwards induction gives the lower bound. A star requires the trivial lower bound one because there is at least one strict comparison.

In (2) take $M_v=D_v$. When $M_v=1$ the middle and high levels merge. In that case add a second binary column with the former middle level lowered to zero. Together the two binary columns have exactly the original proper nonempty lower level sets. The one-probe closure is unchanged, since it is determined by the family of lower level sets. When the middle level is empty only one binary column is needed.

The lower bound on winning length in §1 still applies. Count an owned column only if its owner scores one. On a lowered extra column its owner scores zero, and its predecessor's score and all rival scores are unchanged. In the winning word use the unlowered columns. Equation (4) gives $(t_i-1)D_{s(v)}-(D_v-1)=D_{s(v)}>0$. This proves attainment. ∎

**Fixed orders.** If the original probe orders in (2) must be preserved exactly, the sharp cap is computed by (3) on cycles without a star. Indeed the original probes themselves may serve as $p_v$, so all $h_v\ge1$ on these cycles. This gives the matching lower bound by the same induction. On a two-cycle for an isolated owner $i$ the sharp cap is $\max(2,t_i-1)$. The three distinct levels and (4) force this lower bound. For $t_i=2$ use (3). For $t_i>2$ use the heights $t_i-1$ on the owned probe and one on the binary star probe. The word argument of §1 still applies. Take the maximum of these component caps.

**Example.** Let the only forbidden group be all $m\ge3$ targets. Every proper subset can be kept hidden through any chosen finite horizon. No single table hides all of them through two. If one target wins at two and all others at four, the scores (4) read backwards from the first as $1,3,7,15,\ldots,2^m-1$. A linear number of labels thus suffices to force exponential score range even though all first wins occur by four. Individually each target can be scheduled at four with cap three, by giving every other target time two.

## 3. Compression at a fixed horizon

**Theorem 3.** Fix $T\ge2$. The truncated spectrum $(\min(t_i,T+1))_{i\in P}$ from (1) can be realized using $O_T(\log(2L))$ rivals. Consequently any simplicial complex on $m$ targets is realizable at budget two with $O(m)$ total labels even if it has exponentially many minimal nonfaces. The closure used for compression need not equal the earlier one.

**Proof.** Choose a family of independent sets that separates distinct incidences in each direction and contains every independent set of size at most $T$ as a subset of some member. Such a family has size $O_T(\log(2L))$. To see this, mark vertices with independent fair coins and keep each marked vertex with no marked neighbor. Any independent set of size $q\le T$ is kept with probability at least $2^{-3q}$, by marking its members and excluding their neighbors. A prescribed vertex is kept and a specified different one excluded with probability at least $2^{-4}$. For $r$ repetitions, a union bound over at most $(T+2)(2L)^T$ requirements gives failure probability at most $(T+2)(2L)^T\exp(-r2^{-3T})$. Take $r$ large enough to make this less than one.

Use these independent sets for $B$ in (2). Separation gives the needed antichain of high sets, so the necessity proof is unchanged. In the lower bound on winning length for words of length at most $T$, require the blocking independent set to contain only the incidences actually used among $J_i$, except for the omitted successor if a particular owned column was singled out. In that case also require the singled-out incidence itself. This is an independent set of size at most $T$. Extra members can only improve the rival's score. The upper bound uses just successor disjointness. This proves the truncated assertion. Finally $L\le m2^m+2m$. ∎

**Sharp order of the number of tables.** For $N$ labels let $R_T(C)$ be the least number of integer realizations whose pointwise union at every budget $1\le n\le T$ equals the union over all realizations at that budget. The [two-copy article, Theorem 2](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/closure-rigidity/2026-12-25/article.pdf) gives $R_T(C)\le N$ by taking one table per target. For every fixed $T\ge2$,
$$
 N-O(\log N)\ \le\ \max_{|V|=N}R_T(C)\ \le\ N.
$$
Indeed take $K$ to contain only singletons and the empty face. There are $m(m-1)$ incidences. Compress at budget two, obtaining $m+O(\log m)$ labels. Each target can be hidden at two against $B$ and no two can be hidden together. Hence even recovering that single set at that single budget requires $m$ realizations. To obtain exactly $N$ labels take $m=N-\lceil c\log N\rceil$ for sufficiently large constant $c$ and duplicate a rival as needed. Equal rows produce mutually forcing singletons, so all realizations keep the duplicates equal. Restriction recovers the old closure, and any original realization extends by duplication.

More generally the minimum number of tables to cover the **designated** requests $i\in C^s_T(B)$ is the minimum number of faces covering $P$, equivalently the chromatic number of the hypergraph of minimal nonfaces. Assign a feasible time $T+1$ to each member of one face and two elsewhere. Conversely every table hides only a face. These are requests about the same rival set. Recovering all sets can require further tables.

## 4. Why pairwise compatibility is insufficient

For three targets with a single forbidden triple, the three incidence columns can be written particularly simply. Give them in cyclic order and use the three singleton rivals.
$$
\begin{array}{c|ccc}
 &d_1&d_2&d_3\\\hline
1&1&M_2&0\\
2&0&1&M_3\\
3&M_1&0&1\\
b_1&M_1&0&0\\
b_2&0&M_2&0\\
b_3&0&0&M_3
\end{array}
$$
All $M_i\ge2$ yield the same probe orders. Each pair of targets can be hidden to any finite budget. Every realization of the closure violates at least one of the three requests already at two. This includes realizations with different orders or many more probes. The obstruction is a directed cycle of **strict** inequalities between the forced gaps. Allowing equality in that cycle would miss the gain on the successor probe.

**Finite checks.** A direct integer enumeration covered all complexes containing the singletons on one through four labelled vertices, with cycles in increasing vertex order and a star for each isolated vertex. For each permissible vector with entries in $\{2,3,4\}$ it formed both (3) and the split construction (4), verified equality of the one-column lower cut families, then enumerated all nonempty column multisets through the largest requested time. The first wins agreed in 7,100 tables over 4,152,336 multisets. These checks exercise attainment, including overlapping cycles and binary splits. Necessity over other realizations rests on the proof.

## 5. Simultaneous permanence

**Theorem 4.** For a finite closure $C$ fixing the empty set, one nonnegative integer table realizes $C$ and attains
$$
 \bigcap_{n\ge1}C^s_n(A)
   =\bigcup_{r:\ C^r_1=C}\ \bigcap_{n\ge1}C^r_n(A)
$$
for every $A$ at once. The right side may range over all real additive realizations. One can use as few probes as any realization of $C$.

**Proof.** Start with any realizing table, for example a minimum-size one. On each column the weak-order lower level sets form a chain of closed sets. Extend this chain to a maximal chain, giving a finer weak order. Every old lower level set survives and each new one is closed, so the closure is unchanged. Assign the successive blocks of each maximal chain increasing scores $1,K,K^2,\ldots$ with $K>|V|$.

Suppose $i\notin A$ can be hidden forever by some table. Choose a minimal nonempty hiding subset $B\subseteq A$ there. For any closed $F$ omitting $i$ put $G=C(F\cup\{i\})$. Then
$$
 B\subseteq G \quad\Longrightarrow\quad B\cap F=\varnothing.
$$
Indeed a probe beating $F$ is weakly favorable against $G$ at $i$. If $B\cap F$ were nonempty, append enough copies to a word beating the smaller $B\setminus F$ to beat $B$. This is the obstruction argument of Theorem 5 of the article.

On each new column let $F$ be the levels below $i$ and $G$ the levels through $i$. The consecutive closed sets satisfy $G=C(F\cup\{i\})$. If some member of $B$ is above $i$, its score alone is at least $|B|$ times the target's. Otherwise the obstruction puts all of $B$ in the tie block of $i$. In both cases the uniform mean over $B$ covers $i$. This survives every sum and works for every such inference on the same table. The reverse inclusion is by definition. ∎

**Intrinsic description.** Retain one probe per distinct weak order, giving a finite presentation, and refine it to maximal chains as above. Form all lexicographic orders obtained by permuting the resulting columns as priorities. Their one-probe closure is exactly the simultaneous permanent closure. A permanent obstruction cannot be beaten lexicographically. At the first column distinguishing a member of $B$ from $i$, a higher member of $B$ must occur. Conversely, if no obstruction exists, every nonempty residual subset $R\subseteq A$ admits a closed $F$ omitting $i$ with $R\subseteq C(F\cup\{i\})$ and $R\cap F\ne\varnothing$. A column beating $F$ weakly beats $R$ and removes at least one rival strictly. Continue on the tied residual. No used column can help twice. Complete the priorities arbitrarily to get a lexicographic win.

Thus the permanent union is itself a closure, and after identifying labels mutually forcing one another as singletons it is a convex geometry. Indeed exactly those labels are tied on every probe, so on the quotient the lexicographic orders are strict. Mutual forcing outside a closed set would force a tie on a strict order beating the old set. This operation is idempotent since a convex geometry on the quotient has singleton steps in all maximal chains, and every one-probe inference then survives exponential scoring. It need not preserve inclusion between closures. On three points the convex geometry with sole nontrivial rule $ab\to c$ lies below the closure forcing the third point from any pair. The first is fixed, whereas the second has identity permanent closure since two different singleton lower blocks force each target to win against its two rivals.

## 6. Scope and comparisons

The [companion article](https://github.com/graviterra/mathematics/blob/285cb1911fd65ed7df306f95327126027f06612e/preprints/closure-rigidity/2026-12-25/article.pdf) already supplies the individual upper tables, permanent obstruction criterion and a graph recovery result for strict refinements. Here entire one-probe closures are fixed, and each competing table may use a different alphabet. The strongest candidates for further novelty review are the joint spectrum (1), the universal lower bound and matching integer construction (4), and the compressed common-rival construction.

* [Hamze Bajgiran and Echenique, Proposition 6](https://arxiv.org/pdf/2202.05339) study static weak-order representation. [Richter and Rogers, Theorems 2–3](https://arxiv.org/pdf/1502.01941) use exponential coordinates for convex geometries. Section 5 combines saturated chains with the article's obstruction test. The embedding trick and static dimension have precedents.
* [Gafarov and Salcedo, Definition 1 and Proposition 3](https://brunosalcedo.com/docs/ordinal.pdf) treat ordinal dominance under sufficiently risk-averse utility. Their result is particularly relevant to the permanence argument. [Arcidiacono, Corrente and Greco](https://arxiv.org/abs/2107.07553) consider families of representative compatible values for pairwise comparisons. Here a rival covering a target can change with the word and the joint integer deadlines are part of the observable.
* [Erdős, Frankl and Füredi](https://users.renyi.hu/~furedi/PUBS3/furedi_042_erdos_frankl_1985_r-cover.pdf) study separation of a member from unions of others. The probabilistic covering step in §3 is an elementary construction with a stipulated cycle graph. No novelty is asserted for separation via random subsets, cycle inequalities or hypergraph coloring themselves.

These comparisons are provisional. An earlier construction realizing arbitrary joint deadline spectra at fixed one-probe closure, including one stated as a utility or dominance problem, would materially change the assessment.

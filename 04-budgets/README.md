# Graviterra · The least determining budget and decoding from any full clique

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight configuration](comparator.json) · [Registration scope](../README.md#palomar-preflight-and-intake)

## Observations and recovery at fixed capacity

For a nonempty list of $k$ real profiles $a_i$ in dimension $d \geq 1$, a measurement direction $p$ has nonnegative integer coordinates and cost $\sum_j p_j$. Its observation is the maximum

$$
H(p) = \max_i \langle a_i,p\rangle .
$$

The panel through budget $N$ contains all directions of cost at most $N$, including zero. A profile wins strictly if it alone attains the maximum. Assume each profile has a strict win somewhere. Let $R$ be the first budget at which each profile has a strict win and its maximizing directions span $\mathbb R^d$. These spanning directions may include ties.

The least budget $L$ that determines the list up to permutation among lists of length at most $k$ satisfies $R \leq L \leq 2R$. The two budgets in the decoder play different roles.

1. Choose a full clique of $k$ directions $p_i$ of cost at most $R$. For each distinct pair we require $H(p_i+p_j)<H(p_i)+H(p_j)$. Such a clique exists at $R$. Checking the pair sums can require observations through $2R$.
2. For each $p_i$ and each direction $q$ of cost at most $R$, retain the equation $\langle x,q\rangle=H(q)$ whenever $H(p_i+q)=H(p_i)+H(q)$. The sum $p_i+q$ costs at most $2R$. Equality means the two directions have a common maximizer.
3. The strict pair inequalities force different maximizers at the $k$ chosen directions. Any competing list with at most $k$ entries agreeing through $2R$ must therefore have exactly $k$ entries and a unique maximizer at each chosen direction. The retained equations for each maximizer span the coordinates, giving its unique profile.

## Spare capacity and attained prices

Here the true profiles form a finite set $A$ of size $k$ and a competing set can have up to $m>k$ profiles. A panel determines the observations when every such competitor agreeing on the panel has the same maximum in every direction. This guarantee allows different sets of profiles.

Assume $A$ realizes $H$ in every direction, each $a\in A$ wins strictly in some **everywhere-positive integral direction**, and every facet of

$$
P(H) = \{x \mid \langle x,p\rangle \leq H(p) \text{ for every } p\in\mathbb N^d\}
$$

is cut out by equality for some nonnegative integral direction. The least determining budget is the largest of the following minimum costs.

* For each facet, minimize over directions whose supporting equality cuts out that facet. Every minimizing normal is primitive.
* For each $a\in A$ and **each** subset $T$ of $\min(d,m+1-k)$ coordinates, minimize over directions in which $a$ wins strictly and $p_j>0$ for every $j\in T$. Coordinates outside $T$ may vanish. The everywhere-positive witness makes each of these requirements feasible.

The definition of `prices` includes a minimum only when the corresponding requirement has a witness. For example, with profiles $0$ and $1$ in one dimension, profile $0$ cannot win strictly. Its infeasible win contributes no price, even though Lean's natural-number infimum of an empty set is zero. The theorem `prices_attained` characterizes each listed price by a feasible direction of exactly that cost and a lower bound on all directions satisfying the same requirement. This equivalence holds even without global feasibility. Under the stated strict-win and facet hypotheses, `prices_finite` proves the set finite and nonempty.

Sections 8–9 cover the two recovery problems. The sharp examples for the factor of two are separate.

## Named statements

- [Graviterra.Budgets.full_iff](TetraStereo/BudgetRank.lean)
- [Graviterra.Budgets.rank_necessary](TetraStereo/BudgetRank.lean)
- [Graviterra.Budgets.eventual_ready](TetraStereo/BudgetRank.lean)
- [Graviterra.Budgets.joint_equality](TetraStereo/Clique.lean)
- [Graviterra.Budgets.has_clique](TetraStereo/Clique.lean)
- [Graviterra.Budgets.clique_assignment](TetraStereo/Clique.lean)
- [Graviterra.Budgets.decode_any](TetraStereo/Clique.lean)
- [Graviterra.Budgets.doubled_suffices](TetraStereo/Clique.lean)
- [Graviterra.Budgets.least_budgets](TetraStereo/Clique.lean)
- [Graviterra.Budgets.primitive_minimum](TetraStereo/Spare.lean)
- [Graviterra.Budgets.prices_attained](TetraStereo/Spare.lean)
- [Graviterra.Budgets.prices_finite](TetraStereo/Spare.lean)
- [Graviterra.Budgets.spare_at](TetraStereo/Spare.lean)
- [Graviterra.Budgets.spare_budget](TetraStereo/Spare.lean)

See [Challenge](Challenge.lean), the [solution imports](Solution.lean) and [metadata](formalization.yaml).

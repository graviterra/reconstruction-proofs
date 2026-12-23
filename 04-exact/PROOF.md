# Graviterra · Closing the four-probe table

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra  
*One more copy. How independent tests reveal hidden generators*, §20

**Theorem.** With four probes,
\[
J(4,8)=H(4,8)=12,\qquad
J(4,N)=H(4,N)=13\quad(N=9,10,11).
\]
The arguments work for arbitrary real score gains. The lower bounds have integer witnesses.

The earlier calculation found these values computationally. The missing step was to prove the four inequalities for \(H\) without assuming that an external search succeeded. The theorem in [Final.lean](TetraStereo/Final.lean) now has no such hypothesis.

## What is maximized

A rival blocks a count vector if the root's score against that rival has gain at most zero. The counts are nonnegative integers, with positive sum at most \(N\). The number \(H(d,N)\) is the largest size of a minimal family of rivals that collectively blocks every allowed count vector on \(d\) probes. Each rival is necessary, as deleting it permits a strict win against all the others.

For \(J(d,N)\), every rival must strictly beat the root at its own witness, and there must be a simultaneous strict win for the root at cost \(N+1\). Thus \(J\le H\). The definitions are in [Uniform.lean](TetraStereo/Uniform.lean). [Bounds.lean](TetraStereo/Bounds.lean) supplies the lower bounds for \(J\).

## Extending a separator one layer

Write \(w(x)=\sum_i x_i\) for the cost of a vector in \(\mathbb N^4\). The contact reduction gives a family \(U\) of cost at most \(N\). Each positive-cost integral target \(r\) of cost at most \(N\) has a linear separator \(f\) with
\[
 f(r)\le 0,\quad f(x)\ge 0\ (x\in U),\quad
 f(x)+f(y)>0\ (x,y\in U,\ x\ne y).
\]
Consequently a positive multiple of \(r\) cannot equal a nonnegative integral combination of contacts with two distinct positive contributors.

Now let \(w(t)=N+1\). Suppose \(t\) has the same four coordinate parities as some \(p\in U\). The midpoint \(r=(t+p)/2\) is integral, and
\[
 w(r)\le \left\lfloor(2N+1)/2\right\rfloor=N,\qquad
 f(t)=2f(r)-f(p)\le0.
\]
For the all-even parity use \(p=0\). The same exclusion therefore applies at cost \(N+1\) whenever the parity is represented or zero. [Layer.lean](TetraStereo/Layer.lean) proves this for every budget. It supplied **8,558,773** of the terminal exclusions in this calculation. The argument does not authorize the extra layer for a missing nonzero parity.

## Why every case is covered

To exceed 12 at budget 8 requires contacts covering at least 13 of the 15 nonzero parities. To exceed 13 at budgets 9 through 11 requires at least 14. Allowing two or one parity classes to go unrequired also covers systems with more classes present. Coordinate permutations reduce the 105 pairs to 13 cases, and the 15 singletons to four. [Orbits.lean](TetraStereo/Orbits.lean) and the two finite cover checks in [Final.lean](TetraStereo/Final.lean) prove this reduction.

Suppose a feasible system exists. Following any prefix, choose a lexicographically maximal feasible primitive contact of the requested parity compatible with the prefix. [Select.lean](TetraStereo/Select.lean) proves that this strategy exists and is consistent along every path it follows. A candidate fails if it is nonprimitive, if a permitted permutation fixing the other contacts produces a larger candidate, or if there is a forbidden integral combination. The arithmetic check allows between two and four positive contributors. It only needs to verify the particular contradiction presented at each leaf.

The certificate records paths in depth-first order. For any feasible strategy, the first path either agrees with it or is lexicographically earlier. A verified rejection rules out agreement. Moving one position to the next candidate and resetting the suffix preserves the alternative of agreement or being earlier. The last path cannot be earlier. This proves impossibility by induction, even when different prefixes choose different parity classes to query. [Paths.lean](TetraStereo/Paths.lean) formalizes this argument. [Scan.lean](TetraStereo/Scan.lean) proves that simultaneous bit operations implement it, with a common endpoint between consecutive blocks.

| Budget | Cases up to permutation | Terminal paths | Cost \(N+1\) exclusions | Exact \(J=H\) |
|---:|---:|---:|---:|---:|
| 8 | 13 | 4,074,265 | 729,464 | 12 |
| 9 | 4 | 1,775,145 | 351,525 | 13 |
| 10 | 4 | 5,403,956 | 915,825 | 13 |
| 11 | 4 | 40,489,082 | 6,561,959 | 13 |
| **Total** | **25** | **51,742,448** | **8,558,773** | |

The counts describe the supplied search records. The theorem concerns the extrema. It makes no claim about budgets above eleven, the general integer-delay question or the optimality of the search algorithm.


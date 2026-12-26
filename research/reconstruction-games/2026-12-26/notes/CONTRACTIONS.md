# Which histories can be read through a fixed hidden context?

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

25 December 2026 · Written research note

A block of probes may have hidden competitors that must be beaten at every readout. This makes the forward representation problem into a finite inverse problem. We give a criterion, an exact minimum-context formula and an exponential example. A second construction shows how much freedom remains on incomparable mixed budgets.

## 1. Closed cuts and a criterion

Use the notation of [BLOCKS](BLOCKS.md). Fix nonempty finite visible labels $V$. Choose a finite ambient set with additional disjoint sets $G$ of guards and $E$ of labels omitted from the readout. For an ambient normalized closure $C$ observe
$$ D_n(A)=P_n(C)(A\cup G)\cap V,\qquad A\subseteq V. $$
The guards are fixed rivals. Labels in $E$ are never queried. We ask for a prescribed sequence of normalized closures for $1\le n\le T$, allowing $T=\infty$. Write $\mathcal F_n$ for their closed families. Require $\mathcal F_n\subseteq\mathcal F_{n+1}$, necessarily. Define a family of admissible pieces
$$
 \mathcal L=\{B\subseteq V:\ F\cup B\in\mathcal F_{n+1}
 \text{ whenever }F\in\mathcal F_n,\ n<T\}.
$$
In particular $\varnothing,V\in\mathcal L$. A proper closed set is meet-irreducible if an intersection of closed supersets can give it only by including it. In a finite family every closed set is an intersection of meet-irreducibles, with empty intersection $V$.

Call a meet-irreducible $F$ at time $n$ a birth if $n=1$ or if it cannot be written $F'\cup B$ with $F'\in\mathcal F_{n-1}$ and $B\in\mathcal L$.

**History theorem.** An ambient realization exists exactly when each birth $F$ at time $n$ is the union of $n$ members of $\mathcal L$. One may pad with empty pieces. Only finitely many births occur even on an infinite horizon. The realizing primitive closure can have an incomparable open basis, so all its actual replicates agree under all Pareto realizations. On any specified finite window the ambient block outputs may themselves all have incomparable bases.

**Necessity.** The closed sets of $P_n(C)$ are intersections of unions of at most $n$ primitive closed cuts, by complementation. The visible closed sets are traces of ambient closed sets containing $G$. Indeed a trace $F$ of such a closed set satisfies $D_n(F)=F$, and conversely use $P_n(C)(F\cup G)$. Thus $\mathcal F_n$ is generated under intersections by traces of unions of at most $n$ cuts covering $G$. Each term of any representing intersection must itself contain $G$. A primitive closed trace $B$ belongs to $\mathcal L$, by adjoining its cut to every term representing $F$ and distributing union over intersection. A proper meet-irreducible must already be one of the generating traces. This proves the test even for all meet-irreducibles. The chain stabilizes on a finite set, and the empty piece prevents any later births after stabilization.

**Sufficiency.** For each birth use a certificate of $n$ distinct positions, carrying the chosen visible pieces. Positions are disjoint across certificates. Use one guard per tuple choosing one position in each certificate. A position denotes a primitive closed cut containing its visible piece and just the guards choosing it. A set of positions covers all guards exactly when it contains a complete certificate. Indeed if every certificate omits a position, those omissions specify an uncovered guard.

Add an unguarded cut with trace $B$ for every $B\in\mathcal L$. Generate $C$ by intersections of these cuts, the position cuts, the empty set and the universe. In analyzing unions of up to $n$ cuts, distribute unions of intersections into intersections of unions. Only unions of the original generators need be considered, since a guard-covering intersection has every term guard-covering. A union containing the universe gives $V$. Every other legal union starts with a certificate and then adds admissible pieces, so its trace is in the prescribed family. Short words remain legal at larger budgets by nesting.

Conversely each birth appears, and at every stage a represented closed trace can be extended by any unguarded piece at the cost of one slot, distributing over its representation. Induction gives every meet-irreducible, hence every prescribed closed set.

**Making the ambient experiment rigid.** Fix a window length $L\ge1$. Regard complements of the generating cuts, including the empty cut's complement, as feature opens. Each old label has a nonempty support. Introduce at least $L+2$ new features absent from old labels. Add as omitted labels all supports of size $L+1$ with at least one new feature. Every set of $n\le L$ features has a filler extension avoiding any one feature outside it. Thus the intersections indexed by distinct sets of $n$ features are incomparable. An old label might carry fewer than $n$ features. To ensure that smaller intersections can always be refined at a member, first use $L+1$ distinct copies of every original feature, identical on the old labels but available separately to the fillers. Now all supports have sufficient size. This gives incomparable bases at every $1\le n\le L$. The new features have empty old traces, and unions and intersections commute with restriction. The entire history on the old labels is unchanged at **all** times. By [BLOCKS, §1](BLOCKS.md), primitive rigidity means the canonical powers are the actual outputs. ∎

## 2. Exactly how many guards are needed?

With no guards the necessary and sufficient condition is $D_n=P_n(D_1)$ throughout, since restriction commutes with the operations on opens. Otherwise use the following exact finite minimization. In each choice of birth decompositions write $S_j$ for the positions of certificate $j$, $B_p$ for the piece on position $p$. Call a subset $W$ of positions bad if
$$1\le |W|\le T,\qquad \bigcup_{p\in W} B_p\notin\mathcal F_{|W|}.$$
A bad set cannot contain a certificate. In the product $\prod_j S_j$ form the boxes
$$\mathcal B_W=\prod_j (S_j\setminus W).$$

**Minimum theorem.** For a feasible history needing guards, the minimum number of guards is the minimum over decompositions of the smallest size of a nonempty set meeting every bad box. Omitted labels are free. The same minimum holds if requiring the rigidity guarantees of §1.

**Proof.** Given an ambient realization, represent every birth by actual cuts covering the guards, padding by empty cuts as necessary. Retain positions even for repeated cuts. For each guard choose one covering position in every certificate. Every bad union misses a guard, so the tuple for that guard meets its box. Conversely take a hitting set of tuples for the guards and use the same construction as in §1. Complete certificates are legal. Every legal nonempty set of positions of size at most $T$ has the required trace at its own size since it cannot be bad. Additional unguarded pieces are handled by admissibility. No guard is covered by unguarded pieces alone. The same induction and rigidity construction finish the proof. ∎

### An exponential cost with an exact answer

Partition $dr$ visible labels into $r\ge2$ disjoint blocks of size $d\ge3$. For every positive $j$ let $\mathcal F_j$ consist of $V$, all sets of size less than $j$, and all size-$j$ sets containing a whole block. These are nested intersection families. The exact minimum is
$$d^r.$$

Indeed $\mathcal L$ consists of empty, singleton and universal pieces. Needing to adjoin a piece to $\varnothing$ at time one forces it into $\mathcal F_2$, and each singleton works by inspection. Each block is maximal proper closed at time $d$. Its representing union needs precisely one singleton cut per vertex, and these cuts together cover every guard. Choose one vertex to omit in each block. The selected cuts at **all other vertices** give an illegal trace at cost $(d-1)r$. A guard must be missed, and it must be covered in each block at precisely the omitted vertex. Distinct omission patterns therefore need distinct guards.

Conversely use one guard per such choice, with a singleton cut covering the guards choosing that vertex, and a blank visible cut covering every guard. Without the blank cut a union is legal exactly when a full block is present. With the blank it spends an extra slot. This realizes the history. In particular $3^{|V|/3}$ guards can be necessary even with unlimited omitted labels and a predictable primitive experiment. This example gives a lower bound on worst-case complexity, without claiming global optimality among all histories.

## 3. Any finite list of closures on a mixed-budget antichain

Let $b^{(1)},\dots,b^{(s)}$ be mutually incomparable nonzero budget vectors and $D^{(1)},\dots,D^{(s)}$ any normalized closures on a common finite $V$. There is one fixed ambient system and **one fixed guard set** whose mixed outputs contract to those closures at the indicated budgets. The primitive types can all have incomparable bases.

For each proper meet-irreducible of $D^{(j)}$ use a certificate having $b^{(j)}_k$ positions of type $k$. Put the entire visible trace on one position and empty traces on the rest. Use the full tuple of guards as in §1 and generate the closed cuts separately by type, with the empty cut and universe in every type. At a designated budget, a legal union giving a proper trace must contain a certificate of exactly that budget by incomparability. It uses every slot. Thus its trace is one of the desired meet-irreducibles and all are available. Intersections finish the proof. For simultaneous rigidity of primitive types, give the omitted labels the full product of the filler-support choices from §1 over all types. This leaves all old traces unchanged. The off-list contractions need not fix the empty set.

**Connection with joint hiding.** Use the same target set and choose any finite list of simplicial complexes containing all singletons. By [THREE, §1](THREE.md) there is a closure per complex prescribing exactly which targets can jointly remain hidden after two fresh probes against one common rival set. Make the rival sets the same size by duplicating any rival in smaller experiments, giving duplicates identical scores. The closure forces duplicates to tie in every realization by mutual singleton inference, so the attainable schedules do not change. Explicitly if $\pi$ collapses duplicates and fixes targets, the enlarged closure is $A\mapsto\pi^{-1}C(\pi A)$. Apply the preceding construction at budgets $(j,s+1-j)$ for $1\le j\le s$. A single two-type experiment with predictable actual behavior can thus encode any finite list of joint feasibility complexes on the **same visible questions**. This statement concerns fresh realizations after the hidden context and original types are forgotten.

These results use elementary meet generation and the duality between minimal permitted sets and maximal forbidden sets. The novelty question concerns the admissible-piece test, exact cost and realizability under independent composition. No formal replay or priority claim is made.

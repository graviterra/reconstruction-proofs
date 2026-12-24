# Graviterra · Quotient lattice contacts and the strict determinant obstruction

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Initial preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-quotient) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Independent statements](Challenge.lean) · [Proof index](formalization.yaml) · [Comparison](verification/report.json) · [Kernel replay](verification/checker.log)

## One configuration satisfies both sets of hypotheses

[Theorem `rank_four_witness`](TetraStereo/RankFour.lean) has no hypotheses. It realizes both bounds on the same lattice $L=\mathbb Z^4$ with $q=e_0$ and quotient dimension three. The [independent statement](Challenge.lean) includes the full `Configuration` predicate and the projection identity. The original sixteen statements are unchanged.

In Lean the type of the supports is `h : E → E →ₗ[ℝ] ℝ`. The first arrow selects a form by its contact. Only the map $y\mapsto h(v)(y)$ must be linear. The function $v\mapsto h(v)(q)$ need not be linear. In this example **no linear functional can take value one on all contacts**.

Start with the [first smooth configuration](TetraStereo/SmoothFrame.lean), whose top is $x=(3,7,9,11)$. The [geometric certificate](TetraStereo/Witness.lean) supplies parity coverage, an empty lattice hull and exposing forms. A [change of lattice coordinates](TetraStereo/Normalize.lean) sends $x$ to $q$ by a matrix $D$ with determinant one. The [transport of supporting forms](TetraStereo/EdgeCap.lean) divides each form by its own positive value at the top.

The four contacts $a_i=x-e_i$ become the columns of $A$ after that change of coordinates. Thus $\det A=-29$ and $At=q$ for $t=x/29>0$. In the same original coordinates a fifth contact $w=(2,6,7,9)$ satisfies

$$
29w=14a_0-6a_1+13a_2+3a_3.
$$

The relation survives multiplication by $D$. A linear functional assigning one to every transformed contact would give $29=24$. This also rules out a bilinear family of normalized supports for this example.

## Hypotheses

Let $L$ be a discrete additive subgroup of a finite-dimensional real normed space. The digits $S=V\cup\{0,q\}$ consist of a finite contact set $V$, the origin and the top $q$. The predicate `Configuration` requires the following.

* The digits lie in $L$. For every $x\in L$ some digit $s$ satisfies $(x+s)/2\in L$, so the digits represent every class of $L/2L$. Also $\operatorname{conv}(S)\cap L=S$.
* A linear cost $c$ satisfies $c(q)>0$ and $0<c(v)<c(q)$ for every $v\in V$.
* Each contact $v$ has a linear form $h_v$ with $h_v(v)=0$, $h_v(q)=1$ and $h_v(w)>0$ for every other contact $w$.

The quotient statements use a linear projection $\pi$ with kernel $\mathbb R q$. The volume and determinant estimates use quotient coordinates with $\pi(L)=\mathbb Z^n$.

## Results

* [Lift](TetraStereo/Lift.lean) gives signed descent by minimizing the distance of an offending lattice point to the convex hull inside an invariant ball. Every $x\in L$ satisfying $0\le c(x)\le c(q)$ and $h_v(x)\ge0$ for all contacts is zero, the top, or a positive integer multiple of a contact.
* [Contacts](TetraStereo/Contacts.lean) uses the intersection of strips $0\le h_v(x)\le1$. Each nonzero quotient lattice point in its projection has a unique lift in the intersection. That lift and its complement sum to the top and are both contacts.
* [Width](TetraStereo/Width.lean) proves primitivity of the top. For nonempty $V$ and a set $K$ containing $V$ on which all $h_v$ are nonnegative, it characterizes unit width on the normalized dual at lattice vectors with nonzero projection. [Measure](TetraStereo/Measure.lean) puts the nonzero lattice points of the projected strip intersection on its boundary and bounds its normalized volume by $2^n$.

## Determinant estimates

[Faces](TetraStereo/Faces.lean) projects the open lower faces of the unit cube. They are disjoint and have equal volume. The resulting lower bound suffices for the [strict determinant estimate](TetraStereo/Determinant.lean). Take quotient dimension $n\ge2$ and ambient dimension $d=n+1$. In the chosen coordinates $q$ is the first unit vector and $\pi$ drops the first coordinate. If the columns of $A$ are $d$ independent contacts and $At=q$ with every $t_i>0$, then

$$
d\,|\det A|\prod_i t_i < 2^{d-1}.
$$

In dimension four, [Index](TetraStereo/Index.lean) takes a nonsingular deficit matrix $D$ with $Dx=q$, assumes $x_i>1$ for each $i$ and requires all four anchors $q-D_i$ to be contacts, where $D_i$ is column $i$. Writing $m=\sum_i x_i-1$ gives $|\det D|\prod_i x_i<2m^3$. The determinant bound allows nonsmooth tops. The numerical index exclusions and integral-height arguments are separate applications.

The challenge files contain intentional statement placeholders. The proof files use Mathlib's Minkowski theorems and contain no proof placeholders.

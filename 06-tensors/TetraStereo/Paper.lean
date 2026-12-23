module

public import TetraStereo.Proof
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

/-!
# Graviterra · Reconstruction against an arbitrary competitor
Michael J Reale, Ph.D. and ChatGPT Astra (AI).

A determinant on one maximal member detects whether the competitor contains it.
Choose a projection so the same determinant also kills a second maximal member.
Each remaining member costs one further slot.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Set Module
universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {S T : Set (Submodule K V)} {A B : Submodule K V} {n r : ℕ}

/-- A form attaining one on the chosen subspace and vanishing on each rival. -/
def Cert (A : Submodule K V) (T : Set (Submodule K V)) (n : ℕ) : Prop :=
  ∃ f : MultilinearMap (RingHom.id K) (fun _ : Fin n => V) K,
    (∃ x, (∀ i, x i ∈ A) ∧ f x = 1) ∧
    ∀ B ∈ T, ∀ y, (∀ i, y i ∈ B) → f y = 0

theorem Cert.excludes (h : Cert A T n) : ¬ power (Fin n) A ≤ record (Fin n) T := by
  obtain ⟨f,⟨x,hx,ex⟩,hf⟩ := h
  have z : record (Fin n) T ≤ LinearMap.ker (lift f) :=
    record_le.mpr fun B hb => power_le.mpr fun y hy =>
      LinearMap.mem_ker.mpr ((lift_word _ _).trans (hf B hb y hy))
  intro le
  exact one_ne_zero (ex.symm.trans ((lift_word _ _).symm.trans
    (LinearMap.mem_ker.mp (z (le (word_mem hx))))))

theorem Cert.append (h : Cert A T n) (ne : ¬ A ≤ B) :
    Cert A (T ∪ {C | C ≤ B}) (n+1) := by
  obtain ⟨f,⟨x,hx,ex⟩,hf⟩ := h
  obtain ⟨v,hv,g,hg,eg⟩ := separate ne
  let m := LinearMap.uncurryLeft (M := fun _ : Fin (n+1) => V) (g.smulRight f)
  refine ⟨m,⟨Fin.cons v x,?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hv
    | succ j => simpa using hx j
  · change g v * f (Fin.tail (@Fin.cons n (fun _ => V) v x)) = 1
    rw [Fin.tail_cons,eg,ex,one_mul]
  intro D hd y hy
  change g (y 0) * f (Fin.tail y) = 0
  rcases hd with hd|hd
  · exact mul_eq_zero_of_right _ (hf D hd _ fun i => hy i.succ)
  exact mul_eq_zero_of_left (LinearMap.mem_ker.mp (hg (hd (hy 0)))) _

theorem Cert.mono (h : Cert A T r) (small : S ⊆ T) : Cert A S r := by
  obtain ⟨f,x,hf⟩ := h
  exact ⟨f,x,fun D hd => hf D (small hd)⟩

theorem Cert.pad (h : Cert A T r) (ne : A ≠ ⊥) (le : r ≤ n) : Cert A T n := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact (ih.append (mt le_bot_iff.mp ne)).mono subset_union_left

/-- Retract onto A fixing A pointwise and carrying B into a proper hyperplane of A. -/
theorem partialRetraction (ne : ¬ A ≤ B) :
    ∃ p : V →ₗ[K] A, (∀ x : A, p x = x) ∧ B.map p ≠ ⊤ := by
  obtain ⟨v,hv,f,hf,ef⟩ := separate ne
  obtain ⟨q,hq⟩ := A.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A.subtype_injective)
  let a : A := ⟨v,hv⟩
  let g := f.comp A.subtype
  have ga : g a = 1 := ef
  let p := q + (f - g.comp q).smulRight a
  have eq (x : V) : p x = q x + (f x - g (q x)) • a := rfl
  refine ⟨p,?_,?_⟩
  · intro x
    have qx : q x = x := LinearMap.congr_fun hq x
    rw [eq,qx,show f x = g x from rfl,sub_self,zero_smul,add_zero]
  intro top
  obtain ⟨x,hx,ex⟩ := (show a ∈ B.map p from top.symm ▸ Submodule.mem_top)
  have h : g (p x) = 0 := by
    rw [eq,map_add,map_smul,ga,smul_eq_mul,mul_one,LinearMap.mem_ker.mp (hf hx)]
    abel
  exact one_ne_zero (ga.symm.trans (ex ▸ h))

theorem detCert [FiniteDimensional K A] (ne : ¬ A ≤ B) :
    Cert A {C | C < A ∨ C ≤ B} (finrank K A) := by
  obtain ⟨p,hp,np⟩ := partialRetraction ne
  let e := Module.finBasis K A
  let f := e.det.toMultilinearMap.compLinearMap (fun _ => p)
  refine ⟨f,⟨fun i => e i,fun i => (e i).property,?_⟩,?_⟩
  · change e.det (fun i => p (e i)) = 1
    simp_rw [hp]
    exact e.det_self
  intro D hd y hy
  change e.det (fun i => p (y i)) = 0
  by_contra nz
  have surj : D.map p = ⊤ := by
    apply top_unique
    rw [← (e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr nz)).2]
    exact Submodule.span_le.mpr (range_subset_iff.mpr fun i => ⟨_,hy i,rfl⟩)
  rcases hd with h|h
  · apply h.not_ge
    intro a ha
    obtain ⟨d,hd,ed⟩ := (show (⟨a,ha⟩ : A) ∈ D.map p by rw [surj]; exact Submodule.mem_top)
    have e' : (⟨d,h.le hd⟩ : A) = ⟨a,ha⟩ := (hp _).symm.trans ed
    have da : d = a := congrArg Subtype.val e'
    exact da ▸ hd
  exact np (top_unique (surj.ge.trans (Submodule.map_mono h)))


theorem Cert.extend (h : Cert A T r) (fin : S.Finite) (bad : ∀ B ∈ S, ¬ A ≤ B) :
    Cert A (T ∪ down S) (r + S.ncard) := by
  induction S,fin using Set.Finite.induction_on with
  | empty =>
    rw [ncard_empty,add_zero]
    apply h.mono
    rintro _ (ht | ⟨_,hx,_⟩)
    · exact ht
    exact hx.elim
  | @insert B S ne fin ih =>
    have c := ih (fun D hd => bad D (mem_insert_of_mem _ hd))
    have e := c.append (bad B (mem_insert _ _))
    rw [ncard_insert_of_notMem ne fin, ← Nat.add_assoc]
    apply e.mono
    rintro _ (ht | ⟨D,hd,le⟩)
    · exact Or.inl (Or.inl ht)
    rcases mem_insert_iff.mp hd with rfl|hs
    · exact Or.inr le
    exact Or.inl (Or.inr ⟨D,hs,le⟩)

theorem missingCert (hs : Based S) (ha : A ∈ peaks S) (na : A ≠ ⊥)
    [FiniteDimensional K A] (bound : finrank K A ≤ n)
    (cost : finrank K A + (peaks S).ncard ≤ n + 2) :
    Cert A {C | C ∈ down S ∧ ¬ A ≤ C} n := by
  let R := peaks S \ {A}
  have fin : R.Finite := hs.finite.sdiff
  have fail : ∀ D ∈ R, ¬ A ≤ D := by
    intro D hd le
    exact hd.2 (le_antisymm (ha.2 hd.1.1 le) le)
  have cover : {C | C ∈ down S ∧ ¬ A ≤ C} ⊆ {C | C < A} ∪ down R := by
    rintro C ⟨hc,hn⟩
    rw [← hs.down_peaks] at hc
    obtain ⟨D,hd,le⟩ := hc
    by_cases e : D = A
    · exact Or.inl (lt_of_le_not_ge (e ▸ le) hn)
    exact Or.inr ⟨D,⟨hd,e⟩,le⟩
  by_cases em : R.Nonempty
  · obtain ⟨B,hb⟩ := em
    have cert := (detCert (fail B hb)).extend (fin.sdiff (t := {B}))
        (fun D hd => fail D hd.1)
    have c1 : R.ncard + 1 = (peaks S).ncard := ncard_sdiff_singleton_add_one ha hs.finite
    have c2 := ncard_sdiff_singleton_add_one hb fin
    apply (cert.pad na (by omega)).mono
    intro C hc
    rcases cover hc with lt|⟨D,hd,le⟩
    · exact Or.inl (Or.inl lt)
    by_cases e : D = B
    · exact Or.inl (Or.inr (e ▸ le))
    exact Or.inr ⟨D,⟨hd,e⟩,le⟩
  apply ((detCert (mt le_bot_iff.mp na)).pad na bound).mono
  intro C hc
  rcases cover hc with lt|⟨D,hd,_⟩
  · exact Or.inl lt
  exact (em ⟨_,hd⟩).elim

/-- Theorem 2. Single-degree equality against an arbitrary family of rivals. -/
theorem unrestricted (hs : Based S)
    (positive : ∃ A ∈ S, A ≠ ⊥) (fin : ∀ A ∈ peaks S, FiniteDimensional K A)
    {d : ℕ} (dim : ∀ A ∈ peaks S, finrank K A ≤ d)
    (size : max (max (peaks S).ncard d) (d + (peaks S).ncard - 2) ≤ n)
    (eq : record (Fin n) T = record (Fin n) S) : down T = down S := by
  have ⟨sizes,cost⟩ := max_le_iff.mp size
  have ⟨count,dimn⟩ := max_le_iff.mp sizes
  refine Subset.antisymm ((degree_le hs count).mp eq.le) ?_
  rw [← hs.down_peaks]
  apply down_le.mpr
  intro A ha
  have nz : A ≠ ⊥ := by
    intro a
    obtain ⟨D,hd,ne⟩ := positive
    exact ne (le_bot_iff.mp ((ha.2 hd (a.symm ▸ bot_le)).trans_eq a))
  have := fin A ha
  have lim := dim A ha
  by_contra bad
  have c := missingCert hs ha nz (lim.trans dimn) (by omega)
  apply c.excludes
  apply (member (Fin n) ha.1).trans
  rw [← eq]
  apply record_down _ (down_mono ?_)
  intro C hc
  exact ⟨(degree_le hs count).mp eq.le (below hc), fun le => bad ⟨C,hc,le⟩⟩


section Finiteness
variable [FiniteDimensional K V]

theorem allCovered (S : Set (Submodule K V)) : S ⊆ down (peaks S) := by
  intro C hc
  let s := {B | B ∈ S ∧ C ≤ B}
  obtain ⟨A,ha,m⟩ := wellFounded_gt.has_min s ⟨C,hc,le_rfl⟩
  refine ⟨A,⟨ha.1,?_⟩,ha.2⟩
  intro D hd le
  exact of_not_not (fun h => m D ⟨hd,ha.2.trans le⟩ (lt_of_le_not_ge le h))

theorem finiteTensor (n : ℕ) : Module.Finite K (Tensor K V (Fin n)) := by
  classical
  let e := Module.finBasis K V
  apply Module.finite_def.mpr
  apply Submodule.fg_def.mpr
  refine ⟨_,Set.finite_range (letter (I := Fin n) e),?_⟩
  apply top_unique
  intro t _
  rw [← expansion e t]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self a))

theorem finRecord (S : Set (Submodule K V)) (n : ℕ) :
    ∃ W : Set (Submodule K V), W.Finite ∧ W ⊆ S ∧
      record (Fin n) S = record (Fin n) W := by
  classical
  have := finiteTensor (K := K) (V := V) n
  let p := record (Fin n) S
  have c := (Submodule.fg_iff_compact p).mp (IsNoetherian.noetherian p)
  have l : p ≤ ⨆ a : S, power (Fin n) a.val := by
    apply record_le.mpr
    intro a ha
    exact le_iSup (fun a : S => power (Fin n) a.val) ⟨a,ha⟩
  obtain ⟨w,hw⟩ := c.exists_finset_of_le_iSup _ l
  let W := Subtype.val '' (w : Set S)
  have sub : W ⊆ S := by rintro _ ⟨a,_,rfl⟩; exact a.property
  refine ⟨W,w.finite_toSet.image _,sub,le_antisymm (hw.trans ?_) (record_down _ (down_mono sub))⟩
  exact iSup₂_le fun a ha => member _ (show a.val ∈ W from ⟨a,ha,rfl⟩)

/-- First half of the finite observation corollary, for arbitrary families. -/
theorem finiteFamilyCriterion (S : Set (Submodule K V)) :
    (∃ N : ℕ, ∀ T, (∀ k : ℕ, 0 < k → k ≤ N → record (Fin k) T = record (Fin k) S) →
      grades T = grades S) ↔ (peaks S).Finite := by
  classical
  constructor
  · rintro ⟨N,hn⟩
    by_cases ne : S.Nonempty
    case neg => exact (Set.not_nonempty_iff_eq_empty.mp ne ▸ Set.finite_empty).subset peaks_sub
    obtain ⟨A,ha⟩ := ne
    choose W hw sub eq using fun k : Fin (N+1) => finRecord S k.val
    let R := insert A (⋃ k, W k)
    have fin : R.Finite := (Set.finite_iUnion hw).insert _
    have subr : R ⊆ S := insert_subset ha (iUnion_subset sub)
    have all : grades R = grades S := by
      apply hn
      intro k _ le
      apply le_antisymm (record_down _ (down_mono subr))
      rw [eq ⟨k,Nat.lt_succ_of_le le⟩]
      apply record_down _ (down_mono ?_)
      exact (subset_iUnion W _).trans (subset_insert ..)
    have incl := (grades_le (based fin (show R.Nonempty from ⟨A,mem_insert _ _⟩))).mp all.ge
    apply fin.subset
    intro C hc
    obtain ⟨B,hb,le⟩ := incl (below hc.1)
    exact (le_antisymm (hc.2 (subr hb) le) le) ▸ hb
  intro fin
  by_cases ne : ∃ A ∈ S, A ≠ ⊥
  · have hs : Based S := ⟨fin,by
      obtain ⟨A,ha,_⟩ := ne
      obtain ⟨B,hb,_⟩ := allCovered S ha
      exact ⟨B,hb⟩,allCovered S⟩
    let d := finrank K V
    let N := max (max (peaks S).ncard d) (d + (peaks S).ncard - 2)
    have pos : 0 < N := lt_of_lt_of_le ((Set.ncard_pos fin).mpr hs.nonempty)
      (le_max_of_le_left (le_max_left _ _))
    refine ⟨N,fun T ht => ?_⟩
    have de := unrestricted hs ne (fun _ _ => inferInstance) (d := d)
      (fun A _ => A.finrank_le) le_rfl (ht N pos le_rfl)
    exact funext fun _ => le_antisymm (record_down _ de.subset) (record_down _ de.symm.subset)
  have z : S ⊆ ({⊥} : Set (Submodule K V)) := by
    intro A ha
    exact not_not.mp fun h => ne ⟨A,ha,h⟩
  have small (X : Set (Submodule K V)) (hx : X ⊆ {⊥}) (n : ℕ) : grades X n = ⊥ := by
    apply le_bot_iff.mp
    apply record_le.mpr
    intro A ha
    rw [show A = ⊥ from hx ha,power_bot]
  refine ⟨1,fun T ht => ?_⟩
  have st : record (Fin 1) T ≤ record (Fin 1) ({⊥} : Set (Submodule K V)) :=
    (ht 1 (by decide) le_rfl).le.trans (record_down _ (down_mono z))
  have hh : Based ({⊥} : Set (Submodule K V)) := based (finite_singleton _) (singleton_nonempty _)
  have le := (degree_le hh (n := 1)
    ((ncard_le_ncard peaks_sub (finite_singleton _)).trans (by simp))).mp st
  have zt : T ⊆ ({⊥} : Set (Submodule K V)) := by
    intro A ha
    obtain ⟨B,hb,l⟩ := le (below ha)
    exact le_bot_iff.mp (l.trans_eq (show B = ⊥ from hb))
  exact funext fun n => (small T zt n).trans (small S z n).symm

end Finiteness


namespace Law.Projection
open Polynomial MeasureTheory
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {u v : I}

/-- Lagrange weights for the two complementary laws, indexed without sorting. -/
def residue (t : J → ℝ) (n : ℕ) (i : J) :=
  (1+(t i)^2)^n / ∏ j ∈ Finset.univ.erase i, (t i - t j)

theorem lagrangeZero (t : J → ℝ) (inj : Function.Injective t)
    (p : ℝ[X]) (small : p.natDegree + 1 < Fintype.card J) :
    (∑ i, p.eval (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j)) = 0 := by
  have nd : p.natDegree < Finset.univ.card (α := J) - 1 := by rw [Finset.card_univ]; omega
  have dl : p.degree < (Finset.univ.card (α := J) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < Finset.univ.card (α := J) by omega))
  rw [← Lagrange.coeff_eq_sum inj.injOn dl,coeff_eq_zero_of_natDegree_lt nd]

theorem residue_ne (t : J → ℝ) (inj : Function.Injective t) (i : J) :
    residue t n i ≠ 0 := by
  apply div_ne_zero (pow_ne_zero _ (denom _))
  exact Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr
    (inj.ne (Finset.mem_erase.mp hj).1.symm))

theorem residue_vanishes (h : u ≠ v) (t : J → ℝ) (inj : Function.Injective t)
    (size : Fintype.card J = 2*(n+1)) {k : ℕ} (le : k ≤ n) (a b : Fin k → I) :
    ∑ i, residue t n i * ∏ j, (line h (t i)).val (a j) (b j) = 0 := by
  obtain ⟨c,r,hr,eq⟩ := line_monomial h a b
  let p : ℝ[X] := C c * X^r * (1+X^2)^(n-k)
  have nd : p.natDegree + 1 < Fintype.card J := by
    have h1 : (1+(X:ℝ[X])^2).natDegree ≤ 2 :=
      natDegree_add_le _ _ |>.trans (by simp)
    have h2 := natDegree_mul_le (p := C c * X^r) (q := (1+X^2)^(n-k))
    have h3 := natDegree_mul_le (p := C c) (q := X^r)
    have h4 := Nat.mul_le_mul_left (n-k) h1
    simp only [natDegree_pow,natDegree_X,natDegree_C,mul_one,zero_add] at h2 h3
    change (C c * X^r * (1+X^2)^(n-k)).natDegree + 1 < _
    omega
  refine Eq.trans (Finset.sum_congr rfl ?_) (lagrangeZero t inj p nd)
  intro i _
  rw [eq]
  simp only [p,eval_mul,eval_C,eval_pow,eval_X,eval_add,eval_one,residue]
  nth_rw 1 [show n = n-k+k by omega]
  rw [pow_add,div_mul_eq_mul_div,mul_div_assoc',mul_div_assoc']
  congr 1
  rw [div_eq_iff (pow_ne_zero _ (denom _))]
  ring

theorem four_slopes :
    let xx := fun t : ℝ => 1/(1+t^2)
    let xy := fun t : ℝ => t/(1+t^2)
    let yy := fun t : ℝ => t^2/(1+t^2)
    let left := fun f : ℝ → ℝ => (4*f (-1) + 5*f 2)/9
    let right := fun f : ℝ → ℝ => (5*f (-2) + 4*f 1)/9
    left xx = 1/3 ∧ right xx = 1/3 ∧ left xy = 0 ∧ right xy = 0 ∧
    left yy = 2/3 ∧ right yy = 2/3 ∧ left (xx * xy) = -1/15 ∧ right (xx * xy) = 1/15 := by
  norm_num


end Law.Projection

section Convex
open MeasureTheory

/-- In finite dimension the convex hull of a compact set is compact. -/
theorem hullCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let F (k : ℕ) := fun p : (Fin k → ℝ) × (Fin k → s) =>
      ∑ i, p.1 i • (p.2 i).val
  let W (k : ℕ) := {w : Fin k → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have c (k : ℕ) : IsCompact (W k) := by
    have e : W k = Set.Icc 0 1 ∩ {w : Fin k → ℝ | ∑ i, w i = 1} := by
      ext w
      refine ⟨fun hw => ⟨⟨hw.1,?_⟩,hw.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      intro i
      exact (Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2
    rw [e]
    exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have eq : convexHull ℝ s =
      ⋃ k ∈ Set.Iic (finrank ℝ E + 1), (F k) '' (W k ×ˢ Set.univ) := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ι,fi,z,w,hz,ind,pos,sum,eq⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let d := Fintype.card ι
      let e := (Fintype.equivFin ι).symm
      have le : d ≤ finrank ℝ E + 1 :=
        ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
      exact ⟨d,le,⟨w ∘ e,fun i => ⟨z (e i),hz (mem_range_self _)⟩⟩,
        ⟨⟨fun i => (pos (e i)).le,(e.sum_comp w).trans sum⟩,trivial⟩,
        (e.sum_comp (fun i => w i • z i)).trans eq⟩
    rintro ⟨k,_,⟨w,z⟩,⟨hw,_⟩,rfl⟩
    exact mem_convexHull_of_exists_fintype w (fun i => (z i).val) hw.1 hw.2
      (fun i => (z i).property) rfl
  rw [eq]
  apply (Set.finite_Iic _).isCompact_biUnion
  intro k _
  exact ((c k).prod isCompact_univ).image (show Continuous (F k) by unfold F; fun_prop)

/-- Every finite list of continuous statistics has a matching finite probability law. -/
theorem finiteMean {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {J : Type*} [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → J → ℝ) (cont : Continuous f) :
    ∃ (ν : Measure Ω) (s : Finset Ω), IsProbabilityMeasure ν ∧
      (∀ᵐ p ∂ν, p ∈ s) ∧ ∀ j, (∫ p, f p j ∂ν) = ∫ p, f p j ∂μ := by
  classical
  have int : Integrable f μ := cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hx : (∫ p, f p ∂μ) ∈ convexHull ℝ (Set.range f) :=
    (convex_convexHull _ _).integral_mem (hullCompact (isCompact_range cont)).isClosed
      (Filter.Eventually.of_forall fun p => subset_convexHull _ _ (mem_range_self p)) int
  obtain ⟨ι,fi,w,z,hw,sw,hz,eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose p hp using hz
  have nz : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ => hw i
  refine ⟨Law.mix p .univ w 1,_,Law.mix_prob p zero_lt_one nz sw,Law.mix_support ..,?_⟩
  intro j
  rw [Law.mix_int p zero_lt_one nz,div_one]
  let l : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  refine Eq.trans ?_ (l.integral_comp_comm int).symm
  rw [← eq,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,hp]; rfl

end Convex

namespace Law.Projection

open MeasureTheory
variable {I : Type*} [Fintype I]

theorem compactProj (I : Type*) [Fintype I] : CompactSpace (Projection I) := by
  let s := {p : I → I → ℝ | (∀ i j, p i j = p j i) ∧ (∀ i j, ∑ k, p i k * p k j = p i j)}
  have closed : IsClosed s := by
    unfold s
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop)
      (by fun_prop)).inter (isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) (by fun_prop))
  refine isCompact_iff_compactSpace.mp (show IsCompact s from ?_)
  refine (isCompact_Icc (a := fun _ _ => (-1:ℝ)) (b := fun _ _ => (1:ℝ))).of_isClosed_subset closed ?_
  intro x hx
  exact ⟨fun i j => (abs_le.mp (bounded ⟨x,hx⟩ i j)).1,
    fun i j => (abs_le.mp (bounded ⟨x,hx⟩ i j)).2⟩

/-- Second half of the finite observation corollary. -/
theorem finiteLawCriterion (μ : Measure (Projection I)) [IsProbabilityMeasure μ] :
    (∃ n : ℕ, ∀ ν : Measure (Projection I), IsProbabilityMeasure ν →
      (∀ k ≤ n, moment μ k = moment ν k) → μ = ν) ↔
    ∃ s : Finset (Projection I), ∀ᵐ x ∂μ, x ∈ s := by
  constructor
  · rintro ⟨n,h⟩
    have := compactProj I
    let f (p : Projection I) (j : (Fin n → I) × (Fin n → I)) :=
      ∏ k, p.val (j.1 k) (j.2 k)
    obtain ⟨ν,s,p,sup,eq⟩ := finiteMean μ f (continuous_pi fun j =>
      continuous_finsetProd _ fun k _ => ((continuous_apply (j.2 k)).comp
        ((continuous_apply (j.1 k)).comp continuous_subtypeVal)))
    have en : moment μ n = moment ν n := Matrix.ext fun a b => (eq (a,b)).symm
    exact ⟨s, (h ν p (fun _ le => lower en le)).symm ▸ sup⟩
  rintro ⟨s,hs⟩
  exact ⟨s.card,fun ν _ e => recover hs le_rfl (e _ le_rfl)⟩


/-- All moments determine any probability law, without a support bound. -/
theorem allMoments {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n, moment μ n = moment ν n) : μ = ν := by
  classical
  have := compactProj I
  let P := agreement μ ν
  let Good (g : Projection I → ℝ) := ∀ (n : ℕ) (a : Fin n → I × I), g * ∏ j, entry (a j) ∈ P
  let A : StarSubalgebra ℝ (BoundedContinuousFunction (Projection I) ℝ) := {
    carrier := {f | ∀ g, Good g → Good ((f : Projection I → ℝ) * g)}
    add_mem' := by
      intro f l hf hl g hg n a
      change (((f : Projection I → ℝ) + l) * g) * _ ∈ _
      rw [add_mul,add_mul]
      exact P.add_mem (hf g hg n a) (hl g hg n a)
    mul_mem' := by
      intro f l hf hl g hg
      change Good (((f : Projection I → ℝ) * l) * g)
      rw [mul_assoc]
      exact hf _ (hl g hg)
    zero_mem' := by
      intro g _ n a
      change (0 * g) * _ ∈ _
      rw [zero_mul,zero_mul]
      exact P.zero_mem
    one_mem' := by
      intro g hg
      change Good (1 * g)
      rwa [one_mul]
    algebraMap_mem' := by
      intro r g hg n a
      change (r • g) * _ ∈ _
      rw [smul_mul_assoc]
      exact P.smul_mem r (hg n a)
    star_mem' := by
      intro f hf
      exact (show star f = f by ext; simp) ▸ hf }
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A) ?_ ?_
  · intro x y hxy
    obtain ⟨i,j,ne⟩ := show ∃ i j, x.val i j ≠ y.val i j from
      by by_contra! he; exact hxy (Subtype.ext (funext fun i => funext (he i)))
    let q := BoundedContinuousFunction.mkOfCompact (⟨entry (I := I) (i,j),
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)⟩ : C(Projection I,ℝ))
    have mq : q ∈ A := by
      intro g hg n a
      have e := hg (n+1) (Fin.cons (i,j) a)
      simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] at e
      change (entry (i,j) * g) * _ ∈ _
      rwa [mul_comm _ g,mul_assoc]
    exact ⟨_,⟨_,⟨q,mq,rfl⟩,rfl⟩,ne⟩
  intro f hf
  have good : Good 1 := by
    intro n a
    rw [one_mul]
    exact read_entries (h n) a
  have z := hf 1 good 0 Fin.elim0
  simp only [mul_one,Fin.prod_univ_zero] at z
  exact z.2.2


/-- The displayed matrix is that of an operator on the genuine tensor space.
Its range detects maximal alternatives and the whole matrix detects the law. -/
theorem matrixRange {μ : Measure (Projection I)} [IsProbabilityMeasure μ]
    {s : Finset (Projection I)} (sup : ∀ᵐ x ∂μ, x ∈ s)
    (pos : ∀ x ∈ s, 0 < μ.real {x}) (n : ℕ) (T : Module.End ℝ (Tensor ℝ (I → ℝ) (Fin n)))
    (matrix : ∀ b : Fin n → I, T (word ℝ (Pi.basisFun ℝ I ∘ b)) =
      ∑ a, moment μ n a b • word ℝ (Pi.basisFun ℝ I ∘ a)) :
    LinearMap.range T = record (Fin n) ((fun p => LinearMap.range (act p)) '' (s : Set (Projection I))) := by
  have eq : T = expected μ n := by
    apply ext_letter (Pi.basisFun ℝ I)
    intro b
    rw [expected,operator,synthesize_letter]
    exact matrix b
  rw [eq]
  exact Atomic.range ⟨sup,pos⟩ n

/-- For ambient dimension at least two the least universally sufficient order is m. -/
theorem sharpOrder (I : Type*) [Fintype I] [Nontrivial I] {m k : ℕ} (hm : 0 < m) :
    (∀ (μ ν : Measure (Projection I)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Finset (Projection I)), (∀ᵐ x ∂μ, x ∈ s) → s.card ≤ m →
      moment μ k = moment ν k → μ = ν) ↔ m ≤ k := by
  rw [← optimal I hm]
  constructor
  · exact fun h μ ν _ _ s hs le e => h μ ν s hs le ((expected_iff ..).mp e)
  exact fun h μ ν _ _ s hs le e => h μ ν s hs le ((expected_iff ..).mpr e)


/-- In dimension one the sole scalar entry is idempotent. -/
theorem scalarLaw [Unique I] {μ ν : Measure (Projection I)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : moment μ 1 = moment ν 1) :
    μ = ν := by
  apply allMoments
  rintro (_|n)
  · exact lower h (Nat.zero_le _)
  ext a b
  have eq (p : Projection I) : (∏ j, p.val (a j) (b j)) = p.val default default := by
    have idem : IsIdempotentElem (p.val default default) := by
      simpa only [IsIdempotentElem,Fintype.sum_unique] using p.property.2 default default
    simp only [show a = fun _ => default from funext fun _ => Subsingleton.elim _ _,
      show b = fun _ => default from funext fun _ => Subsingleton.elim _ _,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,idem.pow_succ_eq]
  have he := congrArg (fun m : Matrix (Fin 1 → I) (Fin 1 → I) ℝ =>
    m (fun _ => default) (fun _ => default)) h
  simpa only [moment,Matrix.of_apply,eq,Fintype.prod_unique] using he

/-- Block diagonal encoding of a labelled family of projectors. -/
def block {J : Type*} [Fintype J] [DecidableEq J] (p : J → Projection I) :
    Projection (J × I) := by
  refine ⟨fun i j => if i.1 = j.1 then (p i.1).val i.2 j.2 else 0,?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j
    · subst j
      simpa using (p i).property.1 a b
    simp [h,Ne.symm h]
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    simp [ite_mul,eq_comm, (p i).property.2]
  simp [ite_mul,h]

theorem flagLaw {J : Type*} [Fintype J] [DecidableEq J]
    {μ ν : Measure (J → Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Finset (J → Projection I)} {n : ℕ}
    (sup : ∀ᵐ p ∂μ, p ∈ s) (size : s.card ≤ n)
    (h : moment (μ.map block) n = moment (ν.map block) n) : μ = ν := by
  classical
  have := compactProj I
  have emb : MeasurableEmbedding (block (J := J) (I := I)) := by
    apply Continuous.measurableEmbedding
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro a
      apply continuous_pi
      intro b
      by_cases h : a.1 = b.1
      · simp only [h,ite_true]
        exact (continuous_apply b.2).comp ((continuous_apply a.2).comp (continuous_subtypeVal.comp (continuous_apply b.1)))
      simp only [ite_eq_right h]
      exact continuous_const
    intro p q eq
    funext j
    apply Subtype.ext
    funext a b
    have e := congrArg (fun z => z.val (j,a) (j,b)) eq
    simpa [block] using e
  have prob (ρ : Measure (J → Projection I)) [IsProbabilityMeasure ρ] :
      IsProbabilityMeasure (ρ.map block) :=
    (Measure.isProbabilityMeasure_map_iff emb.measurable.aemeasurable).mpr inferInstance
  have pm := prob μ
  have pn := prob ν
  apply emb.map_injective
  apply recover (s := s.image block) _ (Finset.card_image_le.trans size) h
  apply (ae_map_iff (p := fun x => x ∈ s.image block) emb.measurable.aemeasurable (Finset.measurableSet _)).mpr
  exact sup.mono fun p hp => Finset.mem_image_of_mem _ hp


end Law.Projection

section Lower
open Polynomial Function
variable {I D : Type*} [DecidableEq I] [DecidableEq D] [Fintype D]

def blend (z : Finset I) (x y : I → V) (t : K) (i : I) :=
  if i ∈ z then x i + t • y i else x i

/-- A separate tensor letter is permitted in each slot.  The top coefficient
    is the evaluation on the missing projective point at infinity. -/
theorem blend_poly (f : MultilinearMap (RingHom.id K) (fun _ : I => V) K)
    (z : Finset I) (x y : I → V) :
    ∃ p : K[X], p.natDegree ≤ z.card ∧ (∀ t, p.eval t = f (blend z x y t)) ∧
      p.coeff z.card = f (fun i => if i ∈ z then y i else x i) := by
  induction z using Finset.induction_on generalizing x with
  | empty => exact ⟨C (f x),by simp,by intro t; rw [eval_C]; congr 1,by simp⟩
  | @insert i z hi ih =>
    obtain ⟨p,dp,hp,ep⟩ := ih x
    obtain ⟨q,dq,hq,eq⟩ := ih (update x i (y i))
    refine ⟨p + X*q,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      refine natDegree_add_le _ _ |>.trans (max_le (by omega) ((natDegree_mul_le).trans ?_))
      rw [natDegree_X]
      omega
    · intro t
      have F : blend (insert i z) x y t = update (blend z x y t) i (x i + t • y i) := by
        funext j
        by_cases h : j = i
        · subst j; simp [blend]
        simp [h,blend]
      have G (v : V) : update (blend z x y t) i v = blend z (update x i v) y t := by
        funext j
        by_cases h : j = i
        · subst j; simp [blend,hi]
        simp [h,blend]
      rw [eval_add,eval_mul,eval_X,hp,hq,F,f.map_update_add,f.map_update_smul,G,G,
          update_eq_self,RingHom.id_apply,smul_eq_mul]
    · rw [Finset.card_insert_of_notMem hi,coeff_add,coeff_X_mul,
        coeff_eq_zero_of_natDegree_lt (dp.trans_lt (Nat.lt_succ_self _)),zero_add,eq]
      congr 1
      funext j
      by_cases h : j = i
      · subst j; simp [hi]
      simp [h]

theorem interp_mem (P : Submodule K (Tensor K V I)) (z : Finset I) (x y : I → V)
    (s : Finset K) (lt : z.card < s.card ∨ z.card ≤ s.card ∧
      word K (fun i => if i ∈ z then y i else x i) ∈ P) (h : ∀ t ∈ s, word K (blend z x y t) ∈ P) :
    word K (fun i => if i ∈ z then y i else x i) ∈ P ∧
    ∀ t : K, word K (blend z x y t) ∈ P := by
  have dual (v : Tensor K V I) (h0 : ∀ f : Tensor K V I →ₗ[K] K, P ≤ LinearMap.ker f → f v = 0) :
      v ∈ P := by
    by_contra bad
    obtain ⟨f,hf,eq⟩ := (0 : P →ₗ[K] K).exists_extend_of_notMem bad 1
    exact zero_ne_one ((h0 f (fun w hw => LinearMap.congr_fun hf ⟨w,hw⟩)).symm.trans eq)
  have vanish (f : Tensor K V I →ₗ[K] K) (hf : P ≤ LinearMap.ker f) :
      f (word K (fun i => if i ∈ z then y i else x i)) = 0 ∧ ∀ t : K, f (word K (blend z x y t)) = 0 := by
    obtain ⟨p,dp,hp,ep⟩ := blend_poly (f.compMultilinearMap (word K)) z x y
    have dz : p.degree < s.card := by
      apply (degree_lt_iff_coeff_zero p s.card).mpr
      intro m hm
      by_cases hlt : z.card < m
      · exact coeff_eq_zero_of_natDegree_lt (dp.trans_lt hlt)
      rcases lt with hlt|⟨le,hh⟩
      · omega
      rw [show m = z.card by omega,ep]
      exact hf hh
    have zero := eq_zero_of_degree_lt_of_eval_finset_eq_zero s dz
      (fun t ht => (hp t).trans (hf (h t ht)))
    subst p
    exact ⟨ep.symm.trans (by simp),fun t => (hp t).symm.trans (by simp)⟩
  exact ⟨dual _ fun f h => (vanish f h).1, fun t => dual _ fun f h => (vanish f h).2 t⟩

def pencil (p : D) (t : K) : Submodule K ((D → K) × K) :=
  LinearMap.ker ((LinearMap.proj p).comp (LinearMap.fst K (D → K) K) -
    t • LinearMap.snd K (D → K) K)

omit [DecidableEq D] [Fintype D] in
theorem pencil_mem (p : D) (t : K) (x : (D → K) × K) :
    x ∈ pencil p t ↔ x.1 p = t * x.2 :=
  (LinearMap.mem_ker).trans sub_eq_zero

omit [DecidableEq D] [Fintype D] in
theorem pencil_le (p : D) (t u : K) (h : pencil p t ≤ pencil p u) : t = u := by
  have f := (pencil_mem p u _).mp (h ((pencil_mem p t (fun _ => t,1)).mpr (by simp)))
  simpa using f

omit [DecidableEq D] in
theorem pencil_dim (p : D) (t : K) : finrank K (pencil p t) = Fintype.card D := by
  let g := (LinearMap.proj p).comp (LinearMap.fst K (D → K) K) - t • LinearMap.snd K (D → K) K
  have surj : Surjective g := fun y => ⟨(fun _ => y,0),show y - t*0 = y by simp⟩
  have eq := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_prod,finrank_pi,finrank_self] at eq
  change finrank K (LinearMap.ker g) = _
  omega

def horizon (K : Type u) [Field K] (D : Type*) :=
  LinearMap.range (LinearMap.inl K (D → K) K)

omit [DecidableEq D] [Fintype D] in
theorem cross_pencil (p : D) (t : K) :
    ¬ horizon K D ≤ pencil p t ∧ ¬ pencil p t ≤ horizon K D := by
  constructor
  · intro le
    have eq := (pencil_mem p t _).mp (le ⟨fun _ => 1,rfl⟩)
    simp at eq
  intro le
  obtain ⟨x,hx⟩ := le ((pencil_mem p t (fun _ => t,1)).mpr (by simp))
  exact zero_ne_one (congrArg Prod.snd hx)

theorem vertical_in (p : D) (s : Finset K)
    (T : Set (Submodule K ((D → K) × K)))
    (hs : ∀ t ∈ s, pencil p t ∈ T)
    (hw : ∀ j : D, (wall (Pi.basisFun K D) j).map (LinearMap.inl K (D → K) K) ∈ T)
    (hn : n + 1 < Fintype.card D + s.card ∨ n < s.card ∨ n < Fintype.card D) :
    power (Fin n) (horizon K D) ≤ record (Fin n) T := by
  let e := Pi.basisFun K D
  let L := LinearMap.inl K (D → K) K
  let P := record (Fin n) T
  have vanish : (P.mkQ.comp (tensorMap (Fin n) L)).compMultilinearMap (word K) = 0 := by
    apply Basis.ext_multilinear (ιM := fun _ => D) (fun _ => e)
    intro b
    change P.mkQ (tensorMap (Fin n) L (word K (fun i => e (b i)))) = 0
    rw [tensorMap_word,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    by_cases hb : Surjective b
    · let z := Finset.univ.filter fun i => b i = p
      have small : z.card < s.card := by
        have zle := Finset.card_le_univ z
        rw [Fintype.card_fin] at zle
        have cover : Finset.univ.erase p ⊆ zᶜ.image b := by
          intro j hj
          obtain ⟨i,rfl⟩ := hb j
          exact Finset.mem_image.mpr ⟨i,by simp [z,(Finset.mem_erase.mp hj).1],rfl⟩
        have c := (Finset.card_le_card cover).trans Finset.card_image_le
        rw [Finset.card_compl,Fintype.card_fin,Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ] at c
        have bd := Fintype.card_le_of_surjective b hb
        rw [Fintype.card_fin] at bd
        omega
      let y := fun i => L (e (b i))
      let x := fun i => if i ∈ z then (0,1) else y i
      have incl := (interp_mem P z x y s (Or.inl small) (by
        intro t ht
        apply member _ (hs t ht)
        apply word_mem
        intro i
        rw [pencil_mem]
        by_cases h : b i = p
        · simp [blend,x,z,h,y,e,L,Pi.basisFun_apply]
        simp [blend,x,z,h,y,e,L,Pi.basisFun_apply])).1
      have same : (fun i => if i ∈ z then y i else x i) = y := by
        funext i; by_cases h : i ∈ z <;> simp [x,h]
      rw [same] at incl
      exact incl
    obtain ⟨j,hj⟩ := not_forall.mp hb
    exact member _ (hw j) (word_mem fun i => ⟨e (b i),
      (wall_mem e _ _).mpr fun eq => hj ⟨i,eq⟩,rfl⟩)
  rw [horizon,← tensorMap_range]
  intro v hv
  obtain ⟨w,rfl⟩ := hv
  have eq : P.mkQ.comp (tensorMap (Fin n) L) = 0 :=
    ext (MultilinearMap.congr_fun vanish)
  exact (Submodule.Quotient.mk_eq_zero P).mp (LinearMap.congr_fun eq w)

theorem peaks_eq_of_rank [FiniteDimensional K V] (h : ∀ A ∈ S, finrank K A = r) :
    peaks S = S := by
  refine le_antisymm peaks_sub ?_
  intro A ha
  refine ⟨ha,fun B hb le => ?_⟩
  exact (Submodule.eq_of_le_of_finrank_le le ((h B hb).trans (h A ha).symm).le).ge

omit [DecidableEq D] [Fintype D] in
theorem ncard_pencil (s : Finset K) (p : D) : (pencil p '' (s : Set K)).ncard = s.card := by
  rw [ncard_image_of_injective _ (show Injective (pencil p (K := K)) from
    fun a b h => pencil_le p a b h.le),ncard_coe_finset]

omit [DecidableEq D] [Fintype D] in
theorem horizon_miss (s : Finset K) (p : D) : horizon K D ∉ down (pencil p '' (s : Set K)) := by
  rintro ⟨_,⟨t,_,rfl⟩,h⟩
  exact (cross_pencil p t).1 h

/-- With h−1 distinct elements of the field we have h projective lines.
    The first case also covers h = 1, with no elements required. -/
theorem sharpMulti {d h : ℕ} (hd : 2 ≤ d) (s : Finset K) (hs : s.card + 1 = h) :
    ∃ S T : Set (Submodule K ((Fin d → K) × K)),
      S.Finite ∧ T.Finite ∧ peaks S = S ∧ S.ncard = h ∧ (∀ A ∈ S, finrank K A = d) ∧
      down S ≠ down T ∧ ∀ n < max (max h d) (d+h-2), record (Fin n) S = record (Fin n) T := by
  let p : Fin d := ⟨0,by omega⟩
  let U := pencil p '' (s : Set K)
  let L := LinearMap.inl K (Fin d → K) K
  let H := horizon K (Fin d)
  let S := insert H U
  let e := Pi.basisFun K (Fin d)
  let T := U ∪ range (fun j => (wall e j).map L)
  have uf : U.Finite := s.finite_toSet.image _
  have dim : ∀ A ∈ S, finrank K A = d := by
    rintro A (rfl|⟨t,_,rfl⟩)
    · change finrank K (LinearMap.range L) = d
      rw [LinearMap.finrank_range_of_inj (LinearMap.inl_injective ..),finrank_pi,Fintype.card_fin]
    rw [pencil_dim,Fintype.card_fin]
  have mem : H ∉ down U := horizon_miss s p
  have dom : T ⊆ down S := by
    rintro A (hu|⟨j,rfl⟩)
    · exact below (Or.inr hu)
    exact ⟨H,Or.inl rfl,fun x ⟨v,_,hv⟩ => ⟨v,hv⟩⟩
  refine ⟨S,T,uf.insert _,uf.union (finite_range _),peaks_eq_of_rank dim,?_,dim,?_,?_⟩
  · rw [show S = insert H U from rfl,ncard_insert_of_notMem (fun h => mem (below h)) uf]
    exact congrArg (·+1) (ncard_pencil s p) |>.trans hs
  · intro eq
    have w : H ∈ down T := eq ▸ below (show H ∈ S from Or.inl rfl)
    obtain ⟨_,hu|⟨j,rfl⟩,hl⟩ := w
    · exact mem ⟨_,hu,hl⟩
    obtain ⟨y,hy,he⟩ := hl ⟨e j,rfl⟩
    have ey : y = e j := LinearMap.inl_injective he
    exact (wall_mem e j j).mp (ey ▸ hy) rfl
  intro n hn
  refine le_antisymm (record_le.mpr ?_) (record_down _ (down_le.mpr dom))
  rintro A (rfl|hu)
  · refine vertical_in p s T (fun t ht => Or.inl ⟨t,ht,rfl⟩) (fun j => Or.inr ⟨j,rfl⟩) ?_
    rw [Fintype.card_fin]
    omega
  exact member _ (Or.inl hu)

/-- The one-dimensional target case.  Exchange one of h distinct slopes
    for the vertical line.  The two h-subsets agree in every order below h. -/
theorem sharpLines (s : Finset K) (hs : 0 < s.card) :
    ∃ S T : Set (Submodule K ((Fin 1 → K) × K)),
      S.Finite ∧ T.Finite ∧ peaks S = S ∧ peaks T = T ∧ S.ncard = s.card ∧ T.ncard = s.card ∧
      (∀ A ∈ S ∪ T, finrank K A = 1) ∧ down S ≠ down T ∧
      ∀ n < s.card, record (Fin n) S = record (Fin n) T := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hs
  let p : Fin 1 := 0
  let S := pencil p '' (s : Set K)
  let U := pencil p '' (s.erase a : Set K)
  let H := horizon K (Fin 1)
  let T := insert H U
  have sf : S.Finite := s.finite_toSet.image _
  have uf : U.Finite := (s.erase a).finite_toSet.image _
  have incl : U ⊆ S := image_mono (Finset.erase_subset _ _)
  have dim : ∀ A ∈ S, finrank K A = 1 := by
    rintro A ⟨t,_,rfl⟩
    rw [pencil_dim,Fintype.card_fin]
  have other : ∀ A ∈ T, finrank K A = 1 := by
    rintro A (rfl|hu)
    · unfold H horizon
      rw [LinearMap.finrank_range_of_inj (LinearMap.inl_injective ..),finrank_pi,Fintype.card_fin]
    exact dim _ (incl hu)
  have ds : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
  refine ⟨S,T,sf,uf.insert _,peaks_eq_of_rank dim,peaks_eq_of_rank other,ncard_pencil s p,?_,
    fun A hm => hm.elim (dim A) (other A),?_,?_⟩
  · have nm : H ∉ U := fun h => horizon_miss s p (below (incl h))
    rw [show T = _ from rfl,ncard_insert_of_notMem nm uf]
    exact congrArg (·+1) (ncard_pencil _ p) |>.trans ds
  · intro eq
    exact horizon_miss s p (eq.symm ▸ below (show H ∈ T from Or.inl rfl))
  intro n hn
  apply le_antisymm
  · apply record_le.mpr
    rintro _ ⟨t,_,rfl⟩
    apply power_le.mpr
    intro v hv
    let x : Fin n → (Fin 1 → K) × K := fun i => (0,(v i).2)
    let y : Fin n → (Fin 1 → K) × K := fun i => (fun _ => (v i).2,0)
    have small : (Finset.univ : Finset (Fin n)).card ≤ (s.erase a).card := by
      rw [Finset.card_univ,Fintype.card_fin]; omega
    have z := (interp_mem (record (Fin n) T) Finset.univ x y (s.erase a)
      (Or.inr ⟨small,by
        apply member _ (show H ∈ T from Or.inl rfl)
        apply word_mem
        intro i
        simp only [Finset.mem_univ,ite_true]
        exact ⟨_,rfl⟩⟩) (by
          intro u hu
          apply member _ (show pencil p u ∈ T from Or.inr ⟨u,hu,rfl⟩)
          apply word_mem
          intro i
          simp [pencil_mem,blend,x,y])).2 t
    have e : blend Finset.univ x y t = v := by
      funext i
      apply Prod.ext
      · funext j
        rw [Subsingleton.elim j p]
        simpa [blend,x,y] using ((pencil_mem p t _).mp (hv i)).symm
      simp [blend,x,y]
    exact e ▸ z
  apply record_le.mpr
  rintro A (rfl|ha)
  · apply power_le.mpr
    intro v hv
    choose b hb using hv
    let x : Fin n → (Fin 1 → K) × K := fun i => (0,b i p)
    have small : (Finset.univ : Finset (Fin n)).card < s.card := by simpa using hn
    have z := (interp_mem (record (Fin n) S) Finset.univ x v s (Or.inl small) (by
      intro t ht
      apply member _ (show pencil p t ∈ S from ⟨t,ht,rfl⟩)
      apply word_mem
      intro i
      rw [pencil_mem]
      simp [blend,x,← hb i])).1
    simpa using z
  exact member _ (incl ha)

end Lower
end Graviterra.TensorDetection

namespace Graviterra.TensorDetection.Law
open Set MeasureTheory
namespace Projection
variable {I : Type*} [Fintype I]

def point [DecidableEq I] (p : Projection I) (i j : I) :=
  (2 * p.val i j - if j = i then 1 else 0) / Real.sqrt (Fintype.card I)

theorem sphere [DecidableEq I] [Nonempty I] (p q : Projection I) :
    ∑ i, ∑ j, point p i j * point q i j =
      1 - 2 * discrepancy q p / Fintype.card I := by
  let d : ℝ := Fintype.card I
  have pos : 0 < d := by unfold d; positivity
  have row (i : I) : ∑ j, point p i j * point q i j =
      (1 - 2 * ∑ j, (p.val i j - q.val i j)^2) / d := by
    rw [affine_row]
    have e (j : I) : point p i j * point q i j =
        (4 * (q.val i j * p.val i j) +
          if j = i then 1 - 2 * (p.val i j + q.val i j) else 0) / d := by
      rw [point,point,div_mul_div_comm,← sq,Real.sq_sqrt pos.le]
      congr 1
      by_cases h : j = i <;> simp only [h,ite_true,ite_false] <;> ring
    simp_rw [e,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
    simp
    ring
  simp_rw [row,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,discrepancy]
  change (d - _)/d = 1 - _/d
  rw [sub_div,div_self pos.ne']

theorem sphere_unit [DecidableEq I] [Nonempty I] (p : Projection I) :
    ∑ i, ∑ j, (point p i j)^2 = 1 := by
  simpa [sq,discrepancy] using sphere p p


/-- At the nested zero, line and plane, two unit tests give respectively
    the mass on the nonzero spaces and the mass on the plane. -/
theorem nestedWeights {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (z l h : Projection I) (x y : Setting I)
    (xt : response x z = 0 ∧ response x l = 1 ∧ response x h = 1)
    (yt : response y z = 0 ∧ response y l = 0 ∧ response y h = 1)
    (sm : ∀ᵐ p ∂μ, p = z ∨ p = l ∨ p = h)
    (sn : ∀ᵐ p ∂ν, p = z ∨ p = l ∨ p = h)
    (eq : moment μ 1 = moment ν 1) : μ = ν := by
  have obs (v : Setting I) : response v ∈ agreement μ ν := by
    have a : Products response (agreement μ ν) 1 :=
      (read_entries eq).transfer (fun t => quad_span t.val)
    simpa using a (fun _ => v)
  apply Measure.ext
  intro s hs
  let g : Projection I → ℝ := s.indicator 1
  let f : Projection I → ℝ :=
    g z • (1 : Projection I → ℝ) + (g l - g z) • response x + (g h - g l) • response y
  have hf : f ∈ agreement μ ν := Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ agreement_one)
      (Submodule.smul_mem _ _ (obs x))) (Submodule.smul_mem _ _ (obs y))
  have he : ∀ p, p = z ∨ p = l ∨ p = h → f p = g p := by
    rintro _ (rfl|rfl|rfl) <;> simp [f,xt.1,xt.2.1,xt.2.2,yt.1,yt.2.1,yt.2.2]
  have ee := (integral_congr_ae (sm.mono he)).symm.trans (hf.2.2.trans (integral_congr_ae (sn.mono he)))
  unfold g at ee
  rw [integral_indicator_one hs,integral_indicator_one hs,measureReal_eq_measureReal_iff] at ee
  exact ee

theorem residue_sign {J : Type*} [Fintype J] [DecidableEq J]
    (t : J → ℝ) (n : ℕ) (i : J) :
    residue t n i = (-1)^((Finset.univ.erase i).filter (fun j => t i < t j)).card *
      ((1+(t i)^2)^n / ∏ j ∈ Finset.univ.erase i, |t i - t j|) := by
  let s := Finset.univ.erase i
  let a : ℝ := (-1)^(s.filter (fun j => t i < t j)).card
  have prod : ∏ j ∈ s, |t i - t j| = a * ∏ j ∈ s, (t i - t j) := by
    have e (j : J) : |t i - t j| = (if t i < t j then -1 else 1) * (t i - t j) := by
      by_cases h : t i < t j
      · simp [h,abs_of_neg (sub_neg.mpr h)]
      simp [h,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
    simp_rw [e,Finset.prod_mul_distrib,← Finset.prod_filter]
    rw [Finset.prod_const]
  change _ = a * (_ / ∏ j ∈ s, |t i - t j|)
  have ne : a ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [prod,← mul_div_assoc,mul_div_mul_left _ _ ne]
  rfl

end Projection
end Graviterra.TensorDetection.Law

namespace Graviterra.TensorDetection
open Set Function
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {S : Set (Submodule K V)} {A : Submodule K V}

theorem closure (S : Set (Submodule K V)) :
    S ⊆ decode (grades S) ∧
    (∀ T : Set (Submodule K V), S ⊆ T → decode (grades S) ⊆ decode (grades T)) ∧
    decode (grades (decode (grades S))) = decode (grades S) := by
  refine ⟨(adjunction _).mp le_rfl,?_,by rw [closure_record]⟩
  intro T h C hc n
  exact (hc n).trans (record_down _ (down_mono h))

theorem greatest (I : Type w) (h : A ∈ S) (le : ∀ B ∈ S, B ≤ A) :
    record I S = power I A :=
  le_antisymm (record_le.mpr (fun B hb => power_mono _ (le B hb))) (member _ h)

theorem fresh (I : Type w) [Fintype I] (S : Set (Submodule K V)) :
    Submodule.span K {y | ∃ x : I → V, (∀ i, ∃ A ∈ S, x i ∈ A) ∧ word K x = y} =
      power I (sSup S) := by
  classical
  let P := Submodule.span K {y | ∃ x : I → V, (∀ i, ∃ A ∈ S, x i ∈ A) ∧ word K x = y}
  refine le_antisymm (Submodule.span_le.mpr ?_) (power_le.mpr ?_)
  · rintro _ ⟨x,hx,rfl⟩
    apply word_mem
    intro i
    obtain ⟨_,ha,hi⟩ := hx i
    exact le_sSup ha hi
  have step (s : Finset I) (x : I → V) (h : ∀ i ∈ s, x i ∈ sSup S)
      (k : ∀ i ∉ s, ∃ A ∈ S, x i ∈ A) : word K x ∈ P := by
    induction s using Finset.induction_on generalizing x with
    | empty => exact Submodule.subset_span ⟨x,fun i => k i (Finset.notMem_empty _),rfl⟩
    | @insert i s hi ih =>
      have hl : sSup S ≤ P.comap ((word K).toLinearMap x i) := by
        apply sSup_le
        intro A ha v hv
        change word K (update x i v) ∈ P
        apply ih
        · intro j hj
          rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
          exact h j (Finset.mem_insert_of_mem hj)
        intro j hj
        by_cases e : j = i
        · subst j; exact ⟨A,ha,by simpa⟩
        rw [update_of_ne e]
        exact k j (by simp [e,hj])
      have hh := hl (h i (Finset.mem_insert_self _ _))
      change word K (update x i (x i)) ∈ P at hh
      rwa [update_eq_self] at hh
  exact fun x h => step Finset.univ x (fun i _ => h i) (by simp)
end Graviterra.TensorDetection

namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory

/-- The Lagrange formula itself, including the normalization, supplies the
    positive and negative probability laws with exactly the stated order gap. -/
theorem lagrangeLaws {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u v : I} {n : ℕ} (h : u ≠ v) (t : J → ℝ) (inj : Function.Injective t)
    (size : Fintype.card J = 2*(n+1)) :
    let p := fun j => line h (t j)
    let w := residue t n
    let s := Finset.univ.filter (fun j => 0 < w j)
    let c := ∑ j ∈ s, w j
    let μ := ∑ j ∈ s, ENNReal.ofReal (w j / c) • Measure.dirac (p j)
    let ν := ∑ j ∈ sᶜ, ENNReal.ofReal (-w j / c) • Measure.dirac (p j)
    0 < c ∧ (∑ j ∈ sᶜ, -w j) = c ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      s.card = n+1 ∧ sᶜ.card = n+1 ∧
      (∀ k, moment μ k = moment ν k ↔ k ≤ n) := by
  classical
  intro p w s c μ ν
  have injp : Function.Injective p := (line_injective h).comp inj
  have zero : ∑ i, w i = 0 := by
    simpa [w] using residue_vanishes h t inj size (Nat.zero_le _) Fin.elim0 Fin.elim0
  have hp : ∀ i ∈ s, 0 < w i := fun i hi => (Finset.mem_filter.mp hi).2
  have hn : ∀ i ∈ sᶜ, 0 ≤ -w i := by
    intro i hi
    apply neg_nonneg.mpr
    exact le_of_not_gt fun hh => Finset.mem_compl.mp hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩)
  have ne : s.Nonempty := by
    by_contra bad
    have hw (i : J) (_ : i ∈ Finset.univ) : w i ≤ 0 :=
      le_of_not_gt fun hh => bad ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩⟩
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
    exact residue_ne (n := n) t inj i ((Finset.sum_eq_zero_iff_of_nonpos hw).mp zero i (Finset.mem_univ i))
  have nc : 0 < c := Finset.sum_pos hp ne
  have sym (f : J → ℝ) (z : ∑ i, f i = 0) :
      ∑ i ∈ s, f i = ∑ i ∈ sᶜ, -f i := by
    rw [Finset.sum_neg_distrib,← add_eq_zero_iff_eq_neg,Finset.sum_add_sum_compl,z]
  have ha : ∀ᵐ x ∂μ, x ∈ s.image p := mix_support p s w c
  have hb : ∀ᵐ x ∂ν, x ∈ sᶜ.image p := mix_support p sᶜ (fun i => -w i) c
  have : IsProbabilityMeasure μ := mix_prob p nc (fun i hi => (hp i hi).le) rfl
  have : IsProbabilityMeasure ν := mix_prob p nc hn (sym w zero).symm
  have diff : μ ≠ ν := by
    intro eq
    rw [← eq] at hb
    obtain ⟨x,hx,hy⟩ := (ha.and hb).exists
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hy
    exact Finset.mem_compl.mp hj ((injp e).symm ▸ hi)
  have eq : moment μ n = moment ν n := by
    ext a b
    let f := fun x : Projection I => ∏ j, x.val (a j) (b j)
    have z : ∑ j, w j * f (p j) = 0 := residue_vanishes h t inj size le_rfl a b
    change (∫ x, f x ∂mix p s w c) = ∫ x, f x ∂mix p sᶜ (fun i => -w i) c
    rw [mix_int p nc (fun i hi => (hp i hi).le),mix_int p nc hn,sym _ z]
    simp only [neg_mul]
  have l := (large_support diff eq ha).trans Finset.card_image_le
  have r := (large_support (Ne.symm diff) eq.symm hb).trans Finset.card_image_le
  have total := Finset.card_add_card_compl s
  refine ⟨nc,(sym w zero).symm,inferInstance,inferInstance,diff,by omega,by omega,?_⟩
  intro k
  refine ⟨?_,lower eq⟩
  intro ek
  have bound := (large_support diff ek ha).trans Finset.card_image_le
  omega

end Graviterra.TensorDetection.Law.Projection

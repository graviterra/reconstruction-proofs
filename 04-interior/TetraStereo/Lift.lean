module
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

@[expose] public section
/-!
# Graviterra · Quotient geometry of a first win
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
open Set Metric
namespace Graviterra.FirstWin
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}

def digits (V : Set E) (q : E) := insert 0 (insert q V)

/-- A parity-complete empty configuration in a discrete subgroup. Supports
are normalized to one at the top. Each is zero on its own contact. -/
structure Configuration (L : AddSubgroup E) (V : Set E) (q : E) (c : E →ₗ[ℝ] ℝ)
    (h : E → E →ₗ[ℝ] ℝ) : Prop where
  finite : V.Finite
  integral : digits V q ⊆ L
  cost : 0 < c q
  level : ∀ v ∈ V, 0 < c v ∧ c v < c q
  support : ∀ v ∈ V, h v v = 0 ∧ h v q = 1 ∧ ∀ w ∈ V, w ≠ v → 0 < h v w
  parity : ∀ x ∈ L, ∃ p ∈ digits V q, midpoint ℝ x p ∈ L
  empty : ∀ x ∈ L, x ∈ convexHull ℝ (digits V q) → x ∈ digits V q


theorem parity_descent (D : Set E) (fin : D.Finite) (bad : E → Prop)
    (step : ∀ x ∈ L, bad x → ∃ p ∈ D, midpoint ℝ x p ∈ L ∧ bad (midpoint ℝ x p))
    (start : ∃ x ∈ L, bad x) : ∃ z ∈ L, bad z ∧ z ∈ convexHull ℝ D := by
  classical
  obtain ⟨x,xL,bx⟩ := start
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0:E)).mp (fin.insert x).isBounded
  let S := (closedBall (0:E) r ∩ (L : Set E)) ∩ {y | bad y}
  have comp := (isCompact_closedBall (0:E) r).inter_right
    (AddSubgroup.isClosed_of_discreteTopology (U:=L))
  have disc : IsDiscrete (L : Set E) := isDiscrete_iff_discreteTopology.mpr inferInstance
  have fs : S.Finite := (comp.finite (disc.mono inter_subset_right)).inter_of_left _
  have ne : S.Nonempty := ⟨x,⟨hr (mem_insert x D),xL⟩,bx⟩
  obtain ⟨z,⟨⟨zr,zL⟩,bz⟩,hz⟩ := fs.exists_minimalFor (fun y => infDist y (convexHull ℝ D)) S ne
  obtain ⟨p,hp,mL,bm⟩ := step z zL bz
  have mS : midpoint ℝ z p ∈ S := ⟨⟨(convex_closedBall (0:E) r).midpoint_mem zr
    (hr (mem_insert_of_mem _ hp)),mL⟩,bm⟩
  have ph := subset_convexHull ℝ D hp
  obtain ⟨u,hu,minu⟩ := (fin.isCompact_convexHull ℝ).exists_isMinOn ⟨p,ph⟩
    (continuous_const.dist continuous_id : Continuous (fun y : E => dist z y)).continuousOn
  have eq : infDist z (convexHull ℝ D) = dist z u := by
    refine le_antisymm (infDist_le_dist_of_mem hu) ?_
    exact (le_infDist ⟨p,ph⟩).mpr (fun y hy => minu hy)
  have m := infDist_le_dist_of_mem (x:=midpoint ℝ z p)
    ((convex_convexHull ℝ D).midpoint_mem hu ph)
  have md : dist (midpoint ℝ z p) (midpoint ℝ u p) = dist z u / 2 := by
    rw [dist_eq_norm,midpoint_eq_smul_add,midpoint_eq_smul_add,← smul_sub,
      add_sub_add_right_eq_sub,norm_smul,invOf_eq_inv,Real.norm_eq_abs,abs_of_pos (by positivity),
      dist_eq_norm]
    ring
  have le : infDist z (convexHull ℝ D) ≤ infDist (midpoint ℝ z p) (convexHull ℝ D) := by
    exact le_of_not_gt (fun e => e.not_ge (hz mS e.le))
  refine ⟨z,zL,bz,?_⟩
  have eq0 : dist z u = 0 := by linarith [dist_nonneg (x := z) (y := u)]
  exact (dist_eq_zero.mp eq0).symm ▸ hu


omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem Configuration.nn (a : Configuration L V q c h) {p : E} (hp : p ∈ digits V q)
    {v : E} (hv : v ∈ V) : 0 ≤ h v p := by
  obtain ⟨zero,top,other⟩ := a.support v hv
  rcases hp with rfl|rfl|hp
  · simp
  · rw [top]; exact zero_le_one
  by_cases e : p = v
  · rw [e,zero]
  exact (other _ hp e).le

/-- Every integral weak solution up through the top is zero, the top,
or a positive integral multiple of one contact. -/
theorem cheap (a : Configuration L V q c h) {x : E} (lx : x ∈ L)
    (cx : 0 ≤ c x) (tx : c x ≤ c q) (wx : ∀ v ∈ V, 0 ≤ h v x) :
    x = 0 ∨ x = q ∨ ∃ v ∈ V, ∃ n : ℕ, x = (n+1) • v := by
  let good := fun z => z = 0 ∨ z = q ∨ ∃ v ∈ V, ∃ n : ℕ, z = (n+1) • v
  let bad := fun z => 0 ≤ c z ∧ c z ≤ c q ∧ (∀ v ∈ V, 0 ≤ h v z) ∧ ¬good z
  have step : ∀ z ∈ L, bad z → ∃ p ∈ digits V q,
      midpoint ℝ z p ∈ L ∧ bad (midpoint ℝ z p) := by
    rintro z lz ⟨cz,tz,wz,gz⟩
    obtain ⟨p,hp,lm⟩ := a.parity z lz
    have cp : 0 ≤ c p ∧ c p ≤ c q := by
      rcases hp with rfl|rfl|hp
      · exact ⟨by simp, by rw [map_zero]; exact a.cost.le⟩
      · exact ⟨a.cost.le,le_rfl⟩
      exact ⟨(a.level _ hp).1.le,(a.level _ hp).2.le⟩
    let y := midpoint ℝ z p
    have eq : y + y = z + p := by
      unfold y
      rw [← two_smul ℝ,midpoint_eq_smul_add,smul_smul,mul_invOf_self,one_smul]
    have eqc := congrArg c eq
    simp only [map_add] at eqc
    refine ⟨p,hp,lm,show bad y from ⟨by linarith,by linarith,?_,?_⟩⟩
    · intro v hv
      have eg := congrArg (h v) eq
      simp only [map_add] at eg
      linarith [wz v hv,a.nn hp hv]
    intro gy
    apply gz
    rcases gy with zero|top|⟨v,hv,n,m⟩
    · rw [zero,map_zero] at eqc
      left
      rcases hp with rfl|rfl|hp
      · simpa [zero] using eq.symm
      · linarith [a.cost]
      linarith [(a.level _ hp).1]
    · rw [top] at eqc
      right; left
      rcases hp with rfl|rfl|hp
      · rw [map_zero] at eqc; linarith [a.cost]
      · rw [top] at eq; exact (add_right_cancel eq).symm
      linarith [(a.level _ hp).2]
    right; right
    have eg := congrArg (h v) eq
    rw [m] at eg eq
    simp only [map_add,map_nsmul,(a.support _ hv).1,smul_zero] at eg
    have lo := wz v hv
    refine ⟨v,hv,?_⟩
    rcases hp with rfl|rfl|hp
    · refine ⟨n+1+n,?_⟩
      rw [add_zero] at eq
      rw [← eq,← add_smul,← Nat.add_assoc]
    · linarith [(a.support _ hv).2.1]
    have e : p = v := by
      by_contra ne
      linarith [(a.support _ hv).2.2 _ hp ne]
    refine ⟨n+n,?_⟩
    rw [e,← add_smul,show n+1+(n+1) = (n+n+1)+1 by omega,add_smul,one_smul] at eq
    exact (add_right_cancel eq).symm
  by_contra e
  obtain ⟨z,lz,⟨_,_,_,no⟩,hz⟩ := parity_descent (digits V q) ((a.finite.insert q).insert 0)
    bad step ⟨x,lx,cx,tx,wx,e⟩
  apply no
  rcases a.empty z lz hz with rfl|rfl|hz
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr ⟨z,hz,0,by simp⟩)

end Graviterra.FirstWin

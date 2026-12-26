module
public import TetraStereo.GameDegree

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

def linQ (A : I → J → ℚ) (y : J → ℝ) (i : I) : ℝ :=
  ∑ j, (A i j : ℝ) * y j

omit [Fintype I] in
theorem map_linQ (D : ℝ →ₗ[ℚ] ℝ) (A : I → J → ℚ) (y : J → ℝ) (i : I) :
    D (linQ A y i) = linQ A (fun j => D (y j)) i := by
  unfold linQ
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  simpa [Algebra.smul_def] using map_smul D (A i j) (y j)

theorem swap_linQ (x : I → ℝ) (A : I → J → ℚ) (y : J → ℝ) :
    (∑ i, x i * linQ A y i) = ∑ j, y j * linQ (fun j i => A i j) x j := by
  simp only [linQ, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- Degree obstruction, including singular pencils and signed vectors. -/
theorem pencil_degree (α : ℝ) (A Q : I → J → ℚ) (x : I → ℝ) (y : J → ℝ)
    (hr : ∀ i, linQ A y i = α * linQ Q y i)
    (hl : ∀ j, linQ (fun j i => A i j) x j = α * linQ (fun j i => Q i j) x j)
    (hne : (∑ i, x i * linQ Q y i) ≠ 0)
    (U : Submodule ℚ ℝ) [FiniteDimensional ℚ U] (hu : ∀ i, linQ Q y i ∈ U) :
    IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ finrank ℚ U := by
  by_contra h
  obtain ⟨D,hD⟩ := finite_differentiation α U h
  let z := fun j => D (y j)
  have hs (i : I) : linQ Q y i = linQ A z i - α * linQ Q z i := by
    dsimp [z]
    rw [← map_linQ,← map_linQ,hr,hD _ (hu i)]
    ring
  apply hne
  simp only [hs,mul_sub, sum_sub_distrib, mul_left_comm (x _) α, ← mul_sum]
  rw [swap_linQ x A,swap_linQ x Q]
  simp only [hl,mul_left_comm (z _) α,← mul_sum,sub_self]

theorem span_count {K : Type} [Fintype K] (f : K → ℝ) :
    finrank ℚ (Submodule.span ℚ (Set.range f)) ≤ Fintype.card K := by
  apply (finrank_span_le_card (R := ℚ) _).trans
  rw [Set.toFinset_card]
  exact Fintype.card_range_le f

namespace Game
def A (G : Game I J) (i : I) (j : J) : ℚ := if G.loop i j then 0 else G.reward i j
def Q (G : Game I J) (i : I) (j : J) : ℚ := if G.loop i j then 0 else 1

omit [Fintype I] [Fintype J] in
theorem gap_lin (G : Game I J) (i : I) (j : J) (α : ℝ) :
    G.gap α i j = (G.A i j : ℝ) - α * G.Q i j := by
  unfold gap A Q
  split <;> simp

theorem equalizers_degree [Nonempty I] (G : Game I J) {α : ℝ} (H : G.Equalizers α) :
    IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ Fintype.card I ∧
    (minpoly ℚ α).natDegree ≤ Fintype.card J := by
  obtain ⟨x,y,hx,hy⟩ := H
  have hr (i : I) : linQ G.A y i = α * linQ G.Q y i := by
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hy.2.2 i]
    exact sum_congr rfl fun j _ => by rw [gap_lin]; ring
  have hl (j : J) : linQ (fun j i => G.A i j) x j = α * linQ (fun j i => G.Q i j) x j := by
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hx.2.2 j]
    exact sum_congr rfl fun i _ => by rw [gap_lin]; ring
  have he : 0 < ∑ i, x i * linQ G.Q y i := by
    refine sum_pos (fun i _ => mul_pos (hx.1 i) ?_) univ_nonempty
    obtain ⟨j,hj⟩ := hy.2.1 i
    refine sum_pos' (fun j _ => ?_) ⟨j,mem_univ _,?_⟩
    · simp only [Q]; split <;> simp [(hy.1 _).le]
    · simp [Q,hj,hy.1]
  have hd := pencil_degree α G.A G.Q x y hr hl he.ne'
  let := Module.Finite.span_of_finite ℚ (Set.finite_range (linQ G.Q y))
  let := Module.Finite.span_of_finite ℚ (Set.finite_range y)
  have hu := hd (Submodule.span ℚ (Set.range (linQ G.Q y)))
    (fun i => Submodule.subset_span (Set.mem_range_self i))
  have hv := hd (Submodule.span ℚ (Set.range y)) (fun i => by
    unfold linQ
    refine Submodule.sum_mem _ fun j _ => ?_
    simpa [Algebra.smul_def] using
      (Submodule.span ℚ (Set.range y)).smul_mem (G.Q i j)
        (Submodule.subset_span (Set.mem_range_self j)))
  exact ⟨hu.1,hu.2.trans (span_count _),hv.2.trans (span_count _)⟩
end Game

/-- Algebraicity is exactly existence of a deterministic game with two
positive equalizers and no row or column avoiding absorption. -/
theorem deterministic_iff (α : ℝ) : IsAlgebraic ℚ α ↔
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (G : Game I I),
      G.Equalizers α ∧ G.Forces α := by
  constructor
  · intro h
    obtain ⟨d,_,hd,B,hB⟩ := algebraic_deterministic α h
    let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    exact ⟨Fin d × Bool, inferInstance,inferInstance,doubled B,hB⟩
  · rintro ⟨I,f,hI,G,h,_⟩
    exact (Game.equalizers_degree G h).1

end Graviterra.Absorption


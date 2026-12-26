module
public import TetraStereo.AsymptoticStability
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}


theorem tune {K D g : ℝ} (hc : 0 < c) (hd : 0 < D) (hk : 0 < K) (hg : 0 < g) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 3*(D*ρ) < c ∧
      (K*(2*(D*ρ))) ≤ 1 ∧ K*(2*(D*ρ))*(2*c+1) < g := by
  have p : 0 < min (1:ℝ) (min (c/(3*D)) (min (1/(K*(2*D))) (g/(K*(2*D)*(2*c+1))))) :=
    lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨ρ,hρ,h⟩ := exists_between p
  simp only [lt_min_iff] at h
  obtain ⟨le,u,v,w⟩ := h
  exact ⟨ρ,hρ,le.le,by linarith [(lt_div_iff₀ (by positivity)).mp u],
    by linarith [(lt_div_iff₀ (by positivity)).mp v],by linarith [(lt_div_iff₀ (by positivity)).mp w]⟩

theorem different {a b u : ℝ} (hd : 0 < δ) (hp : 0 < η) (hu : η ≤ 1)
    (tiny : 3*u < c) (first : |δ*a-c| ≤ u*η) (second : |δ/(1+η)*b-c| ≤ u*η) :
    0 < b-a ∧ δ*(b-a) ≤ (2*c)*η := by
  have g : |δ*b-(1+η)*c| ≤ 2*(u*η) := by
    rw [show δ*b-(1+η)*c = (1+η)*(δ/(1+η)*b-c) by field_simp,abs_mul,
      abs_of_pos (show 0 < 1+η by positivity)]
    exact mul_le_mul (by linarith) second (abs_nonneg _) (by norm_num)
  obtain ⟨l,h⟩ := abs_le.mp first
  obtain ⟨l',h'⟩ := abs_le.mp g
  have q := mul_lt_mul_of_pos_right tiny hp
  exact ⟨pos_of_mul_pos_right (show 0 < δ*(b-a) by linarith) hd.le, by linarith⟩

omit [Fintype I] in
theorem obstruct_spacing {x : I → ℤ} {g a u : ℝ} (hd : 0 < d) (hp : 0 < η) (hu : η ≤ 1)
    (_gp : 0 < g) (_ap : 0 < a) (up : 0 < u) (su : u ≤ 1) (small : u*(a+1) < g)
    (bound : ∀ T : ℝ, 0 ≤ T → (∀ i, |(x i:ℝ)| ≤ T) → g ≤ (u*η)^d*T)
    {q : ℝ} (hq : 0 < q) (cost : η^(d+1)*q ≤ a*η)
    (near : ∀ i, |(x i:ℝ)| ≤ q+u*η) : False := by
  have qb : η^d*q ≤ a := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [mul_right_comm,← pow_succ]
    exact cost
  have ee : η^d*(u*η) ≤ 1 :=
    (mul_le_of_le_one_left (mul_pos up hp).le (pow_le_one₀ hp.le hu)).trans
      ((mul_le_of_le_one_left hp.le su).trans hu)
  have h := bound _ (by positivity) near
  rw [mul_pow,mul_assoc] at h
  have l : u^d ≤ u := by simpa using pow_le_pow_of_le_one up.le su hd
  have z := mul_le_mul l (show η^d*(q+u*η) ≤ a+1 by rw [mul_add];linarith)
    (by positivity) up.le
  exact small.not_ge (h.trans z)


end Graviterra.Cost

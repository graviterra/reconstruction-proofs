module
public import TetraStereo.InfiniteCompact
public import TetraStereo.DigitsTheorem
/-! # Graviterra · The exact minimizer of the real release budget

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth.Mixed
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {d m n : ℕ} {S : Finset I} {h : I → ℕ} {v : J → ℕ}

variable [Fintype I] [Fintype J] {r : ℝ} {x : J → ℕ} {y : J → ℝ}

variable {W : ℝ → ℕ} {c : ℝ}
variable (hw : Digits.RealPrice P N W)

include hw in
omit [Fintype I] in
theorem optimum (hr : 0 ≤ r) : ∃ x : J → ℕ, wins P N r x ∧ ∑ j, x j = W r := by
  obtain ⟨x,hx,he⟩ := (hw r hr (W r)).mpr le_rfl
  exact ⟨x,fun i => he i (Set.mem_univ _),hx.antisymm ((hw _ hr _).mp ⟨x,le_rfl,he⟩)⟩

include hw in
omit [Fintype I] in
theorem cheapest (hr : 0 ≤ r) (h : wins P N r x) : W r ≤ ∑ j, x j :=
  (hw _ hr _).mp ⟨x,le_rfl,fun i _ => h i⟩

theorem fee_norm (g : Graded P N univ p h v) [Nonempty I] (hr : 0 < r) (x : J → ℕ) :
    charge v p.length r⁻¹ (scaled v r x) = (∑ j, (x j:ℝ))/r^(p.length-1) := by
  have hn : 0 < p.length := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (g.pos i (mem_univ _)).trans_le (g.high i (mem_univ _))
  rw [fee g hr,show r^p.length = r^(p.length-1)*r by rw [←pow_succ,Nat.sub_add_cancel hn]]
  field_simp

end Graviterra.Capped.Depth.Mixed

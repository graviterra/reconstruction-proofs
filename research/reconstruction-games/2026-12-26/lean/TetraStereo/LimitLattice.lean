module
public import TetraStereo.LimitTransference
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! Graviterra · A finite-dimensional transference bound by projection. -/
@[expose] public noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace Graviterra.Transfer
variable {I J : Type} [Fintype I] [Fintype J]

abbrev V (I J : Type) := EuclideanSpace ℝ (I ⊕ J)
abbrev Args (I J : Type) := (I → ℤ) × (J → ℤ)

def discrepancy (Q : I → J → ℝ) (u : I → ℤ) (v : J → ℤ) (j : J) :=
  (∑ i, u i * Q i j) - v j

def box (Q : I → J → ℝ) (ε X : ℝ) : Args I J →+ V I J :=
  AddMonoidHom.mk' (fun w => WithLp.toLp 2
    (Sum.elim (fun i => ε * (w.1 i:ℝ)) (fun j => X * discrepancy Q w.1 w.2 j))) (by
      intro w z
      ext k
      cases k <;> simp [discrepancy,add_mul,mul_add,sum_add_distrib]; ring)

def evaluate (J : Type) (b : I → ℝ) : Args I J →+ ℝ :=
  AddMonoidHom.mk' (fun w => ∑ i, w.1 i * b i) (by intro w z;simp [add_mul,sum_add_distrib])

theorem coord (w : V I J) (k : I ⊕ J) : |w k| ≤ ‖w‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w k

private theorem smallint (n : ℤ) {x : ℝ} (hx : 0 < x) (hn : |x * n| < x) : n = 0 := by
  by_contra ne
  have h : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs ne
  rw [abs_mul,abs_of_pos hx] at hn
  exact hn.not_ge (le_mul_of_one_le_right hx.le h)

variable {ε X : ℝ} (Q : I → J → ℝ)
theorem discrete_box (he : 0 < ε) (hx : 0 < X) : separated (box Q ε X).range := by
  refine ⟨min ε X,lt_min he hx,?_⟩
  rintro _ ⟨⟨u,v⟩,rfl⟩ hn
  by_contra! h
  have hu : u = 0 := funext fun i => smallint (u i) he
    ((coord (box Q ε X (u,v)) (.inl i)).trans_lt (lt_min_iff.mp h).1)
  subst u
  have hv : v = 0 := by
    ext j
    apply smallint (v j) hx
    have ht : |X * discrepancy Q 0 v j| < X :=
      (coord (box Q ε X (0,v)) (.inr j)).trans_lt (lt_min_iff.mp h).2
    simpa [discrepancy] using ht
  subst v
  exact hn (map_zero _)

theorem product_box (w : V I J) (u : I → ℤ) (v : J → ℤ) :
    ⟪w,box Q ε X (u,v)⟫ =
      (∑ i, ε * (u i:ℝ) * w (.inl i)) +
      ∑ j, X * discrepancy Q u v j * w (.inr j) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_sum_type,box]

def radius (I J : Type) [Fintype I] [Fintype J] : ℝ := 9^finrank ℝ (V I J)

theorem radius_pos : 0 < radius I J := by unfold radius;positivity

/-- A sufficient finite-window compatibility condition. Exact resonances
in the box must have integral pairing with b. -/
def compatible (Q : I → J → ℝ) (ε X : ℝ) (b : I → ℝ) :=
  ∀ (u : I → ℤ) (v : J → ℤ),
    (∀ i, |ε * u i| < radius I J) → (∀ j, |X * discrepancy Q u v j| < radius I J) →
    ∃ n : ℤ, (∑ i, u i * b i) = n

theorem box_certificate (he : 0 < ε) (hx : 0 < X) (b : I → ℝ)
    (hc : compatible Q ε X b) :
    ∃ w : V I J, ‖w‖ ≤ 1 ∧ ∀ (u : I → ℤ) (v : J → ℤ),
      ∃ z : ℤ, (∑ i, u i * b i) - ⟪w,box Q ε X (u,v)⟫ = z := by
  have hp := radius_pos (I := I) (J := J)
  have hc' : certificate (box Q ε X) (evaluate J b) (radius I J)⁻¹ := by
    rintro ⟨u,v⟩
    by_cases h : ‖box Q ε X (u,v)‖ < radius I J
    · obtain ⟨n,hn⟩ := hc u v (fun i => (coord _ (.inl i)).trans_lt h)
        (fun j => (coord _ (.inr j)).trans_lt h)
      exact ⟨n,by rw [show evaluate J b (u,v) = (n:ℝ) from hn,sub_self,abs_zero];positivity⟩
    · refine ⟨_, (abs_sub_round _).trans ?_⟩
      have ht := mul_le_mul_of_nonneg_left (le_of_not_gt h) (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel₀ hp.ne'] at ht
      exact le_trans (by norm_num) ht
  obtain ⟨w,_,hw,hs⟩ := transfer _ _ (inv_nonneg.mpr hp.le) (discrete_box Q he hx) hc'
    ⊤ (fun _ => Submodule.mem_top)
  rw [finrank_top] at hw
  exact ⟨w,hw.trans (mul_inv_cancel₀ hp.ne').le,fun u v => hs (u,v)⟩
end Graviterra.Transfer


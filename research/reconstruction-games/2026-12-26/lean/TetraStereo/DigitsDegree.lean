module
public import TetraStereo.DigitsPolynomial
public import Mathlib.Topology.Algebra.Order.Polynomial
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset Polynomial Topology
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
open Depth
variable {I J : Type} [Fintype I] [Fintype J] {P N : J → Set I} {p : List ℕ}
variable {b r : ℕ} {f : ℕ → Polynomial ℚ}


theorem step_inf (hb : 0 < b) (r : ℕ) :
    Tendsto (fun n : ℕ => n*b+r) atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_right n hb).trans (Nat.le_add_right _ _)) tendsto_id

omit [Fintype I] in
theorem Quasi.line (h : Quasi P N b f) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ y, Exact P N (n*b+r) y ∧
      (f (r%b)).eval ((n*b+r:ℕ):ℚ) = (y:ℚ) := by
  filter_upwards [(step_inf h.1 r).eventually h.2] with n hn
  have e : (n*b+r)%b = r%b := by rw [mul_comm n,Nat.mul_add_mod]
  simpa only [e] using hn

theorem necessary {F G : Polynomial ℚ} {v : ℕ → ℚ} (hv : Tendsto v atTop atTop)
    (C : ℚ) (h : ∀ᶠ n in atTop, 0 < G.eval (v n) ∧ G.eval (v n) ≤ C*F.eval (v n)) :
    G.degree ≤ F.degree := by
  by_contra! hf
  have ht := ((div_tendsto_atTop_zero_of_degree_lt hf).comp hv).const_mul C
  have hn : (1:ℚ) ≤ C*0 := by
    apply ge_of_tendsto ht
    filter_upwards [h] with n e
    rw [Function.comp_apply,← mul_div_assoc,le_div_iff₀ e.1,one_mul]
    exact e.2
  norm_num at hn

theorem order [Nonempty I] (h : Profile P N univ p) (dis : ∀ j, Disjoint (P j) (N j))
    (q : Quasi P N b f) (hr : r < b) :
    (f r).degree = ↑(p.length-1) := by
  let d := p.length-1
  let m := Fintype.card I
  let v (n : ℕ) : ℚ := ((n*b+r:ℕ):ℚ)
  let G := (X:Polynomial ℚ)^d
  have hv : Tendsto v atTop atTop := tendsto_natCast_atTop_atTop.comp (step_inf q.1 r)
  have hl := q.line r
  rw [Nat.mod_eq_of_lt hr] at hl
  have bounds : ∀ᶠ n : ℕ in atTop,
      0 < G.eval (v n) ∧ G.eval (v n) ≤ (m^d:ℕ)*(f r).eval (v n) ∧
      0 < (f r).eval (v n) ∧ (f r).eval (v n) ≤
        ((m+1)^p.length*2^d:ℕ)*G.eval (v n) := by
    filter_upwards [hl,(step_inf q.1 r).eventually (eventually_gt_atTop 0)] with n hn hp
    obtain ⟨y,hy,e⟩ := hn
    have h₁ : (n*b+r)^d ≤ m^d*y :=
      (Nat.pow_le_pow_left (Nat.le_succ _) d).trans ((exponent h dis _).1 _ ((hy _).mpr le_rfl))
    have h₂ : y ≤ (m+1)^p.length*2^d*(n*b+r)^d := by
      rw [mul_assoc,←mul_pow]
      exact ((hy _).mp (exponent h dis _).2).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
    have h₃ : 0 < y := Nat.pos_of_ne_zero fun eq => by
      rw [eq,mul_zero] at h₁
      exact (pow_pos hp d).not_ge h₁
    simp only [G,v,eval_pow,eval_X,e]
    exact ⟨by positivity,by exact_mod_cast h₁,by positivity,by exact_mod_cast h₂⟩
  have eq := le_antisymm
    (necessary (F:=G) (G:=f r) hv (↑((m+1)^p.length*2^d:ℕ)) (bounds.mono fun n e => e.2.2))
    (necessary (F:=f r) (G:=G) hv (↑(m^d:ℕ)) (bounds.mono fun n e => ⟨e.1,e.2.1⟩))
  simpa [G,d] using eq

end Graviterra.Capped.Digits

module
public import TetraStereo.SpectralIrreducible
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-! # Graviterra. The two reciprocal radii and their algebraic degrees -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Polynomial
open scoped IntermediateField

def mass (t : ℝ) (l : ℕ) : ℝ := t * geom (-t) l
def balance (n l : ℕ) (t : ℝ) := 1 - n*t - t*mass t l

@[simp] theorem mass_zero (t : ℝ) : mass t 0 = 0 := by simp [mass,geom]
theorem mass_step (t : ℝ) (l : ℕ) : mass t (l+1) = t*(1-mass t l) := by
  simp only [mass, geom]
  ring

theorem mass_bounds {t : ℝ} (ht : 0 < t) (hu : t < 1) (l : ℕ) :
    0 ≤ mass t l ∧ mass t l ≤ t := by
  induction l with
  | zero => simpa using ht.le
  | succ l ih =>
    rw [mass_step]
    exact ⟨mul_nonneg ht.le (sub_nonneg.mpr (ih.2.trans hu.le)),
      mul_le_of_le_one_right ht.le (by linarith [ih.1])⟩

theorem mass_strict {t : ℝ} (ht : 0 < t) (hu : t < 1) {l : ℕ} (hl : 2 ≤ l) :
    t-t^2 ≤ mass t l ∧ mass t l < t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm, mass_step]
  have h1 : mass t (k+1) ≤ t := (mass_bounds ht hu _).2
  have h2 : 0 < mass t (k+1) := by
    rw [mass_step]
    exact mul_pos ht (sub_pos.mpr ((mass_bounds ht hu k).2.trans_lt hu))
  constructor <;> nlinarith

theorem mass_alt (t : ℝ) (l : ℕ) :
    (1+t) * mass t l = t*(1-(-t)^l) := by
  unfold mass
  linear_combination t * geom_mul (-t) l

theorem mass_sum (t : ℝ) (l : ℕ) :
    (∑ i ∈ Finset.range l, mass t (i+1)) = t*triangle (-t) l := by
  induction l with
  | zero => simp [triangle]
  | succ l ih => rw [Finset.sum_range_succ, ih, triangle, mul_add, mass]

theorem balance_path (n : ℕ) (t : ℝ) :
    balance n (n+1) t = (1+t)*(1+(-t)*triangle (-t) (n+1)) := by
  unfold balance mass
  have h := triangle_mul (-t) (n+1)
  rw [Nat.cast_succ] at h
  linear_combination t * h

theorem balance_loop (n : ℕ) (t : ℝ) :
    balance n n t = (1-(-t))*(1+(-t)*triangle (-t) n)+(-t) := by
  rw [loop_expand, balance, mass]
  ring

theorem radius_degree {p : ℤ[X]} (hi : Irreducible (p.map (Int.castRingHom ℚ)))
    {t : ℝ} (ha : (p.map (Int.castRingHom ℝ)).eval (-t) = 0) :
    (minpoly ℚ t).natDegree = p.natDegree ∧ (minpoly ℚ t⁻¹).natDegree = p.natDegree := by
  let q := p.map (Int.castRingHom ℚ)
  have he : aeval (-t) q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, show q = _ from rfl, Polynomial.map_map]
    have h : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      Subsingleton.elim _ _
    rwa [h]
  have hnt := (show IsAlgebraic ℚ (-t) from ⟨q, hi.ne_zero, he⟩).isIntegral
  have ht := IsIntegral.neg hnt
  rw [neg_neg] at ht
  have hinv : IsIntegral ℚ t⁻¹ := (IsAlgebraic.inv_iff.mpr ht.isAlgebraic).isIntegral
  have hq : (minpoly ℚ (-t)).natDegree = p.natDegree := by
    have hc : q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)
    rw [← minpoly.eq_of_irreducible hi he, natDegree_mul hi.ne_zero (C_ne_zero.mpr hc),
      natDegree_C, add_zero]
    exact natDegree_map_eq_of_injective Int.cast_injective p
  have h1 : ℚ⟮-t⟯ = ℚ⟮t⟯ := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ t)
    · simpa using neg_mem (IntermediateField.mem_adjoin_simple_self ℚ (-t))
  have h2 : ℚ⟮t⁻¹⟯ = ℚ⟮t⟯ := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact inv_mem (IntermediateField.mem_adjoin_simple_self ℚ t)
    · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℚ t⁻¹)
  rw [← IntermediateField.adjoin.finrank hnt, h1] at hq
  rw [← IntermediateField.adjoin.finrank ht, ← IntermediateField.adjoin.finrank hinv, h2]
  exact ⟨hq,hq⟩

def Size (n l : ℕ) : Prop := 2 ≤ n ∧ (l = n+1 ∨ l = n)

theorem endpoint_degree {n l : ℕ} (hs : Size n l) {t : ℝ} (ht : 0 < t)
    (he : balance n l t = 0) :
    (minpoly ℚ t).natDegree = n+1 ∧ (minpoly ℚ t⁻¹).natDegree = n+1 := by
  obtain ⟨hn,rfl|rfl⟩ := hs
  · rw [balance_path] at he
    have ha := (mul_eq_zero.mp he).resolve_left (by linarith)
    have eq := radius_degree (path_irr_rat (by omega : 3 ≤ n+1)) (t:=t)
      (by rw [path_eval]; exact ha)
    rwa [path_degree _ (by omega)] at eq
  · rw [balance_loop] at he
    have eq := radius_degree (loop_irr_rat hn) (t:=t) (by rw [loop_eval]; exact he)
    rwa [loop_degree _ (by omega)] at eq

theorem endpoint_complex_unique {n l : ℕ} (hs : Size n l) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (he : 1 - n*(-z) - (-z)*((-z)*geom z l) = 0)
    (hf : 1 - n*(-w) - (-w)*((-w)*geom w l) = 0)
    (hne : z ≠ 1) (hne' : w ≠ 1) : z = w := by
  obtain ⟨hn,rfl|rfl⟩ := hs
  · have hroot : ∀ u : ℂ, 1 - n*(-u) - (-u)*((-u)*geom u (n+1)) = 0 → u ≠ 1 →
        (complexify (path (n+1))).eval u = 0 ∧ lacuna (n+1) (n+2) u = 0 := by
      intro u hu hnu
      have e := triangle_mul u (n+1)
      rw [Nat.cast_succ] at e
      have ha : 1 + u * triangle u (n+1) = 0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr hnu.symm)
        linear_combination hu + u * e
      refine ⟨by rw [complexify, path_eval,ha], ?_⟩
      simpa [ha, lacuna] using (path_identity u (n+1)).symm
    obtain ⟨h1,h2⟩ := hroot z he hne
    obtain ⟨h3,h4⟩ := hroot w hf hne'
    exact lacuna_unique (by omega) (by omega) hz hw (path_left (by omega) hz h1)
      (path_left (by omega) hw h3) h2 h4
  · have hroot : ∀ u : ℂ, 1 - l*(-u) - (-u)*((-u)*geom u l) = 0 →
        (complexify (loop l)).eval u = 0 ∧ lacuna (l+1) (l+1) u = 0 := by
      intro u hu
      have ha : (1-u)*(1+u*triangle u l)+u = 0 := by
        rw [loop_expand]; linear_combination hu
      refine ⟨by rw [complexify,loop_eval,ha], ?_⟩
      simpa [ha,lacuna] using (loop_identity u l).symm
    obtain ⟨h1,h2⟩ := hroot z he
    obtain ⟨h3,h4⟩ := hroot w hf
    exact lacuna_unique (by omega) (by omega) hz hw (loop_left (by omega) hz h1)
      (loop_left (by omega) hw h3) h2 h4


structure Endpoint (n l : ℕ) (t : ℝ) : Prop where
  size : Size n l
  pos : 0 < t
  small : t < 1
  below : n*t < 1
  above : 1 < ((n:ℝ)+1)*t
  eq : balance n l t = 0

theorem continuous_balance (n l : ℕ) : Continuous (balance n l) := by
  have hg : Continuous fun t : ℝ => geom (-t) l := by
    induction l with
    | zero => simp only [geom]; exact continuous_const
    | succ l ih =>
      simp only [geom]
      exact continuous_const.add (continuous_id.neg.mul ih)
  exact (continuous_const.sub (continuous_const.mul continuous_id)).sub
      (continuous_id.mul (continuous_id.mul hg))

theorem endpoint_exists {n l : ℕ} (hs : Size n l) : ∃ t, Endpoint n l t := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast hs.1
  have hl : 2 ≤ l := by unfold Size at hs; omega
  have hn' : (0:ℝ) < n := by linarith
  have ha : 0 < 1/((n:ℝ)+1) := by positivity
  have hb : 1/(n:ℝ) < 1 := (div_lt_one hn').mpr (by linarith)
  have hab : 1/((n:ℝ)+1) < 1/n := one_div_lt_one_div_of_lt hn' (by linarith)
  have hp : 0 < balance n l (1/(n+1)) := by
    have ha' := (mass_strict ha (hab.trans hb) hl).2.trans (hab.trans hb)
    unfold balance
    have h := mul_lt_mul_of_pos_left ha' ha
    have h1 : ((n:ℝ)+1)*(1/(n+1)) = 1 := by field_simp
    linarith
  have hq : balance n l (1/n) < 0 := by
    unfold balance
    have hh := (mass_strict (ha.trans hab) hb hl).1
    have hpos : 0 < mass (1/n) l := by nlinarith [ha.trans hab]
    rw [mul_one_div_cancel (by linarith : (n:ℝ) ≠ 0), sub_self]
    exact sub_neg.mpr (mul_pos (ha.trans hab) hpos)
  obtain ⟨t,⟨h1,h2⟩,he⟩ := intermediate_value_Ioo' hab.le
    (continuous_balance n l).continuousOn (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨hq,hp⟩)
  refine ⟨t,hs,ha.trans h1,h2.trans hb,?_,?_,he⟩
  · rw [mul_comm]; exact (lt_div_iff₀ hn').mp h2
  · rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp h1

theorem same_root {n l : ℕ} (hs : Size n l) {t s : ℝ}
    (ht : 0 < t) (hu : t < 1) (he : balance n l t = 0)
    (ht' : 0 < s) (hu' : s < 1) (he' : balance n l s = 0) : t = s := by
  have conv (v : ℝ) (hv : balance n l v = 0) :
      1 - n*(-(-(v:ℂ))) - (-(-(v:ℂ)))*((-(-(v:ℂ)))*geom (-(v:ℂ)) l) = 0 := by
    have hg := geom_map Complex.ofRealHom (-v) l
    simp at hg
    have h := congrArg Complex.ofReal hv
    simp [balance, mass, hg] at h
    simpa using h
  have eq := endpoint_complex_unique hs (z := -(t:ℂ)) (w := -(s:ℂ))
    (by simpa [abs_of_pos ht] using hu.le) (by simpa [abs_of_pos ht'] using hu'.le)
    (conv t he) (conv s he')
    (by intro h; have H := congrArg Complex.re h; simp at H; linarith)
    (by intro h; have H := congrArg Complex.re h; simp at H; linarith)
  simpa using eq

theorem balance_pos {n l : ℕ} {t s : ℝ} (h : Endpoint n l t)
    (hs : 0 < s) (hst : s < t) : 0 < balance n l s := by
  have h0 : 0 < balance n l 0 := by simp [balance]
  have hu := hst.trans h.small
  by_contra! hneg
  obtain he | he := hneg.eq_or_lt
  · exact hst.ne (same_root h.size hs hu he h.pos h.small h.eq)
  obtain ⟨y,⟨hy,hys⟩,hey⟩ := intermediate_value_Ioo' hs.le
    (continuous_balance n l).continuousOn (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨he,h0⟩)
  exact (hys.trans hst).ne (same_root h.size hy (hys.trans hu) hey h.pos h.small h.eq)

theorem balance_difference {n : ℕ} {t : ℝ} (h : balance n (n+1) t = 0) :
    balance n n t = -(t*(-t)^(n+1)) := by
  unfold balance at h ⊢
  rw [mass_step] at h
  rw [pow_succ]
  linear_combination h - t*mass_alt t n

theorem parity {n : ℕ} {t s : ℝ}
    (h : Endpoint n (n+1) t) (g : Endpoint n n s) :
    (Even (n+1) → s < t) ∧ (Odd (n+1) → t < s) := by
  have hp := h.pos
  have hq := g.pos
  have hd := balance_difference h.eq
  constructor
  · intro he
    rw [he.neg_pow] at hd
    have hneg : balance n n t < 0 := by
      by_contra! hnon
      linarith [show 0 < t*t^(n+1) by positivity]
    by_contra! hle
    obtain hc|hc := hle.eq_or_lt
    · rw [hc,g.eq] at hneg; linarith
    · exact (balance_pos g hp hc).not_ge hneg.le
  · intro ho
    have hf : balance n (n+1) s = s*(-s)^(n+1) := by
      have he := g.eq
      unfold balance at he ⊢
      rw [mass_step]
      have hh := mass_alt s n
      rw [pow_succ]
      linear_combination he + s*hh
    rw [ho.neg_pow] at hf
    have hneg : balance n (n+1) s < 0 := by
      by_contra! hnon
      linarith [show 0 < s*s^(n+1) by positivity]
    by_contra! hle
    obtain hc|hc := hle.eq_or_lt
    · rw [hc,h.eq] at hneg; linarith
    · exact (balance_pos h hq hc).not_ge hneg.le

end Graviterra.Spectral

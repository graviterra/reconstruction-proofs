module
public import TetraStereo.SpectralDisk
public import Mathlib.Tactic.ComputeDegree

/-! # Graviterra. Full degree in the two erasure patterns -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Polynomial

private theorem prod_gt_one (s : Multiset ℂ) (hs : s ≠ 0)
    (h : ∀ z ∈ s, 1 < ‖z‖) : 1 < ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have hz := h z (Multiset.mem_cons_self _ _)
    have hs' : 1 ≤ ‖s.prod‖ := by
      by_cases he : s = 0
      · simp [he]
      · exact (ih he (fun y hy => h y (Multiset.mem_cons_of_mem hy))).le
    exact hz.trans_le (le_mul_of_one_le_right (norm_nonneg _) hs')

abbrev complexify (p : ℤ[X]) : ℂ[X] := p.map (Int.castRingHom ℂ)

theorem small_root {p : ℤ[X]} (hp : ¬ IsUnit p) (h0 : IsUnit (p.coeff 0)) :
    ∃ z : ℂ, (complexify p).eval z = 0 ∧ ‖z‖ ≤ 1 := by
  have hn : p ≠ 0 := by intro h; simp [h] at h0
  have hd : p.natDegree ≠ 0 := by
    intro he
    apply hp
    rw [eq_C_of_natDegree_eq_zero he]
    exact h0.map C
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hd' : (complexify p).natDegree ≠ 0 := by
    rwa [complexify, natDegree_map_eq_of_injective hi]
  have hne : complexify p ≠ 0 := by intro h; simp [h] at hd'
  have hh : (complexify p).roots ≠ 0 := by
    intro he
    apply hd'
    rw [(IsAlgClosed.splits _).natDegree_eq_card_roots, he, Multiset.card_zero]
  have hz : ‖(complexify p).coeff 0‖ = 1 := by
    rw [complexify, coeff_map]
    rcases Int.isUnit_eq_one_or h0 with he|he <;> simp [he]
  have hlead : 1 ≤ ‖(complexify p).leadingCoeff‖ := by
    rw [complexify, leadingCoeff_map_of_injective hi, Int.coe_castRingHom, Complex.norm_intCast]
    have h := leadingCoeff_ne_zero.mpr hn
    have ha : 1 ≤ |p.leadingCoeff| := by have := abs_pos.mpr h; omega
    exact_mod_cast ha
  by_contra! hw
  have hbig := prod_gt_one _ hh (fun z h => hw z ((mem_roots hne).mp h))
  rw [(IsAlgClosed.splits _).coeff_zero_eq_leadingCoeff_mul_prod_roots, norm_mul, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul] at hz
  exact (ne_of_gt (hbig.trans_le (le_mul_of_one_le_left (norm_nonneg _) hlead))) hz

def sparse (m n : ℕ) : ℤ[X] := 1 + ((m:ℤ[X])-2)*X - (m:ℤ[X])*X^2 + X^(n+1)

theorem sparse_eval (m n : ℕ) (z : ℂ) :
    (complexify (sparse m n)).eval z = lacuna m n z := by
  simp [complexify, sparse, lacuna]

theorem sparse_deriv (m n : ℕ) (z : ℂ) :
    (derivative (complexify (sparse m n))).eval z =
      ((m:ℂ)-2) - m*(2*z) + ((n:ℂ)+1)*z^n := by
  simp [complexify, sparse, derivative_mul]
  ring_nf
  simp

theorem irreducible_test {p : ℤ[X]} {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (h0 : p.coeff 0 = 1) (hd : p.natDegree ≠ 0) (ht : p ∣ sparse m n)
    (hr : ∀ z : ℂ, (complexify p).eval z = 0 → ‖z‖ ≤ 1 → z.re < 0) :
    Irreducible p := by
  refine ⟨fun hu => hd (natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b hab
  by_contra! hf
  have hc : IsUnit (a.coeff 0 * b.coeff 0) := by
    rw [← mul_coeff_zero, ← hab, h0]; exact isUnit_one
  obtain ⟨z,hz,hz'⟩ := small_root hf.1 (IsUnit.mul_iff.mp hc).1
  obtain ⟨w,hw,hw'⟩ := small_root hf.2 (IsUnit.mul_iff.mp hc).2
  obtain ⟨q,hq⟩ := ht
  have hpz : (complexify p).eval z = 0 := by
    rw [hab, complexify, Polynomial.map_mul, eval_mul, hz, zero_mul]
  have hpw : (complexify p).eval w = 0 := by
    rw [hab, complexify, Polynomial.map_mul, eval_mul, hw, mul_zero]
  have he : lacuna m n z = 0 := by
    rw [← sparse_eval, hq, complexify, Polynomial.map_mul, eval_mul, hpz, zero_mul]
  have he' : lacuna m n w = 0 := by
    rw [← sparse_eval, hq, complexify, Polynomial.map_mul, eval_mul, hpw, zero_mul]
  have heq := lacuna_unique hm hn hz' hw' (hr z hpz hz') (hr w hpw hw') he he'
  subst w
  apply lacuna_simple hm hn hz' (hr z hpz hz') he
  rw [← sparse_deriv, hq, hab, complexify, Polynomial.map_mul, Polynomial.map_mul]
  simp only [derivative_mul, eval_add, eval_mul, hz, hw, mul_zero, zero_mul, add_zero]

def path (m : ℕ) : ℤ[X] := 1 + X*triangle X m
def loop (m : ℕ) : ℤ[X] := (1-X)*path m + X

theorem geom_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (n : ℕ) :
    f (geom x n) = geom (f x) n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom, map_add, map_one, map_mul, ih, geom]

theorem triangle_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (n : ℕ) :
    f (triangle x n) = triangle (f x) n := by
  induction n with
  | zero => simp [triangle]
  | succ n ih => rw [triangle, map_add, ih, geom_map, triangle]

theorem path_eval {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    ((path m).map (Int.castRingHom R)).eval x = 1+x*triangle x m := by
  have h := triangle_map ((evalRingHom x).comp (mapRingHom (Int.castRingHom R))) X m
  simp at h
  simp [path, h]

theorem loop_eval {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    ((loop m).map (Int.castRingHom R)).eval x = (1-x)*(1+x*triangle x m)+x := by
  rw [loop, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, path_eval]
  simp

theorem path_degree (m : ℕ) (hm : 1 ≤ m) : (path m).natDegree = m := by
  have h : (1-X)^2 * path m = sparse m (m+1) := path_identity X m
  have h0 : (path m).coeff 0 = 1 := by simp [path]
  have hn : path m ≠ 0 := by intro he; simp [he] at h0
  have hg : (1 - X : ℤ[X]).natDegree = 1 := by compute_degree!
  have hs : (sparse m (m+1)).natDegree = m+2 := by
    unfold sparse
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    have hle : (1 + ((m:ℤ[X])-2)*X - (m:ℤ[X])*X^2).natDegree ≤ 2 := by compute_degree!
    omega
  have ha : (1-X : ℤ[X]) ≠ 0 := by intro he; simp [he] at hg
  rw [← h, natDegree_mul (pow_ne_zero _ ha) hn, natDegree_pow, hg] at hs
  omega

theorem loop_degree (m : ℕ) (hm : 1 ≤ m) : (loop m).natDegree = m + 1 := by
  have hg : (1 - X : ℤ[X]).natDegree = 1 := by compute_degree!
  have ha : (1-X : ℤ[X]) ≠ 0 := by intro he; simp [he] at hg
  have hn : path m ≠ 0 := by
    have h0 : (path m).coeff 0 = 1 := by simp [path]
    intro he; simp [he] at h0
  unfold loop
  have h := natDegree_mul ha hn
  rw [hg, path_degree m hm] at h
  rw [natDegree_add_eq_left_of_natDegree_lt, h, Nat.add_comm]
  rw [natDegree_X,h]
  omega


theorem negative_real {z u : ℂ} (he : 1 + z * u = 0) (hu : 0 < u.re) : z.re < 0 := by
  have hn : z ≠ 0 := by intro hn; simp [hn] at he
  have h : z⁻¹ = -u := by
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn]
    linear_combination he
  have hneg : (z⁻¹).re < 0 := by rw [h, Complex.neg_re]; linarith
  rw [Complex.inv_re] at hneg
  simpa using (div_lt_iff₀ (Complex.normSq_pos.mpr hn)).mp hneg

theorem path_left {z : ℂ} {m : ℕ} (hm : 3 ≤ m) (hz : ‖z‖ ≤ 1)
    (h : (complexify (path m)).eval z = 0) : z.re < 0 := by
  rw [complexify, path_eval] at h
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  exact negative_real h (by linarith [fejer z hz m, Complex.normSq_nonneg (geom z m)])

theorem geom_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (m : ℕ) : ‖geom z m‖ ≤ m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [geom, Nat.cast_succ]
    apply (norm_add_le _ _).trans
    rw [norm_one, norm_mul, add_comm]
    exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hz |>.trans ih) _

theorem loop_left {z : ℂ} {m : ℕ} (hm : 1 ≤ m) (hz : ‖z‖ ≤ 1)
    (h : (complexify (loop m)).eval z = 0) : z.re < 0 := by
  rw [complexify, loop_eval] at h
  have ho : z ≠ 1 := by intro ho; simp [ho] at h
  have hl : z.re < 1 := by
    by_contra! ha
    have hb : Complex.normSq (1-z) ≤ 0 := by
      rw [Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq z, one_mul,
        Complex.conj_re]
      nlinarith [norm_nonneg z]
    exact (not_lt_of_ge hb) (Complex.normSq_pos.mpr (sub_ne_zero.mpr ho.symm))
  rw [loop_expand] at h
  apply negative_real h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hmul := mul_le_of_le_one_left (norm_nonneg (geom z k)) hz
  rw [← norm_mul] at hmul
  have hb := (mul_le_of_le_one_left
    (norm_nonneg (z * geom z k)) hz).trans (hmul.trans (geom_bound hz k))
  rw [geom, mul_add, mul_one, Complex.sub_re, Complex.natCast_re, Nat.cast_succ,
    Complex.add_re]
  rw [← norm_mul] at hb
  have hh := (Complex.re_le_norm _).trans hb
  linarith

theorem path_irr {m : ℕ} (hm : 3 ≤ m) : Irreducible (path m) := by
  apply irreducible_test hm (by omega : 3 ≤ m+1)
  · simp [path]
  · rw [path_degree _ (by omega)]
    omega
  · exact ⟨(1-X)^2, by rw [mul_comm]; exact (path_identity X m).symm⟩
  · exact fun _ h hz => path_left hm hz h

theorem loop_irr {m : ℕ} (hm : 2 ≤ m) : Irreducible (loop m) := by
  apply irreducible_test (by omega : 3 ≤ m+1) (by omega : 3 ≤ m+1)
  · simp [loop, path, mul_coeff_zero]
  · rw [loop_degree _ (by omega)]
    omega
  · refine ⟨1-X, ?_⟩
    rw [mul_comm, sparse, Nat.cast_succ]
    exact (loop_identity X m).symm
  · exact fun _ h hz => loop_left (by omega) hz h

theorem primitive_of_one {p : ℤ[X]} (h : p.coeff 0 = 1) : p.IsPrimitive := by
  rintro r ⟨q,rfl⟩
  rw [mul_coeff_zero, coeff_C_zero] at h
  exact IsUnit.of_mul_eq_one _ h

theorem path_irr_rat {m : ℕ} (hm : 3 ≤ m) : Irreducible ((path m).map (Int.castRingHom ℚ)) := by
  have hp : (path m).IsPrimitive := primitive_of_one (by simp [path])
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp (path_irr hm)

theorem loop_irr_rat {m : ℕ} (hm : 2 ≤ m) : Irreducible ((loop m).map (Int.castRingHom ℚ)) := by
  have hp : (loop m).IsPrimitive := primitive_of_one (by simp [loop, path, mul_coeff_zero])
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp (loop_irr hm)

end Graviterra.Spectral

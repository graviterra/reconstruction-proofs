module
public import TetraStereo.SmallSource

@[expose] public section
/-! Graviterra · Uniform quantitative realization including quadratics. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


open Polynomial
variable {p : ℚ[X]} {h : ℕ}

def avg (n : ℕ) (p : ℚ[X]) : ℚ := trace (companion (coeffs n p)) / ↑(n+1:ℕ)

theorem from_polynomial (ha : Irrational α) (hn : 2 ≤ n)
    (hp : p.Monic) (hd : p.natDegree = n+1) (hs : p.Separable) (hr : aeval α p = 0)
    (hg : Grid B k (companion (coeffs n p)))
    (hm : (overC p).eval (avg n p : ℂ) ≠ 0) :
    ∃ D : Mat n ℚ, Grid B (k+54) D ∧ Rapid B D α := by
  obtain ⟨a,σ,hin,hα,heval,_,hconj⟩ := root_data α ha p hp hd hs hr
  have H : Spectrum B k (coeffs n p) a :=
    ⟨hg,hin,fun j => root_recurrence p hp hd (a j) (heval j)⟩
  refine H.realize hn hα (fun j he => hm ?_) σ hconj
  rw [avg,Rat.cast_div,Rat.cast_natCast,←he,heval]

theorem choose_pad (hp : p.Monic) (hd : p.natDegree = 2) :
    ∃ q : ℚ, (q = 0 ∨ q = 1) ∧ avg 2 (p*(X-C q)) ≠ q := by
  have hh : p.coeff 2 = 1 := by rw [← hd,hp.coeff_natDegree]
  have eq (q : ℚ) : avg 2 (p*(X-C q)) = (q-p.coeff 1)/3 := by
    have aux (c : Vec 2 ℚ) : trace (companion c) = c (Fin.last 2) := by
      rw [trace,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
      change companion c (0:Fin 2).castSucc (0:Fin 2).castSucc + (companion c (1:Fin 2).castSucc (1:Fin 2).castSucc + (companion c (Fin.last 2) (Fin.last 2) + 0)) = _
      rw [companion_step,companion_step]
      rw [show companion c (Fin.last 2) (Fin.last 2) = c (Fin.last 2) by
        simp only [companion,Matrix.of_apply,Fin.lastCases_last]]
      simp
    simp [avg,aux,Small.coeffs,mul_sub,coeff_mul_X,coeff_mul_C,hh]
  by_cases h1 : p.coeff 1 = 0
  · exact ⟨1,Or.inr rfl,by rw [eq,h1];norm_num⟩
  · exact ⟨0,Or.inl rfl,by rw [eq];simpa using h1⟩

theorem realize_minimum (ha : Irrational α) (halg : IsAlgebraic ℚ α)
    (hd : max 3 (minpoly ℚ α).natDegree = n+1) (H : Source (minpoly ℚ α) h)
    (hl : (2:ℝ)^h ≤ B.w 0) :
    ∃ D : Mat n ℚ, Grid B 55 D ∧ Rapid B D α := by
  let p := minpoly ℚ α
  have hi := halg.isIntegral
  have hp := minpoly.monic hi
  have hr := minpoly.irreducible hi
  have hn := (minpoly.two_le_natDegree_iff hi).mpr ha
  have hu (q : ℚ) : (overC p).eval (q:ℂ) ≠ 0 :=
    fun h => no_rat hp hr hn h q rfl
  by_cases hd2 : (minpoly ℚ α).natDegree = 2
  · obtain ⟨q,hq,hq'⟩ := choose_pad hp hd2
    have he : n = 2 := by omega
    subst n
    have hcop : IsCoprime p (X-C q) := by
      rcases hr.isCoprime_or_dvd (X-C q) with h|h
      · exact h
      · have ht := Polynomial.natDegree_le_of_dvd h (X_sub_C_ne_zero q)
        simp [hd2] at ht
    refine from_polynomial ha le_rfl (hp.mul (monic_X_sub_C q))
      (by rw [natDegree_mul hp.ne_zero (X_sub_C_ne_zero _),hd2,natDegree_X_sub_C])
      (hr.separable.mul separable_X_sub_C hcop) (by simp) (H.pad hl q hq) ?_
    rw [overC,Polynomial.map_mul,Polynomial.eval_mul]
    apply mul_ne_zero (hu _)
    simpa [sub_eq_zero] using hq'
  · exact from_polynomial ha (by omega) hp (by omega) hr.separable (minpoly.aeval ℚ α)
      ((H.grid hl).bump (show 0 ≤ 1 by omega)) (hu _)

end Graviterra.Absorption.Small

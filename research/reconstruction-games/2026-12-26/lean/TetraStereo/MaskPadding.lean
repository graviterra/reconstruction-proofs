module
public import TetraStereo.MaskSwitch

@[expose] public noncomputable section
/-! Graviterra · Padding any lower degree to four or more in MASKS §3. -/
open Matrix Polynomial
open scoped Classical ComplexConjugate
namespace Graviterra.Construction
variable {α : ℝ} {n : ℕ}

def Avoid (n : ℕ) (α : ℝ) (p : ℚ[X]) :=
  ∀ q : ℚ, (overC p).eval ((q:ℂ) - n*(α:ℂ)) ≠ 0

theorem Avoid.mul_linear {p : ℚ[X]} (hn : 2 ≤ n) (ha : Irrational α)
    (h : Avoid n α p) (c : ℚ) : Avoid n α (p*(X-C c)) := by
  intro q
  have ne : (q:ℂ) - n*(α:ℂ) - c ≠ 0 := by
    intro e
    have t := congrArg Complex.re e
    simp at t
    apply ha
    refine ⟨(q-c)/n,?_⟩
    push_cast
    rw [div_eq_iff (by positivity)]
    linarith
  rw [overC,Polynomial.map_mul,eval_mul]
  refine mul_ne_zero (h q) ?_
  simpa using ne

theorem pad_shift (ha : Irrational α) (halg : IsAlgebraic ℚ α)
    (hn : 2 ≤ n) (d : ℕ) (le : (minpoly ℚ α).natDegree ≤ d) :
    ∃ p : ℚ[X], p.Monic ∧ p.natDegree = d ∧ p.Separable ∧
      aeval α p = 0 ∧ Avoid n α p := by
  induction d,le using Nat.le_induction with
  | base =>
    exact ⟨minpoly ℚ α,minpoly.monic halg.isIntegral,rfl,
      (minpoly.irreducible halg.isIntegral).separable,minpoly.aeval _ _,
      fun q => affine_exclusion n hn q α ha halg⟩
  | succ d _ ih =>
    obtain ⟨p,mon,hd,sep,z,avoid⟩ := ih
    obtain ⟨q,nq⟩ := Infinite.exists_notMem_finset p.roots.toFinset
    have cp : IsCoprime p (X-C q) := by
      rcases (irreducible_X_sub_C q).isCoprime_or_dvd p with h|h
      · exact h.symm
      · exact False.elim (nq (Multiset.mem_toFinset.mpr
          ((mem_roots mon.ne_zero).mpr (dvd_iff_isRoot.mp h))))
    refine ⟨p*(X-C q),mon.mul (monic_X_sub_C q),?_,
      sep.mul separable_X_sub_C cp,?_,avoid.mul_linear hn ha q⟩
    · rw [natDegree_mul mon.ne_zero (X_sub_C_ne_zero q),hd,natDegree_X_sub_C]
    · simp [z]

theorem padded_trace {p : ℚ[X]} (hp : p.Monic) (hs : p.Separable)
    (hd : p.natDegree = n+1+1) (avoid : Avoid (n+1) α p)
    (a : Vec (n+1) ℂ) (hin : Function.Injective a) (ha₀ : a 0 = (α:ℂ))
    (he : ∀ i, (overC p).eval (a i) = 0)
    (i : Fin (n+1)) : a i.succ - (α:ℂ) ≠
      ((companion (shiftCoeffs (fun j : Fin (n+1) => a j.succ - (α:ℂ)))).trace : ℂ) := by
  let q : ℚ := -p.nextCoeff
  have hq : (q:ℂ) = (α:ℂ) + ∑ j : Fin (n+1), a j.succ := by
    rw [show q = _ from rfl, enumerated_sum _ hp hs hd a hin he, Fin.sum_univ_succ,ha₀]
  have hr := congrArg Complex.re hq
  simp at hr
  have ht : (companion (shiftCoeffs (fun j : Fin (n+1) => a j.succ - (α:ℂ)))).trace =
      (q:ℝ) - (↑(n+1):ℝ)*α - α := by
    rw [shift_trace]
    simp [Finset.sum_sub_distrib]
    linarith
  rw [ht]
  push_cast
  intro hh
  have hz := avoid q
  push_cast at hz
  exact hz (by rw [← sub_left_inj.mp hh];exact he _)

end Graviterra.Construction

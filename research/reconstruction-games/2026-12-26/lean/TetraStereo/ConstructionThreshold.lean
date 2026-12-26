module
public import TetraStereo.ConstructionModel
public import TetraStereo.ConstructionCubic

/-! Graviterra • one extra continuing pair suffices for bounded payoffs at every full degree ≥4. -/
open Matrix Polynomial
open scoped ComplexConjugate
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem enumerated_sum (p : ℚ[X]) (hp : p.Monic) (hs : p.Separable)
    (hd : p.natDegree = n+1) (a : Vec n ℂ) (hin : Function.Injective a)
    (he : ∀ i, (overC p).eval (a i) = 0) :
    ((-p.nextCoeff:ℚ):ℂ) = ∑ i, a i := by
  have hne : overC p ≠ 0 := (hp.map _).ne_zero
  have hi : Finset.univ.image a = (overC p).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset,mem_roots hne]
      exact he i
    · rw [Multiset.toFinset_card_of_nodup (nodup_roots hs.map),
        ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
        Finset.card_image_of_injective _ hin, Finset.card_univ,Fintype.card_fin]
      simpa [overC] using hd.le
  rw [sum_roots_real p hp hs,← hi,Finset.sum_image hin.injOn]

def shiftCoeffs (δ : Vec n ℂ) : Vec n ℝ := fun i => -((nodePoly δ).coeff i.val).re

theorem shift_power (δ : Vec n ℂ) (σ : Equiv.Perm (Fin (n+1)))
    (h : ∀ i, conj (δ i) = δ (σ i)) (i) :
    δ i^(n+1) = ∑ j, (shiftCoeffs δ j : ℂ) * δ i ^ j.val := by
  have he := node_eval δ (δ i)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at he
  simp [shiftCoeffs, node_real δ σ h, Finset.sum_neg_distrib]
  linear_combination he

theorem shift_trace (δ : Vec n ℂ) : (companion (shiftCoeffs δ)).trace = ∑ i, (δ i).re := by
  have hc : (nodePoly δ).coeff n = -∑ i, δ i := by
    simpa [nodePoly] using prod_X_sub_C_coeff_card_pred Finset.univ δ (by simp)
  rw [Matrix.trace,Finset.sum_eq_single (Fin.last n)]
  · simp [companion,shiftCoeffs,hc]
  · intro i _ hi
    revert hi
    refine Fin.lastCases (by simp) (fun k _ => ?_) i
    have hk : k.castSucc ≠ k.succ := Fin.ne_of_val_ne (by simp)
    simp [companion,hk]
  · simp

theorem shift_exclusion (n : ℕ) (hn : 2 ≤ n+1) (α : ℝ) (ha : Irrational α)
    (hd : (minpoly ℚ α).natDegree = n+1+1)
    (a : Vec (n+1) ℂ) (hin : Function.Injective a) (ha₀ : a 0 = (α:ℂ))
    (he : ∀ i, (overC (minpoly ℚ α)).eval (a i) = 0)
    (i : Fin (n+1)) : a i.succ - (α:ℂ) ≠
      ((companion (shiftCoeffs (fun j : Fin (n+1) => a j.succ - (α:ℂ)))).trace : ℂ) := by
  have hi : IsIntegral ℚ α := by
    by_contra h
    rw [minpoly.eq_zero h,natDegree_zero] at hd
    omega
  let q : ℚ := -(minpoly ℚ α).nextCoeff
  have hq : (q:ℂ) = (α:ℂ) + ∑ j : Fin (n+1), a j.succ := by
    rw [show q = _ from rfl, enumerated_sum _ (minpoly.monic hi)
      (minpoly.irreducible hi).separable hd a hin he, Fin.sum_univ_succ,ha₀]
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
  have hz := affine_exclusion (n+1) hn q α ha hi.isAlgebraic
  push_cast at hz
  exact hz (by rw [← sub_left_inj.mp hh];exact he _)


theorem pattern_zero (i j : Fin (n+1+1+1)) :
    pattern n ℚ i j = 0 ↔
      (i=j ∧ j ≠ 0) ∨ (i=(penult n).succ ∧ j=(Fin.last _).succ) := by
  refine Fin.cases (by simp [pattern]; exact ⟨Eq.symm, fun h => ((penult n).succ_ne_zero h.symm).elim⟩) (fun k => ?_) i
  refine Fin.cases (by simp [pattern]) (fun l => ?_) j
  have h : penult n ≠ Fin.last (n+1) := Fin.castSucc_ne_last _
  simp only [pattern,shearMask, Fin.cases_succ, Matrix.of_apply,Fin.succ_inj]
  split_ifs <;> simp_all

def Continuation (Q : Mat n ℚ) (x : Vec n ℝ) (η : ℝ) : Prop :=
  ∀ j, (∑ i, if Q i j = 0 then x i else 0) < η * ∑ i, x i

theorem one_more_rapid {Q : Mat n ℚ} (a : Fin n)
    (hQ : ∀ i j, Q i j = 0 → (i=j ∧ j ≠ 0) ∨ i=a.succ)
    {x : Vec n ℝ} {η : ℝ} (hη : 0 < η) (hx : Eligible x (η/2)) :
    Continuation Q x η := by
  intro j
  have hs : 0 < ∑ i, x i := (eligible_rapid hx).2.1
  have hj : (if j=0 then 0 else x j) < (η/2) * ∑ i, x i := by
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [ite_eq_left rfl];positivity
    · rw [ite_eq_right k.succ_ne_zero];exact hx.2 k
  calc
    _ ≤ ∑ i, ((if i=j then (if j=0 then 0 else x j) else 0) +
        (if i=a.succ then x a.succ else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ha := hx.1 a.succ
      have h' := hx.1 j
      by_cases h : Q i j = 0
      · rw [ite_eq_left h]
        rcases hQ i j h with ⟨rfl,hi⟩ | rfl <;> split_ifs <;>
          simp_all <;> linarith
      · rw [ite_eq_right h];split_ifs <;> linarith
    _ < _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      linarith [hx.2 a]

theorem threshold_upper (α : ℝ) (ha : Irrational α) (hn : n ≠ 0)
    (hd : (minpoly ℚ α).natDegree = n+1+1+1) :
    ∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η →
      ∃ (B : Mat (n+1+1) ℚ) (x y : Vec (n+1+1) ℝ), Legal (pattern n ℚ) B ∧
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      Continuation (pattern n ℚ) x η ∧ Continuation (pattern n ℚ)ᵀ y η ∧
      cast B *ᵥ y = α • (pattern n ℝ *ᵥ y) ∧
      x ᵥ* cast B = α • (x ᵥ* pattern n ℝ) ∧
      ∀ i j, |cast B i j - α * pattern n ℝ i j| < A := by
  have hi : IsIntegral ℚ α := by
    by_contra h
    rw [minpoly.eq_zero h,natDegree_zero] at hd
    omega
  let p := minpoly ℚ α
  obtain ⟨a,σ,hin,ha₀,heval,ht,hconj⟩ := root_data α ha p (minpoly.monic hi)
    hd (minpoly.irreducible hi).separable (minpoly.aeval ℚ α)
  let δ := fun i : Fin (n+1+1) => a i.succ - (α:ℂ)
  let b := fun i : Fin (n+1+1+1) => -p.coeff i.val
  obtain ⟨A,hA,h⟩ := extra_bounded hn α a b hin ha₀
    (fun j => root_recurrence p (minpoly.monic hi) hd (a j) (heval j))
    (shiftCoeffs δ) (by rw [shift_trace];exact ht)
    (shift_exclusion (n+1) (by omega) α ha hd a hin ha₀ heval)
    (shift_power δ σ hconj)
  refine ⟨A,hA,fun η hη => ?_⟩
  obtain ⟨B,x,y,hB,hx,hy,hR,hL,hM⟩ := h η hη
  refine ⟨B,x,y,hB,hx.1,hy.1,one_more_rapid (penult n) ?_ hη hx,
    one_more_rapid (Fin.last _) ?_ hη hy,hR,hL,hM⟩
  · exact fun i j hz => ((pattern_zero _ _).mp hz).imp id And.left
  · intro i j hz
    rcases (pattern_zero j i).mp hz with ⟨rfl,hi⟩ | ⟨_,hi⟩
    · exact Or.inl ⟨rfl,hi⟩
    · exact Or.inr hi


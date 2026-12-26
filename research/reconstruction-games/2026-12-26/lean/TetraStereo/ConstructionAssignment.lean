module
public import TetraStereo.ConstructionScalar
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Ring.GeomSum

/-! Graviterra • a real balanced matrix realizing an arbitrary shifted conjugate spectrum. -/
open Matrix Polynomial
open scoped ComplexConjugate
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem monic_expansion {K : Type} [Field K] {p : K[X]} (hm : p.Monic)
    (hd : p.natDegree = n) (x : K) :
    p.eval x = (∑ i : Fin n, p.coeff i.val * x^i.val) + x^n := by
  have hc : p.coeff n = 1 := by rw [← hd,hm.coeff_natDegree]
  rw [Polynomial.eval_eq_sum_range,hd,Finset.sum_range_succ, hc, one_mul,
    ← Fin.sum_univ_eq_sum_range]

def nodePoly (t : Vec n ℂ) : ℂ[X] := ∏ i, (X - C (t i))

theorem node_real (t : Vec n ℂ) (σ : Equiv.Perm (Fin (n+1)))
    (h : ∀ i, conj (t i) = t (σ i)) (k : ℕ) :
    (((nodePoly t).coeff k).re : ℂ) = (nodePoly t).coeff k := by
  have he : (nodePoly t).map (starRingEnd ℂ) = nodePoly t := by
    simp only [nodePoly,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,h]
    exact Equiv.prod_comp σ (fun i => X - C (t i))
  apply Complex.conj_eq_iff_re.mp
  rw [← Polynomial.coeff_map,he]

theorem node_eval (t : Vec n ℂ) (x : ℂ) :
    (∑ i : Fin (n+1), (nodePoly t).coeff i.val * x^i.val) + x^(n+1) =
      ∏ i, (x - t i) := by
  have hm : (nodePoly t).Monic := monic_prod_X_sub_C t _
  have hd : (nodePoly t).natDegree = n+1 := by
    unfold nodePoly
    rw [natDegree_prod_of_monic Finset.univ (fun i => X - C (t i)) (fun _ _ => monic_X_sub_C _)]
    simp
  rw [← monic_expansion hm hd,nodePoly,Polynomial.eval_prod]
  simp

def closing (r c : ℝ) (t : Vec n ℂ) : Vec n ℝ := fun i =>
  (if i = Fin.last n then r else 0) - c * ((nodePoly t).coeff i.val).re

theorem closing_balanced (r c b : ℝ) (t : Vec n ℂ)
    (hr : r = b * (r+c)) (hb : c * (∑ i, (t i).re) = -b*c*(∏ i, (1-t i)).re) :
    closing r c t (Fin.last n) = b * ∑ i, closing r c t i := by
  have h₁ := congrArg Complex.re (node_eval t 1)
  simp at h₁
  have h₂ : (nodePoly t).coeff n = -∑ i, t i := by
    simpa [nodePoly] using prod_X_sub_C_coeff_card_pred Finset.univ t (by simp)
  simp [closing,h₂,Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination hr + hb + b*c*h₁

theorem closing_nodes (r c : ℝ) (t : Vec n ℂ) (σ : Equiv.Perm (Fin (n+1)))
    (h : ∀ i, conj (t i) = t (σ i)) (j : Fin (n+1)) :
    ∑ i, (closing r c t i:ℂ) * t j ^ i.val = ((r:ℂ)+c*t j) * t j ^ n := by
  have h₁ := node_eval t (t j)
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp)] at h₁
  have h₂ (i : Fin (n+1)) : (closing r c t i : ℂ) =
      (if i = Fin.last n then (r:ℂ) else 0) - c * (nodePoly t).coeff i.val := by
    simp [closing, node_real t σ h i.val, apply_ite]
  simp [h₂,sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  linear_combination -(c:ℂ) * h₁


def assigned (r c : ℝ) (t : Vec n ℂ) : Mat n ℝ := Matrix.of fun i j =>
  Fin.lastCases (closing r c t j)
    (fun k => (if j = k.castSucc then r else 0) + if j = k.succ then c else 0) i

theorem assigned_balanced (r c b : ℝ) (t : Vec n ℂ)
    (hr : r = b * (r+c)) (hb : c * (∑ i, (t i).re) = -b*c*(∏ i, (1-t i)).re) :
    Balanced b (assigned r c t) := by
  intro i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simpa [assigned] using closing_balanced r c b t hr hb
  · have hk : k.castSucc ≠ k.succ := Fin.ne_of_val_ne (by simp)
    simpa [assigned,hk,Finset.sum_add_distrib] using hr

theorem assigned_spectrum (r c : ℝ) (t : Vec n ℂ) (σ : Equiv.Perm (Fin (n+1)))
    (h : ∀ i, conj (t i) = t (σ i)) (j : Fin (n+1)) :
    cmplx (assigned r c t) *ᵥ (fun i => t j ^ i.val) =
      ((r:ℂ)+c*t j) • (fun i : Fin (n+1) => t j ^ i.val) := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simpa [cmplx,assigned, Matrix.mulVec,dotProduct] using closing_nodes r c t σ h j
  · have eq (j : Fin (n+1)) : cmplx (assigned r c t) k.castSucc j =
        (if j = k.castSucc then (r : ℂ) else 0) + if j = k.succ then (c:ℂ) else 0 := by
      simp only [cmplx,Matrix.map_apply,assigned,Matrix.of_apply,Fin.lastCases_castSucc]
      split_ifs <;> simp
    simp only [Matrix.mulVec,dotProduct,eq]
    simp [add_mul,Finset.sum_add_distrib,pow_succ]
    ring

theorem geo_nonzero (x : ℂ) (hx : ‖x‖ < 1) :
    ∑ i : Fin (n+1), x ^ i.val ≠ 0 := by
  intro h
  have eq := geom_sum_mul x (n+1)
  rw [← Fin.sum_univ_eq_sum_range,h,zero_mul,eq_comm,sub_eq_zero] at eq
  have ht : ‖x^(n+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (Nat.succ_ne_zero n)
  simp [eq] at ht

theorem balanced_spectrum (δ : Fin n → ℂ) (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η)
    (ht : ∑ i, (δ i).re ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hs : ∀ i, conj (δ i) = δ (σ i)) :
    ∃ (e : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ), Small n e η ∧ Balanced (beta n e) Z ∧
      ∀ i, ∃ x : Fin n → ℂ, Z.map Complex.ofRealHom *ᵥ x = δ i • x ∧ ∑ j, x j ≠ 0 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨e,r,c,t,he,hconj,ht',hd,hr,hb⟩ := assignment_parameters δ hn hη ht σ hs
    refine ⟨e,assigned r c t,he,assigned_balanced r c _ t hr hb,fun i =>
      ⟨fun j => t i ^ j.val,?_,geo_nonzero (t i) (ht' i)⟩⟩
    rw [hd i]
    exact assigned_spectrum r c t σ hconj i


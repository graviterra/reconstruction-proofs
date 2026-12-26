module
public import TetraStereo.BinaryPattern
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset
open scoped Classical IntermediateField
namespace Graviterra.Absorption.Binary
open Game
variable {n p t : ℕ} {α ε μ : ℝ}
  {D Q : Matrix (Fin n) (Fin n) ℚ} {x y : Fin n → ℝ} {P N : Word n p}

def Counts (D Q : Matrix (Fin n) (Fin n) ℚ) (P N : Word n p) (ε : ℝ) (t : ℕ) :=
  ∀ i j, ((P i j).card:ℝ) = t*(D i j:ℝ) ∧
    ((N i j).card:ℝ) = t*((Q i j:ℝ) - D i j) ∧
    Disjoint (P i j) (N i j) ∧ (1-ε)*p < t*(Q i j:ℝ)

theorem Counts.flipped (h : Counts D Q P N ε t) : Counts Dᵀ Qᵀ (flip P) (flip N) ε t :=
  fun i j => h j i

variable [NeZero p]

theorem tally (s : Finset (ZMod p)) (a : ZMod p) (c : ℝ) :
    ∑ k : ZMod p, (if k+a ∈ s then c else 0) = s.card * c := by
  rw [← show (∑ k : ZMod p, if k ∈ s then c else 0) =
    ∑ k : ZMod p, (if k+a ∈ s then c else 0) from
    (Equiv.sum_comp (Equiv.addRight a) (fun k => if k ∈ s then c else 0)).symm]
  rw [← sum_filter]
  simp

theorem blocking (hc : Counts D Q P N ε t) (s : Shift n p)
    (i j : Fin n) (k : ZMod p) (α : ℝ) :
    ∑ l : ZMod p, (code P N s).gap α (i,k) (j,l) =
      (t:ℝ)*((D i j:ℝ)-α*(Q i j:ℝ)) := by
  have d := fun i j => (hc i j).2.2.1
  simp only [entry d, symb,add_comm k,add_assoc,sum_sub_distrib,tally,
    (hc i j).1,(hc i j).2.1]
  ring

theorem speed (hc : Counts D Q P N ε t) (s : Shift n p)
    (i j : Fin n) (k : ZMod p) :
    ∑ l : ZMod p, (code P N s).waiting (i,k) (j,l) < ε*p := by
  let a := k+s i j
  have e (l : ZMod p) : (code P N s).waiting (i,k) (j,l) =
      (1:ℝ) - (if l+a ∈ P i j then 1 else 0) - (if l+a ∈ N i j then 1 else 0) := by
    have u : k+l+s i j = l+a := by simp [a,add_comm k l,add_assoc]
    by_cases h : l+a ∈ P i j
    · simp [waiting,code,u,h,Finset.disjoint_left.mp (hc i j).2.2.1 h]
    by_cases r : l+a ∈ N i j <;> simp [waiting,code,u,h,r]
  simp only [e,sum_sub_distrib,tally,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    (hc i j).1,(hc i j).2.1]
  linarith [(hc i j).2.2.2]

def clone (p : ℕ) (x : Fin n → ℝ) (a : Move n p) : ℝ := x a.1 / p

theorem clone_pos (hx : ∀ j, 0 < y j) (i : Move n p) : 0 < clone p y i :=
  div_pos (hx _) (by exact_mod_cast NeZero.pos p)

theorem clone_mass (hx : ∑ j, y j = 1) : ∑ j, clone p y j = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [clone,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [← mul_sum,← sum_div,hx,mul_one_div,div_self (by exact_mod_cast NeZero.ne p)]

theorem clone_action (hc : Counts D Q P N ε t) (s : Shift n p)
    (i : Fin n) (k : ZMod p) (z : Fin n → ℝ) (α : ℝ) :
    (∑ j : Move n p, (code P N s).gap α (i,k) j * z j.1) =
     (t:ℝ)*((liftQ D *ᵥ z) i - α*(liftQ Q *ᵥ z) i) := by
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul,blocking hc,mulVec,dotProduct,liftQ_apply,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem right_equal (hc : Counts D Q P N ε t) (s : Shift n p)
    (he : ε < 1) (hy : ∀ j, 0 < y j) (hr : liftQ D *ᵥ y = α • (liftQ Q *ᵥ y)) :
    (code P N s).colEqual (clone p y) α := by
  refine ⟨clone_pos hy,?_,?_⟩
  · rintro ⟨i,k⟩
    by_contra! hh
    have hs := speed hc s i i k
    simp only [waiting,hh,ite_true,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at hs
    exact (not_lt_of_ge (mul_le_of_le_one_left (Nat.cast_nonneg p) he.le)) hs
  · rintro ⟨i,k⟩
    simp only [clone,div_mul_eq_mul_div,mul_comm (y _),← sum_div,clone_action hc,hr,
      Pi.smul_apply,smul_eq_mul,sub_self,mul_zero,zero_div]

theorem right_fast (hc : Counts D Q P N ε t) (s : Shift n p)
    (hy : ∀ j, 0 < y j) (hs : ∑ j, y j = 1) (a : Move n p) :
    ∑ j : Move n p, clone p y j * (code P N s).waiting a j ≤ ε := by
  obtain ⟨i,k⟩ := a
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j, (y j / (p:ℝ)) * (ε*p) := by
      apply sum_le_sum
      intro j _
      simp only [clone,← mul_sum]
      exact mul_le_mul_of_nonneg_left (speed hc s i j k).le
        (div_nonneg (hy j).le (Nat.cast_nonneg _))
    _ = ε := by
      rw [← sum_mul,← sum_div,hs]
      have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
      field_simp

theorem left_equal (hc : Counts D Q P N ε t) (s : Shift n p)
    (he : ε < 1) (hx : ∀ i, 0 < x i) (hl : x ᵥ* liftQ D = α • (x ᵥ* liftQ Q)) :
    (code P N s).rowEqual (clone p x) α := by
  have h : liftQ Dᵀ *ᵥ x = α • (liftQ Qᵀ *ᵥ x) := by
    change (liftQ D)ᵀ *ᵥ x = α • ((liftQ Q)ᵀ *ᵥ x)
    rwa [mulVec_transpose,mulVec_transpose]
  have e := right_equal hc.flipped (flip s) he hx h
  rw [← transpose_code] at e
  exact e

theorem kernel (hc : Counts D Q P N ε t) (s : Shift n p) (ht : 0 < t)
    (hr : ∀ z, liftQ D *ᵥ z = α • (liftQ Q *ᵥ z) → ∃ c : ℝ, z = c • y)
    (h : ∀ v : Move n p → ℝ, (∀ i k, ∑ j, ∑ l, symb P N α i j (k+l+s i j) * v (j,l) = 0) →
      ∀ j l, v (j,l) = v (j,0))
    (v : Move n p → ℝ) (hv : ∀ a, ∑ b, (code P N s).gap α a b * v b = 0) :
    ∃ c : ℝ, v = c • clone p y := by
  have eq := h v (by
    intro i k
    have H := hv (i,k)
    rw [Fintype.sum_prod_type] at H
    simp only [entry (fun i j => (hc i j).2.2.1)] at H
    exact H)
  let z (j : Fin n) := v (j,0)
  have hz : ∀ j : Move n p, v j = z j.1 := fun j => eq _ _
  obtain ⟨a,ha⟩ := hr z (by
    ext i
    have r := hv (i,0)
    simp only [hz,clone_action hc] at r
    exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (by exact_mod_cast ht.ne')))
  refine ⟨a*p,?_⟩
  ext j
  rw [hz,ha]
  simp only [Pi.smul_apply,smul_eq_mul,clone]
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

end Graviterra.Absorption.Binary

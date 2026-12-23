module

public import TetraStereo.Cube
public import TetraStereo.Extension
public import Mathlib.Data.Fintype.Sum
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical coordinate transport for the signed cubes

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The order of the physical coordinates is R1, R2, R3, R4, the
offset-adjusted fifth coordinate, then the translated tails. R3 is
the distinguished first coordinate for the next rank-raising step.
-/

noncomputable section
open Finset
namespace Graviterra.Ceiling
namespace Transport
variable {J : Type}

def r₁ (x : Head) := 2*x 0 + 4*x 1 + x 2 - x 3
def r₂ (x : Head) := x 0 + 2*x 1 + x 2
def r₃ (x : Head) := x 0 + x 1
def r₄ (x : Head) := 2*x 0 + 3*x 1 + x 2 - x 3
def r₅ (x : Head) := r₁ x + r₂ x + r₄ x + (x 4 - x 3)

lemma table : ∀ i : Label, i.val < 34 →
    0 < r₁ (p i) ∧ r₁ (p i) ≤ 11 ∧
    0 < r₂ (p i) ∧ r₂ (p i) ≤ 7 ∧
    0 < r₃ (p i) ∧ r₃ (p i) ≤ 3 ∧
    2 ≤ r₄ (p i) ∧ r₄ (p i) ≤ 9 ∧
    0 < r₅ (p i) ∧ r₅ (p i) ≤ 27 ∧
    -1 ≤ sign i ∧ (¬frozen i → r₄ (p i) + sign i ≤ 9) := by
  unfold frozen
  decide +kernel

abbrev Axis (J : Type) := Fin 5 ⊕ J
abbrev Y (J : Type) := Axis J → ℤ

variable (a b c : ℤ)

def forward : Pt J →ₗ[ℤ] Y J where
  toFun x := Sum.elim
    ![r₁ x.1,r₂ x.1,r₃ x.1,r₄ x.1,r₅ x.1 + a*r₁ x.1 + b*r₂ x.1 + c*r₃ x.1]
    (fun j => r₄ x.1 + x.2 j)
  map_add' x y := by
    funext i
    rcases i with i|j
    · fin_cases i <;> simp [r₅,r₄,r₃,r₂,r₁] <;> ring
    · simp [r₄]; ring
  map_smul' d x := by
    funext i
    rcases i with i|j
    · fin_cases i <;> simp [r₅,r₄,r₃,r₂,r₁] <;> ring
    · simp [r₄]; ring

def backward : Y J →ₗ[ℤ] Pt J where
  toFun y := (
    ![y (.inl 2) - y (.inl 0) + y (.inl 3),
      y (.inl 0) - y (.inl 3),
      y (.inl 1) - y (.inl 2) - y (.inl 0) + y (.inl 3),
      y (.inl 2) + y (.inl 1) - y (.inl 3),
      y (.inl 2) + y (.inl 4) - y (.inl 0) - 2*y (.inl 3) -
        a*y (.inl 0) - b*y (.inl 1) - c*y (.inl 2)],
    fun j => y (.inr j) - y (.inl 3))
  map_add' x y := by
    apply Prod.ext
    · funext i;fin_cases i <;> simp <;> ring
    · funext j; simp;ring
  map_smul' d x := by
    apply Prod.ext
    · funext i;fin_cases i <;> simp <;> ring
    · funext j;simp;ring

lemma inverse (x : Pt J) : backward a b c (forward a b c x) = x := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [backward,forward,r₅,r₄,r₃,r₂,r₁] <;> ring
  · funext j; simp [backward,forward]

lemma direct (y : Y J) : forward a b c (backward a b c y) = y := by
  funext i
  rcases i with i|j
  · fin_cases i <;> simp [backward,forward,r₅,r₄,r₃,r₂,r₁] <;> ring
  · simp [backward,forward,r₄];ring

lemma reserve (k : ℕ) (na : 0 ≤ a) (nb : 0 ≤ b) (nc : (k:ℤ) ≤ c)
    {x : Pt J} (hx : x ∈ D J) (nz : x ≠ 0) :
    (∀ j, 0 < forward a b c x j ∧ forward a b c x j ≤ forward a b c (q J) j) ∧
    (k:ℤ) * forward a b c x (.inl 2) < forward a b c x (.inl 4) := by
  obtain ⟨i,e,hi,tail,zero,_⟩ := hx.resolve_left nz
  obtain ⟨p₁,d₁,p₂,d₂,p₃,d₃,p₄,d₄,p₅,d₅,sg,top⟩ := table i hi
  have p₁' := mul_nonneg na p₁.le
  have p₂' := mul_nonneg nb p₂.le
  have p₃' := mul_le_mul_of_nonneg_right nc p₃.le
  have c₀ : 0 ≤ c := by omega
  have c₁ := mul_nonneg c₀ p₃.le
  have f₁ : r₁ (p 30) = 11 := by decide
  have f₂ : r₂ (p 30) = 7 := by decide
  have f₃ : r₃ (p 30) = 3 := by decide
  have f₄ : r₄ (p 30) = 9 := by decide
  have f₅ : r₅ (p 30) = 27 := by decide
  constructor
  · rintro (j|j)
    · fin_cases j <;> simp [forward,e,q,f₁,f₂,f₃,f₄,f₅] <;>
        constructor <;> linarith [mul_le_mul_of_nonneg_left d₁ na,
          mul_le_mul_of_nonneg_left d₂ nb,mul_le_mul_of_nonneg_left d₃ c₀]
    · simp [forward,q,e,f₄]
      by_cases frozenI : frozen i
      · rw [zero frozenI]
        omega
      have := top frozenI
      rcases tail j with h|h <;> omega
  · simp [forward,e]
    linarith

variable [Fintype J]

def bill : Pt J →ₗ[ℤ] ℤ where
  toFun x := ∑ i, forward a b c x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' d x := by simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]

lemma target : bill a b c (q J) = 9*(5+(Fintype.card J:ℤ)) + 12 + 11*a + 7*b + 3*c := by
  change (∑ i, forward a b c (q J) i) = _
  rw [Fintype.sum_sum_type]
  have f₁ : r₁ (p 30) = 11 := by decide
  have f₂ : r₂ (p 30) = 7 := by decide
  have f₃ : r₃ (p 30) = 3 := by decide
  have f₄ : r₄ (p 30) = 9 := by decide
  have f₅ : r₅ (p 30) = 27 := by decide
  simp [Fin.sum_univ_succ,q,forward,f₁,f₂,f₃,f₄,f₅]
  ring

public lemma offsets {T : ℤ} {d k : ℕ} (time : 9*((d:ℤ)+k)+21 ≤ T) :
    ∃ a b c : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (k:ℤ) ≤ c ∧
      9*(d:ℤ) + 12 + 11*a + 7*b + 3*c = T := by
  let D := T - 9*d - 12
  by_cases h : D % 3 = 0
  · exact ⟨0,0,D/3,by omega⟩
  by_cases w : D % 3 = 1
  · exact ⟨0,1,(D-7)/3,by omega⟩
  exact ⟨1,0,(D-11)/3,by omega⟩

end Transport

open Transport

/-- Transport the signed cube contacts in every dimension at least
five, retaining k units of reserve for k further rank lifts. -/
public theorem seed_offsets {J : Type} [Fintype J] (T : ℤ) (k : ℕ)
    (pos : 0 < T)
    (off : ∃ a b c : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (k:ℤ) ≤ c ∧
      9*(↑(5+Fintype.card J : ℕ):ℤ) + 12 + 11*a + 7*b + 3*c = T)
    (card_contacts : Nat.card (Contact J) = 2^(5+Fintype.card J)-2)
    (signed : ∀ cost : Pt J →ₗ[ℤ] ℤ,
      (∀ c : Contact J, cost c.val < cost (q J)) → 0 < cost (q J) →
      ∃ g : Contact J → Pt J →ₗ[ℤ] ℤ,
        (∀ a, g a a.val = 0) ∧
        (∀ a b : Contact J, a ≠ b → 0 < g a b.val) ∧
        (∀ a, 0 < g a (q J)) ∧
        ∀ x, cost x ≤ cost (q J) → (∀ a, 0 < g a x) → x = q J) :
    Graviterra.Extension.Layer T (5+Fintype.card J) (2^(5+Fintype.card J)-2) 1 k := by
  classical
  have big : 2^5 ≤ 2^(5+Fintype.card J) := Nat.pow_le_pow_right (by decide) (by omega)
  have : Finite (Contact J) := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite (Contact J)
  obtain ⟨a,b,c,na,nb,nc,eq⟩ := off
  let P := forward (J:=J) a b c
  let cost := bill (J:=J) a b c
  have val : cost (q J) = T := by
    unfold cost
    rw [target]
    push_cast at eq
    exact eq
  have ct (x : Contact J) := reserve a b c k na nb nc x.property.1 x.property.2.1
  have top := reserve a b c k na nb nc (q_mem (J:=J)) q_ne
  have strict (x : Contact J) : cost x.val < cost (q J) := by
    have diff : ∃ j, P x.val j ≠ P (q J) j := by
      by_contra! all
      have h := congrArg (backward a b c) (funext all)
      exact x.property.2.2 (by simpa only [P,inverse] using h)
    obtain ⟨j,h⟩ := diff
    exact sum_lt_sum (fun i _ => ((ct x).1 i).2)
      ⟨j,mem_univ _,lt_of_le_of_ne (((ct x).1 j).2) h⟩
  obtain ⟨g,z,signs,good,only⟩ := signed cost strict (by omega)
  let G := fun i => (g i).comp (backward a b c)
  have calcG (i) (y : Pt J) : G i (P y) = g i y := by simp only [G,P,LinearMap.comp_apply,inverse]
  refine ⟨Axis J,Contact J,Unit,inferInstance,inferInstance,inferInstance,
    Sum.inl 2,Sum.inl 4,G,fun x => P x.val,fun _ => P (q J),?_,?_,?_,by simp,
    fun x i => ((ct x).1 i).1,fun _ i => (top.1 i).1,fun x => (ct x).2,fun _ => top.2,
    fun x => (strict x).trans_eq val,fun _ => val,
    fun i => (calcG _ _).trans (z i),?_,?_,?_,?_⟩
  · simp [Axis]
  · rwa [←Nat.card_eq_fintype_card]
  · simp
  · intro i j h
    exact (signs i j h).trans_eq (calcG i j.val).symm
  · intro i _
    exact (good i).trans_eq (calcG i _).symm
  · intro y bound h
    have cheap : cost (backward a b c y) ≤ cost (q J) := by
      rw [val]
      change (∑ i, forward a b c (backward a b c y) i) ≤ T
      simpa only [direct] using bound
    have id := only _ cheap h
    exact ⟨(),(direct a b c y).symm.trans (congrArg P id)⟩
  · rw [Fintype.linearIndependent_iff]
    intro w h t
    have qpos : (0:ℝ) < P (q J) (Sum.inl 0) := Int.cast_pos.mpr ((top.1 _).1)
    have e := congrFun h (Sum.inl 0)
    simpa [Finset.sum_apply,qpos.ne'] using e

#print axioms seed_offsets
end Graviterra.Ceiling


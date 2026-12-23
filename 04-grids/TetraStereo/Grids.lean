module
public import TetraStereo.Dyadic
public import TetraStereo.Parity
public import TetraStereo.Expose
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Option
@[expose] public section
/-! Graviterra · Future counts and the sizes of the integer grids.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) -/
noncomputable section
open Finset
namespace Graviterra.Grids
open Graviterra.Ceiling
variable {J : Type}

theorem future [Fintype J] (A : Set (Pt J)) (finite : A.Finite)
    (strict : Pt J → Prop) (q : Pt J)
    (step : ∀ x, strict x → ∃ p ∈ A, ∃ y, strict y ∧ y + y = x + p)
    (finish : ∀ x, strict x → Hull A x → x = q)
    {I : Type} (counts : Pt J →ₗ[ℤ] (I → ℤ)) (dom : ∀ p ∈ A, counts p ≤ counts q)
    (x : Pt J) (hx : strict x) : counts q ≤ counts x := by
  obtain ⟨n,t,ht,h⟩ := dyadic A finite strict q step finish x hx
  rw [h,map_add,map_sum]
  intro i
  rw [Pi.add_apply,Finset.sum_apply]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro j hj
  rw [map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (dom _ (ht _ (mem_range.mp hj)) i))

def grid (d n : ℕ) := Nat.card {x : Fin d → ℕ // ∑ i, x i = n}
def old (d n : ℕ) := Nat.card {x : Fin d → ℕ // 0 < ∑ i, x i ∧ ∑ i, x i ≤ n}

private def slack (d n : ℕ) :
    {x : Fin d → ℕ // ∑ i, x i ≤ n} ≃ {y : Option (Fin d) → ℕ // ∑ i, y i = n} where
  toFun x := ⟨fun j => match j with
    | none => n - ∑ i, x.val i
    | some i => x.val i, by rw [Fintype.sum_option]; exact Nat.sub_add_cancel x.property⟩
  invFun y := ⟨fun i => y.val (some i),by
    have h := y.property
    rw [Fintype.sum_option] at h
    exact le_trans (Nat.le_add_left _ _) h.le⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext j
    cases j with
    | some => rfl
    | none =>
      have h := y.property
      rw [Fintype.sum_option] at h
      exact Nat.sub_eq_of_eq_add h.symm

private def separate (d n : ℕ) :
    {x : Fin d → ℕ // ∑ i, x i ≤ n} ≃ Option {x : Fin d → ℕ // 0 < ∑ i, x i ∧ ∑ i, x i ≤ n} where
  toFun x := if h : 0 < ∑ i, x.val i then some ⟨x.val,h,x.property⟩ else none
  invFun
    | none => ⟨fun _ => 0,by simp⟩
    | some x => ⟨x.val,x.property.2⟩
  left_inv x := by
    by_cases h : 0 < ∑ i, x.val i
    · simp [h]
    · simp only [dite_eq_right h]
      apply Subtype.ext
      funext i
      have := single_le_sum (f:=x.val) (fun j _ => Nat.zero_le _) (mem_univ i)
      exact Nat.eq_zero_of_le_zero (this.trans (Nat.le_of_not_gt h)) |>.symm
  right_inv y := by
    cases y with
    | none => simp
    | some x => simp [x.property.1]

theorem sizes (d n : ℕ) :
    grid d n = (d+n-1).choose n ∧ old d n + 1 = (d+n).choose n := by
  constructor
  · unfold grid
    rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin d) n),Nat.card_eq_fintype_card,
      Sym.card_sym_eq_choose,Fintype.card_fin]
  let e := (slack d n).trans (Sym.equivNatSumOfFintype (Option (Fin d)) n).symm
  let e' := (separate d n).symm.trans e
  have := Fintype.ofInjective (e' ∘ some) (e'.injective.comp (Option.some_injective _))
  have h := Nat.card_congr e'
  simp only [Nat.card_eq_fintype_card,Fintype.card_option,Sym.card_sym_eq_choose,
    Fintype.card_fin,show d+1+n-1 = d+n by omega] at h
  unfold old
  rw [Nat.card_eq_fintype_card]
  exact h

theorem examples : old 6 10 = 8007 ∧ grid 6 11 = 4368 ∧ old 4 29 = 40919 ∧ grid 4 30 = 5456 := by
  have a := (sizes 6 10).2
  have b := (sizes 6 11).1
  have c := (sizes 4 29).2
  have d := (sizes 4 30).1
  norm_num [Nat.choose] at a b c d
  omega

end Graviterra.Grids

namespace Graviterra.Grids
open Graviterra.Ceiling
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

theorem fifth :
    (∀ i : Label, i.val < 34 → 14 ≤ r₅ (p i) ∧ r₅ (p i) ≤ 27) ∧
    (∃ i : Label, i.val < 34 ∧ r₅ (p i) = 14) ∧ r₅ (q Empty).1 = 27 := by
  decide +kernel

theorem every_win (J : Type) [Fintype J] (na : 0 ≤ a) (nb : 0 ≤ b) (nc : 0 ≤ c) :
    ∃ g : Contact J → Pt J →ₗ[ℤ] ℤ, (∀ u, g u u.val = 0) ∧
      (∀ u v : Contact J, u ≠ v → 0 < g u v.val) ∧ (∀ u, 0 < g u (q J)) ∧
      ∀ x, (∀ u, 0 < g u x) → forward a b c (q J) ≤ forward a b c x := by
  choose g hz hp using exposed_rays (J:=J) population
  refine ⟨g,hz,?_,fun u => hp u _ q_mem q_ne (Ne.symm u.property.2.2),?_⟩
  · intro u v h
    exact hp u _ v.property.1 v.property.2.1 (fun e => h (Subtype.ext e.symm))
  let strict := fun x => ∀ u, 0 < g u x
  have step : ∀ x, strict x → ∃ p ∈ D J, ∃ y, strict y ∧ y + y = x + p := by
    intro x win
    obtain ⟨p,hp',y,e⟩ := pairs x
    refine ⟨p,hp',y,?_,e⟩
    intro u
    have w := win u
    have t : 0 ≤ g u p := by
      by_cases z : p = 0
      · simp [z]
      by_cases z' : p = u.val
      · exact le_of_eq (by rw [z',hz])
      exact (hp u p hp' z z').le
    have eq := congrArg (g u) e
    rw [map_add,map_add] at eq
    omega
  have fin : ∀ x, strict x → Hull (D J) x → x = q J := by
    intro x win h
    by_contra ne
    by_cases z : x = 0
    · have power : 2^5 ≤ 2^(5+Fintype.card J) := Nat.pow_le_pow_right (by decide) (by omega)
      have hcard : 0 < Nat.card (Contact J) := by rw [card_contacts]; omega
      obtain ⟨u⟩ := (Nat.card_pos_iff.mp hcard).1
      have w := win u
      simp [z] at w
    let u : Contact J := ⟨x,lattice_empty population x h,z,ne⟩
    exact (win u).ne' (hz u)
  have dom : ∀ x ∈ D J, forward a b c x ≤ forward a b c (q J) := by
    intro x hx i
    by_cases z : x = 0
    · rw [z,map_zero]
      exact ((reserve a b c 0 na nb (by simpa) q_mem q_ne).1 i).1.le
    exact ((reserve a b c 0 na nb (by simpa) hx z).1 i).2
  exact future _ population strict _ step fin _ dom

end Graviterra.Grids

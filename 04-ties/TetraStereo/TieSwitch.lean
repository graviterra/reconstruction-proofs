module
public import TetraStereo.TiePlane

/-!
# Graviterra · A four-word measurement of an irrational switch
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Ties.Switch
open Finset Capacity

def word (a b : ℕ) (j : Bool) := if j then b else a
def basis (i j : Bool) : ℝ :=
  if i then (if j then Real.sqrt 2 else 0) else (if j then 0 else 1)
def shorter (i j : Bool) : ℝ :=
  if i then basis true j else (if j then -1 else 1)
def probes : Finset (Bool → ℕ) := {word 1 0,word 0 1,word 2 1,word 1 2}
def resolves (n : ℕ) :=
  ∀ (J : Type) [Fintype J] (B : J → Bool → ℝ), Fintype.card J ≤ 2 →
    (∀ a b, a+b ≤ n → same B (pairMax basis) (word a b)) →
    ∃ e : Bool ≃ J, ∀ i, B (e i) = basis i
private theorem root_two (i j : ℕ) (hj : 0 < j) : (i : ℝ) ≠ j * Real.sqrt 2 := by
  let a := Real.sqrt 2
  have sq : a ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have non : 0 ≤ a := Real.sqrt_nonneg _
  have lo : 1 < a := by nlinarith
  have hi : a < 2 := by nlinarith
  change (i : ℝ) ≠ j * a
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    intro eq
    have jp : (0 : ℝ) < j := by exact_mod_cast hj
    have lower : (j : ℝ) < i := by rw [eq]; nlinarith
    have upper : (i : ℝ) < 2*j := by rw [eq]; nlinarith
    have ji : j < i := by exact_mod_cast lower
    have ij : i < 2*j := by exact_mod_cast upper
    apply ih (i-j) (by omega) (2*j-i) (by omega)
    rw [Nat.cast_sub ij.le,Nat.cast_sub ji.le]
    push_cast
    rw [eq]
    linear_combination -(j : ℝ) * sq

lemma read (x : Bool → ℝ) (a b : ℕ) :
    eval x (word a b) = (a:ℝ)*x false + b*x true := by
  simp [eval,word,add_comm]

lemma answer (a b : ℕ) :
    pairMax basis (word a b) = max (a:ℝ) (b*Real.sqrt 2) := by
  simp [pairMax,read,basis]

lemma range : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have h := Real.sq_sqrt (x := 2) zero_le_two
  have u := Real.sqrt_nonneg 2
  constructor <;> nlinarith only [h,u]

lemma four : Determines basis (pairMax basis) probes := by
  intro J _ B size h
  have x := h (word 1 0) (by simp [probes])
  have y := h (word 0 1) (by simp [probes])
  have u := h (word 2 1) (by simp [probes])
  have v := h (word 1 2) (by simp [probes])
  obtain ⟨lo,hi⟩ := range
  simp only [same,read,answer,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,
    one_mul,zero_mul,add_zero,zero_add,max_eq_left zero_le_one,
    max_eq_right (Real.sqrt_nonneg 2),max_eq_left hi.le,
    max_eq_right (show 1 ≤ 2 * Real.sqrt 2 by linarith)] at x y u v
  obtain ⟨a,ha⟩ := x.2
  obtain ⟨b,hb⟩ := y.2
  have a0 : B a true ≤ 0 := by linarith only [u.1 a,ha]
  have ne : a ≠ b := by intro e;rw [e] at a0;linarith only [a0,hb,lo]
  let f : Bool → J := fun i => if i then b else a
  have inj : Function.Injective f := by
    rintro (_|_) (_|_) e <;> simp [f,ne,Ne.symm ne] at *
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective f inj) size⟩
  have either (j : J) : j = a ∨ j = b := by
    obtain ⟨(_|_),rfl⟩ := bij.2 j
    · exact .inl rfl
    exact .inr rfl
  obtain ⟨j,hj⟩ := v.2
  have b0 : B b false = 0 := by
    rcases either j with e|e
    · rw [e] at hj
      linarith only [hj,ha,a0,lo]
    rw [e] at hj
    linarith only [hj,hb]
  obtain ⟨k,hk⟩ := u.2
  have a1 : B a true = 0 := by
    rcases either k with e|e
    · rw [e] at hk
      linarith only [hk,ha]
    rw [e] at hk
    linarith only [hk,hb,b0,hi]
  refine ⟨Equiv.ofBijective f bij,?_⟩
  rintro (_|_) <;> funext i <;> cases i
  · exact ha
  · exact a1
  · exact b0
  exact hb

lemma two (a b : ℕ) (size : a+b ≤ 2) : same shorter (pairMax basis) (word a b) := by
  rw [same,answer]
  constructor
  · rintro (_|_)
    · rw [read]
      change (a:ℝ)*1 + b*(-1:ℝ) ≤ _
      exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) b] : _ ≤ (a:ℝ)) (le_max_left _ _)
    rw [read]
    simpa only [shorter,basis,ite_true,Bool.false_eq_true,ite_false,mul_zero,zero_add]
      using le_max_right (a:ℝ) (b*Real.sqrt 2)
  by_cases z : b = 0
  · subst b
    exact ⟨false,by simp [read,shorter]⟩
  have u : (a:ℝ) ≤ 1 := by exact_mod_cast (show a ≤ 1 by omega)
  have y : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have s := mul_le_mul_of_nonneg_right y (Real.sqrt_nonneg 2)
  have l : (a:ℝ) ≤ b*Real.sqrt 2 := by linarith only [s,u,range.1]
  exact ⟨true,by simp [read,shorter,basis,max_eq_right l]⟩

theorem test :
    (∀ i j : ℕ, 0 < i + j → (i : ℝ) ≠ j * Real.sqrt 2) ∧
    Determines basis (pairMax basis) probes ∧
    (∀ a b, a+b ≤ 2 → same shorter (pairMax basis) (word a b)) ∧
    ∀ n, resolves n ↔ 3 ≤ n
    := by
  refine ⟨?_,four,two,?_⟩
  · intro i j h
    by_cases z : j = 0
    · subst j
      simpa using (show i ≠ 0 by omega)
    exact root_two i j (by omega)
  intro n
  constructor
  · intro h
    by_contra! small
    obtain ⟨e,g⟩ := h Bool shorter le_rfl (fun a b u => two a b (by omega))
    obtain ⟨i,hj⟩ := e.surjective false
    have bad := congrFun (g i) true
    rw [hj] at bad
    cases i <;> simp [shorter,basis] at bad
    linarith only [range.1,bad]
  intro big J _ B size h
  apply four J B size
  intro p hp
  simp only [probes,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> exact h _ _ (by omega)

#print axioms test
end Graviterra.Ties.Switch
end

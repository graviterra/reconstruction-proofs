module

public import TetraStereo.Replication.Bounds

public section
open Replication.GraphMargin
namespace Graviterra.Delay
open scoped Classical
universe u

theorem graph_margin (I : Type u) [Fintype I] [Nonempty I]
    (q : I → I → ℕ) (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0) :
    let counts (f a : I → ℕ) :=
      ∀ i, a i = 1 + ∑ j, if f j < f i then q i j * a j else 0
    let legal (J : Type u) [Fintype J] (g : I → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let uniform (J : Type u) (g : I → J → ℝ) :=
      ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ j, 0 < g i j → g i j = c
    let simplex (J : Type u) [Fintype J] : Set (J → ℝ) :=
      { p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 }
    ∃ f a : I → ℕ, Function.Injective f ∧ counts f a ∧
      (∀ t b : I → ℕ, Function.Injective t → counts t b → (∑ i, a i) ≤ ∑ i, b i) ∧
      let P := ∑ i, a i
      let g₀ (i j : I) : ℝ := (if i = j then 1 else 0) -
        (if f j < f i then (q i j : ℝ) else 0)
      let p₀ (j : I) := (a j : ℝ) / (P : ℝ)
      0 < P ∧ legal I g₀ ∧ uniform I g₀ ∧
      (∀ i, ∑ j, g₀ i j * (a j : ℝ) = 1) ∧
      (∀ w : I → ℕ, (∀ i, 0 < ∑ j, g₀ i j * (w j : ℝ)) → ∀ i, a i ≤ w i) ∧
      p₀ ∈ simplex I ∧
      (∀ i, ∑ j, g₀ i j * p₀ j = 1 / (P : ℝ)) ∧
      ∀ (J : Type u) [Fintype J] (g : I → J → ℝ), legal J g →
        (∀ p ∈ simplex J, ∀ δ : ℝ,
          (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ 1 / (P : ℝ)) ∧
        (∃ π ∈ simplex I, ∀ j, (∑ i, π i * g i j) ≤ 1 / (P : ℝ)) ∧
        (uniform J g → ∀ w : J → ℕ,
          (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → P ≤ ∑ j, w j) ∧
        (∀ (w : J → ℕ) (t : ℕ),
          (∀ i, (t : ℝ) ≤ ∑ j, g i j * (w j : ℝ)) → t * P ≤ ∑ j, w j) := by
  intro counts legal uniform simplex
  let G : Replication.GraphMargin.Graph I := ⟨q, symm, diag⟩
  obtain ⟨f, opt, dual⟩ := Replication.GraphMargin.graph_mixture.{u,u} G
  have recEq (t : I → ℕ) : counts t (paths G t) := by
    intro i
    rw [paths]
    apply congrArg (1 + ·)
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : t j < t i <;> simp [G, h]
  have minimal : ∀ t b : I → ℕ, Function.Injective t → counts t b →
      (∑ i, paths G f i) ≤ ∑ i, b i := by
    intro t b ht hb
    have same : paths G t = b := by
      funext i
      induction i using (measure t).wf.induction with
      | h i ih =>
        rw [recEq t i, hb i]
        apply congrArg (1 + ·)
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : t j < t i
        · rw [ite_eq_left e, ite_eq_left e, ih j e]
        · rw [ite_eq_right e, ite_eq_right e]
    rw [← same]
    exact opt.cheapest.2 t ht
  refine ⟨f, paths G f, opt.cheapest.1, recEq f, minimal, ?_⟩
  intro P g₀ p₀
  have hp : (P : ℝ) = weight G f := by simp [P, weight]
  have prob : p₀ = frequency G f := by
    funext j
    dsimp only [p₀, frequency]
    rw [hp]
  refine ⟨?_, ⟨opt.legal.cap, opt.legal.single, opt.legal.block⟩,
    uniform_gains G f, opt.word, opt.least, ?_, ?_, ?_⟩
  · have pos := opt.positive
    rw [← hp] at pos
    exact_mod_cast pos
  · rw [prob]
    exact opt.simplex
  · rw [prob, hp]
    exact opt.attains
  · intro J _ g hg
    have h : Legal G g := ⟨hg.1, hg.2.1, hg.2.2⟩
    rw [hp]
    exact ⟨opt.upper g h, dual g h, fun hu => delay_bound opt.cheapest g h hu,
      fun w t hw => by
        obtain ⟨f',opt',_,_,low⟩ := graph_extrema G
        calc
          _ ≤ t * ∑ i, paths G f' i := Nat.mul_le_mul_left _ (opt.cheapest.2 _ opt'.cheapest.1)
          _ ≤ ∑ j, w j := (low t).2 ⟨J,inferInstance,g,w,h,hw,rfl⟩⟩

end Graviterra.Delay

namespace Graviterra.Delay
open Finset
/-- Every legal experiment on this pentagon requires at least 28 letters.
The lower bound is attained by a five-letter alphabet. -/
theorem pentagon :
    let q : Fin 5 → Fin 5 → ℕ :=
      ![![0,2,0,0,3], ![2,0,5,0,0], ![0,5,0,3,0], ![0,0,3,0,4], ![3,0,0,4,0]]
    let legal (J : Type) [Fintype J] (g : Fin 5 → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    (∃ (g : Fin 5 → Fin 5 → ℝ) (w : Fin 5 → ℕ), legal (Fin 5) g ∧
      (∑ j, w j) = 28 ∧ ∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
    (∀ (J : Type) [Fintype J] (g : Fin 5 → J → ℝ), legal J g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → 28 ≤ ∑ j, w j) := by
  intro q legal
  obtain ⟨_,h,hg,tot⟩ := Pentagon.example_value
  refine ⟨⟨_,Pentagon.counts,⟨hg.cap,hg.single,hg.block⟩,h,tot⟩,?_⟩
  intro J _ g lg w hw
  exact Pentagon.lower g ⟨lg.1,lg.2.1,lg.2.2⟩ w hw

end Graviterra.Delay

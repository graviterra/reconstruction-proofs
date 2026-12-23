module
public import TetraStereo.Actual
public import TetraStereo.Active
public import TetraStereo.Anti
public import TetraStereo.Partition

@[expose] public section
/-!
# Graviterra · A direct proof of the two sharp lower envelopes
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ties
open Finset Graviterra.Cyclic Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
set_option maxHeartbeats 1000000

omit [Nontrivial D] in
theorem sparse_rank_coefficients (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (x c : D → ℝ)
    (hx : ∀ u : D → ℝ, (∀ w ∈ Q, w ≠ 0 → eval x w = G w → eval u w = 0) → u = 0) :
    ∃ y : ↥Q → ℝ, (∑ w : Q, y w • vector w.val) = c ∧ (Finset.univ.filter (fun w => y w ≠ 0)).card ≤ Fintype.card D ∧
      ∀ w, y w ≠ 0 → w.val ≠ 0 ∧ eval x w.val = G w.val := by
  exact sparse_rank G Q x c hx

omit [Nontrivial D] in
theorem sparse_coefficients (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (x c : D → ℝ)
    (hx : x ∈ ({y : D → ℝ | ∀ w ∈ Q, eval y w ≤ G w} : Set _).extremePoints ℝ) :
    ∃ y : ↥Q → ℝ, (∑ w : Q, y w • vector w.val) = c ∧ (Finset.univ.filter (fun w => y w ≠ 0)).card ≤ Fintype.card D ∧
      ∀ w, y w ≠ 0 → eval x w.val = G w.val := by
  exact sparse G Q x c hx

/-- The unused unit in the bound comes from a solution to the reversed
constraints. Only the nonzero rows are reversed. -/
theorem word_bound (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : 2 ≤ V.card) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    V.card+1 ≤ F (Fintype.card D) Q.card := by
  obtain ⟨c,z₀,_,_,_,inj,big,rev,span,_⟩ := anti_positive G Q V ne vertices
  let q := fun i : V => ∑ j, c j * i.val j
  let qz := ∑ j, c j * z₀ j
  let A := fun (i : V) (k : Q) => eval i.val k.val
  let Z := fun k : Q => eval z₀ k.val
  let b := fun k : Q => if k.val = 0 then 0 else G k.val
  have onto : Function.Surjective (U Q) := by
    intro r
    obtain ⟨z,h,_,_⟩ := sparse_rank G Q z₀ r span
    exact ⟨z,h⟩
  choose v eq cost hits using fun i : V => sparse G Q i.val c (vertices i.property)
  obtain ⟨z,hz,_,hitz⟩ := sparse_rank G Q z₀ c span
  have below (i k) : A i k ≤ b k := by
    by_cases e : k.val = 0
    · simp [A,b,e,eval]
    exact (vertices i.property).1 k.val k.property |>.trans_eq (ite_eq_right e).symm
  have above (_ : true = true) (k) : b k ≤ Z k := by
    by_cases e : k.val = 0
    · simp [Z,b,e,eval]
    exact (ite_eq_right e).trans_le (rev _ k.property e)
  have act (i k) (h : v i k ≠ 0) : A i k = b k := by
    by_cases e : k.val = 0
    · simp [A,b,e,eval]
    exact (hits i k h).trans (ite_eq_right e).symm
  have opp (_ : true = true) (k) (h : z k ≠ 0) : Z k = b k :=
    (hitz k h).2.trans (ite_eq_right (hitz k h).1).symm
  have formula (i : V) (x : D → ℝ) :
      (∑ j, c j * x j) = ∑ w : Q, v i w * eval x w.val := by
    rw [←eval_U,eq]
  obtain ⟨pos,neg,extra⟩ := triangular true A b v q Z z qz below above act opp
    (fun i j => formula i j.val) (fun i => formula i z₀) (fun _ i => big _ i.property)
  have h := fiber_count true (Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›)
    _ onto c q inj v eq cost z (fun _ => hz) pos neg extra
  simpa only [Fintype.card_coe,show true.toNat = 1 by decide] using h

variable {I : Type} [Fintype I] [Nonempty I]

theorem exact_minima :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (min (Fintype.card I * Fintype.card D) (Fintype.card I + threshold (Fintype.card D) (Fintype.card I))) := by
  exact cyclic_minima word_bound

#print axioms word_bound
#print axioms exact_minima
end Graviterra.Ties
end


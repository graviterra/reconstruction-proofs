module
public import TetraStereo.CutExamples
import Mathlib.Tactic.FinCases

/-!
# Graviterra · The four-row counterexample to simultaneous splitting
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v


set_option maxHeartbeats 2000000 in
theorem cyclic :
    let q : Fin 4 → Fin 4 → ℕ := ![![0,4,1,1],![4,0,0,1],![1,0,0,1],![1,1,1,0]]
    let g : Fin 4 → Fin 5 → ℤ :=
      ![![352,22,-88,-22,-1],![-1056,0,352,0,-1],![-352,0,0,352,-1],![-352,-352,-352,-352,352]]
    let w : Fin 5 → ℕ := ![1,3,4,2,11]
    let S : Fin 4 → Bool := ![true,true,true,false]
    let H : Fin 4 → ℕ := ![4,4,2,11]
    let x : Fin 4 → ℕ := ![1,5,2,9]
    let y : Fin 4 → ℕ := ![6,1,1,9]
    Table 352 q g w ![11,341,341,352] ∧
    Packed g w S H ∧ Packed g w (fun _ => true) H ∧
    charge q S H 3 = H 3 ∧
    (0 < q 0 1 ∧ 0 < q 1 3 ∧ 0 < q 3 0) ∧
    (∀ i k, S i = true → S k = true → 0 < q i k → i = 0 ∨ k = 0) ∧
    (∀ i, i ≠ 3 → (∃ j, 0 < g i j ∧ g 3 j < 0) ∧ (∃ j, 0 < g 3 j ∧ g i j < 0)) ∧
    counts q ![0,1,2,3] x ∧ counts q ![2,0,1,3] y ∧
    (∀ i, 3 * x i + y i = ![9,16,7,36] i ∧ 3 * x i + y i ≤ 4 * H i) ∧
    ¬ ∃ d : Fin 4 → Fin 4 → ℕ,
      let X (i : Fin 4) := 1 + ∑ j, d i j
      (∀ i, d i i = 0) ∧ (∀ i, X i ≤ H i) ∧
      ∀ i j, i ≠ j → q i j ≤ d i j / (X j - d j i) + d j i / (X i - d i j) := by
  intro q g w S H x y
  refine ⟨?_,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    ?_,?_,by decide +kernel,?_⟩

  · apply table_of_integral <;> try decide +kernel
    intro i k ne v len
    fin_cases i <;> fin_cases k <;> first | exact (ne rfl).elim |
      (norm_num [g,q,Fin.sum_univ_succ] at len ⊢; omega)

  · intro i
    constructor
    · fin_cases i
      · exact ⟨![1,3,0,0,0],by decide +kernel⟩
      · exact ⟨![0,0,4,0,0],by decide +kernel⟩
      · exact ⟨![0,0,0,2,0],by decide +kernel⟩
      · exact ⟨![0,0,0,0,11],by decide +kernel⟩
    intro u bound lt
    have b0 := bound 0
    have b1 := bound 1
    have b2 := bound 2
    have b3 := bound 3
    have b4 := bound 4
    fin_cases i <;> norm_num [avail,debt,g,w,S,H,Fin.sum_univ_succ] at b0 b1 b2 b3 b4 lt ⊢ <;> first | omega | (have b : u 0 ≤ 1 := b0; omega)

  · intro i
    constructor
    · fin_cases i
      · exact ⟨![1,3,0,0,0],by decide +kernel⟩
      · exact ⟨![0,0,4,0,0],by decide +kernel⟩
      · exact ⟨![0,0,0,2,0],by decide +kernel⟩
      · exact ⟨![0,0,0,0,11],by decide +kernel⟩
    intro u bound lt
    have b0 := bound 0
    have b1 := bound 1
    have b2 := bound 2
    have b3 := bound 3
    have b4 := bound 4
    fin_cases i <;> norm_num [avail,debt,g,w,S,H,Fin.sum_univ_succ] at b0 b1 b2 b3 b4 lt ⊢ <;> first | omega | (have b : u 0 ≤ 1 := b0; omega)

  · unfold counts Function.Injective
    decide +kernel
  · unfold counts Function.Injective
    decide +kernel
  rintro ⟨d, diag, budget, edge⟩
  have C := budget 0
  have A := budget 1
  have B := budget 2
  have ca := edge 0 1 (by decide)
  have cb := edge 0 2 (by decide)
  norm_num [Fin.sum_univ_succ,diag,H,q] at C A B ca cb
  have e1 : 4 ≤ d 0 1 + d 1 0 / (1 + d 0 2 + d 0 3) := by
    have den : 1 + (d 0 1 + (d 0 2 + d 0 3)) - d 0 1 = 1 + d 0 2 + d 0 3 := by omega
    rw [den] at ca
    exact ca.trans (Nat.add_le_add_right (Nat.div_le_self _ _) _)
  have e2 : 1 ≤ d 0 2 + d 2 0 / (1 + d 0 1 + d 0 3) := by
    have den : 1 + (d 0 1 + (d 0 2 + d 0 3)) - d 0 2 = 1 + d 0 1 + d 0 3 := by omega
    rw [den] at cb
    exact cb.trans (Nat.add_le_add_right (Nat.div_le_self _ _) _)
  have p : 1 ≤ d 0 1 := by
    have := Nat.div_le_self (d 1 0) (1 + d 0 2 + d 0 3)
    omega
  have low : d 2 0 / (1 + d 0 1 + d 0 3) < 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have high : d 1 0 / (1 + d 0 2 + d 0 3) < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

#print axioms cyclic

end Graviterra.Delay.Prefix

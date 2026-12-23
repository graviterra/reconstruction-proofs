module
public import TetraStereo.Orbits
public import TetraStereo.Bounds
public import TetraStereo.BoundRoots

/-!
# Graviterra · Four-probe extrema at budgets eight through eleven
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The 13 two-omission roots at budget eight and the four single-omission
roots at each subsequent budget cover all relevant cases up to coordinate
permutation. The certified integer score tables attain the resulting bounds.
-/

@[expose] public section
namespace Graviterra.Four
open Graviterra.Uniform

private theorem cover8 :
    ∀ i j : Fin 16, 0 < i.val → i.val < j.val → covers roots8 i.val j.val := by
  decide +kernel

private theorem cover9 :
    ∀ i : Fin 16, 0 < i.val → covers roots9 i.val i.val := by
  decide +kernel

theorem upper_eight : H 4 8 ≤ 12 := by
  apply two_missing cover8
  intro t ht
  simp only [roots8,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ub_8_1_2
  · exact ub_8_1_3
  · exact ub_8_1_6
  · exact ub_8_1_7
  · exact ub_8_1_14
  · exact ub_8_1_15
  · exact ub_8_3_5
  · exact ub_8_3_7
  · exact ub_8_3_12
  · exact ub_8_3_13
  · exact ub_8_3_15
  · exact ub_8_7_11
  · exact ub_8_7_15

theorem at_eight : J 4 8 = 12 ∧ H 4 8 = 12 := by
  have u := upper_eight
  have l := witnessed.2.2.2.2.2.2.2.1
  have j := (upper 4 8).1
  omega

theorem upper_nine : H 4 9 ≤ 13 := by
  apply one_missing cover9
  intro t ht
  simp only [roots9,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ub_9_1_1
  · exact ub_9_3_3
  · exact ub_9_7_7
  · exact ub_9_15_15

theorem at_nine : J 4 9 = 13 ∧ H 4 9 = 13 := by
  have u := upper_nine
  have l := witnessed.2.2.2.2.2.2.2.2.1
  have j := (upper 4 9).1
  omega

theorem upper_ten : H 4 10 ≤ 13 := by
  apply one_missing cover9
  intro t ht
  simp only [roots9,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ub_10_1_1
  · exact ub_10_3_3
  · exact ub_10_7_7
  · exact ub_10_15_15

theorem at_ten : J 4 10 = 13 ∧ H 4 10 = 13 := by
  have u := upper_ten
  have l := witnessed.2.2.2.2.2.2.2.2.2.1
  have j := (upper 4 10).1
  omega

theorem upper_eleven : H 4 11 ≤ 13 := by
  apply one_missing cover9
  intro t ht
  simp only [roots9,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ub_11_1_1
  · exact ub_11_3_3
  · exact ub_11_7_7
  · exact ub_11_15_15

theorem at_eleven : J 4 11 = 13 ∧ H 4 11 = 13 := by
  have u := upper_eleven
  have l := witnessed.2.2.2.2.2.2.2.2.2.2
  have j := (upper 4 11).1
  omega

theorem all_four :
    (J 4 8 = 12 ∧ H 4 8 = 12) ∧ (J 4 9 = 13 ∧ H 4 9 = 13) ∧
    (J 4 10 = 13 ∧ H 4 10 = 13) ∧ (J 4 11 = 13 ∧ H 4 11 = 13) := by
  exact ⟨at_eight,at_nine,at_ten,at_eleven⟩

#print axioms upper_eight
#print axioms at_eight
#print axioms upper_nine
#print axioms at_nine
#print axioms upper_ten
#print axioms at_ten
#print axioms upper_eleven
#print axioms at_eleven
#print axioms all_four
end Graviterra.Four

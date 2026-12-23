module
public import TetraStereo.Additive
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Graviterra · The five-label example and the forced point (3,5)
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Label 0 is the root. Labels 1, 2, 3 and 4 denote A, B, C and D.
-/

namespace Graviterra.Opening
open Finset

def totals (a b c : ℕ) : Fin 5 → ℤ :=
  ![0, (a:ℤ) - 3*b - 3*c, -(a:ℤ) + 2*b - 3*c,
    -(a:ℤ) - 3*b + 2*c, -3*(a:ℤ) + b + c]

def Generates (N : ℕ) (S : Finset (Fin 5)) : Prop :=
  ∀ a b c : ℕ, 0 < a+b+c → a+b+c ≤ N → ∀ i, ∃ j ∈ S, totals a b c i ≤ totals a b c j

def First (N : ℕ) (S : Finset (Fin 5)) : Prop :=
  Generates N S ∧ ∀ T, Generates N T → S ⊆ T

def Strict (a b c : ℕ) (i : Fin 5) : Prop :=
  ∀ j, j ≠ i → totals a b c j < totals a b c i

theorem opening_witnesses :
    Strict 1 0 0 1 ∧ Strict 0 1 0 2 ∧ Strict 0 0 1 3 ∧ Strict 1 1 1 0 ∧
    totals 1 1 1 = ![0,-5,-2,-2,-1] ∧
    ∀ i : Fin 5, i ≠ 0 → ∃ a b c : ℕ, 0 < a+b+c ∧ a+b+c ≤ 2 ∧
      0 < totals a b c i ∧ ∀ j, j ≠ 0 → j ≠ i → totals a b c j < 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Strict; decide
  · unfold Strict; decide
  · unfold Strict; decide
  · unfold Strict; decide
  · funext i; fin_cases i <;> decide
  intro i ne
  fin_cases i
  · exact (ne rfl).elim
  · exact ⟨1,0,0,by decide⟩
  · exact ⟨1,1,0,by decide⟩
  · exact ⟨1,0,1,by decide⟩
  · exact ⟨0,1,1,by decide⟩

theorem opening_hidden :
    (∀ a b c : ℕ, a+b+c = 1 → 0 < totals a b c 1 ∨ 0 < totals a b c 4) ∧
    (∀ a b c : ℕ, 0 < a+b+c → a+b+c ≤ 2 →
      ∃ i : Fin 5, i ≠ 0 ∧ 0 < totals a b c i) := by
  constructor
  · intro a b c h
    simp [totals]
    omega
  intro a b c h le
  have claim : ∀ x y z : Fin 3, 0 < x.val+y.val+z.val → x.val+y.val+z.val ≤ 2 →
      ∃ i : Fin 5, i ≠ 0 ∧ 0 < totals x.val y.val z.val i := by decide
  exact claim ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ h le

lemma required {N : ℕ} {T : Finset (Fin 5)} (gen : Generates N T) {i : Fin 5} {a b c : ℕ}
    (pos : 0 < a+b+c) (old : a+b+c ≤ N) (strict : Strict a b c i) : i ∈ T := by
  obtain ⟨j,hj,h⟩ := gen a b c pos old i
  exact (show j = i from Classical.byContradiction fun ne => (strict _ ne).not_ge h) ▸ hj

theorem generators :
    First 1 {1,2,3} ∧ First 2 {1,2,3,4} ∧ ∀ N : ℕ, 3 ≤ N → First N univ := by
  obtain ⟨ha,hb,hc,hr,_,_⟩ := opening_witnesses
  have hd : Strict 0 1 1 4 := by unfold Strict; decide
  have req {N} {T} (h : Generates N T) (le : 1 ≤ N) : {1,2,3} ⊆ T := by
    simpa [Finset.insert_subset_iff] using (show 1 ∈ T ∧ 2 ∈ T ∧ 3 ∈ T from
      ⟨required h (by decide) le ha,required h (by decide) le hb,required h (by decide) le hc⟩)
  refine ⟨⟨?_,fun _ h => req h le_rfl⟩,⟨?_,?_⟩,?_⟩
  · intro a b c pos le i
    have claim : ∀ x y z : Fin 2, 0 < x.val+y.val+z.val → x.val+y.val+z.val ≤ 1 →
        ∀ k : Fin 5, ∃ j : Fin 5, j ∈ ({1,2,3} : Finset (Fin 5)) ∧
          totals x.val y.val z.val k ≤ totals x.val y.val z.val j := by decide
    exact claim ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ pos le i
  · intro a b c pos le i
    have mem : ∀ k : Fin 5, k ≠ 0 → k ∈ ({1,2,3,4} : Finset (Fin 5)) := by decide
    by_cases hz : i = 0
    · obtain ⟨k,nk,hk⟩ := opening_hidden.2 a b c pos le
      subst i
      exact ⟨k,mem _ nk,hk.le⟩
    exact ⟨i,mem _ hz,le_rfl⟩
  · intro T gen
    have ht := req gen (by decide)
    have hd' := required gen (by decide) (by decide) hd
    simp [Finset.insert_subset_iff] at ht ⊢
    exact ⟨ht.1,ht.2.1,ht.2.2,hd'⟩
  intro N hn
  refine ⟨fun _ _ _ _ _ i => ⟨i,mem_univ _,le_rfl⟩,?_⟩
  intro T gen i _
  fin_cases i
  · exact required gen (by decide) hn hr
  · exact required gen (by decide) (by omega) ha
  · exact required gen (by decide) (by omega) hb
  · exact required gen (by decide) (by omega) hc
  · exact required gen (by decide) (by omega) hd

theorem forced_three_five (S : Set (ℝ × ℝ))
    (bounds : ∀ x ∈ S, x.1 ≤ 3 ∧ x.2 ≤ 5) (sum : ∃ x ∈ S, x.1 + x.2 = 8) :
    ((3,5) : ℝ × ℝ) ∈ S := by
  obtain ⟨⟨u,v⟩,h,e⟩ := sum
  obtain ⟨hu,hv⟩ := bounds _ h
  change u + v = 8 at e
  change u ≤ 3 at hu
  change v ≤ 5 at hv
  have eu : u = 3 := by linarith
  have ev : v = 5 := by linarith
  rwa [← eu,← ev]

end Graviterra.Opening

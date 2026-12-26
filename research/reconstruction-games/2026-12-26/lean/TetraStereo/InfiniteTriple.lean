module
public import TetraStereo.InfiniteThree
/-! # Graviterra · Profile and cost inequalities for the three-layer menu

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace Triple
variable {r q : ℕ}

theorem step {S U : Finset I} (he : remain P N S = U) (h : Profile P N U p)
    (hm : 0 < m) (hc : S.card = m+U.card) : Profile P N S (m::p) := by
  have e : (front P N S).card = m := by rw [front_eq,he,hc];omega
  exact e ▸ Profile.step (by rw [←card_pos,e];exact hm) (by rw [he];exact h)

theorem layers (hr : 0 < r) (hq : 0 < q) : (deck r hq).layers [q,r,1] := by
  let t : Fin q := ⟨0,hq⟩
  let a : Fin r := ⟨0,hr⟩
  let e : Option (Fin r) ↪ Row r q := ⟨Sum.inr,Sum.inr_injective⟩
  let S := univ.map e
  let U : Finset (Row r q) := {Sum.inr none}
  have h₁ : remain gain loss (univ : Finset (Row r q)) = S := by
    ext x
    rw [kept]
    rcases x with i|(_|b)
    · simp [S,e];exact ⟨none,rfl,by simp [Harm,loss]⟩
    · refine iff_of_true ⟨mem_univ _,?_⟩ (mem_map.mpr ⟨none,mem_univ _,rfl⟩)
      rintro (_|(_|⟨i,j⟩)) h
      · simp [gain] at h
      · exact ⟨Sum.inl t,mem_univ _,by simp [loss]⟩
      · exact ⟨Sum.inl i,mem_univ _,rfl⟩
    · refine iff_of_true ⟨mem_univ _,?_⟩ (mem_map.mpr ⟨some b,mem_univ _,rfl⟩)
      rintro (_|(_|⟨i,j⟩)) h
      · simp [gain] at h
      · exact ⟨Sum.inl t,mem_univ _,by simp [loss]⟩
      · exact ⟨Sum.inl i,mem_univ _,rfl⟩
  have h₂ : remain gain loss S = U := by
    ext x
    rw [kept]
    rcases x with i|(_|b)
    · simp [S,e,U]
    · refine iff_of_true ⟨mem_map.mpr ⟨none,mem_univ _,rfl⟩,?_⟩ (mem_singleton_self _)
      rintro (_|(_|⟨i,j⟩)) h
      · simp [gain] at h
      · exact ⟨Sum.inr (some a),mem_map.mpr ⟨some a,mem_univ _,rfl⟩,by simp [loss]⟩
      · simp [gain] at h
    · simp [U,S,e]
      exact ⟨some (some (t,b)),Or.inr rfl,by simp [Harm,loss]⟩
  have h₃ : remain gain loss U = ∅ := by
    ext x
    rw [kept]
    simp [U]
    exact fun h => by subst x; exact ⟨some none,rfl,by simp [Harm,loss]⟩
  exact step h₁ (step h₂ (step h₃ .end' zero_lt_one (by simp [U])) hr
    (by simp [S,U])) hq (by simp [S,Row])

theorem split (x : Col r q → ℕ) (l : ℕ) :
    (∀ a, 1 ≤ ∑ j, (x j:ℝ)*rowGap gain loss l a j) ↔
    1 ≤ x (some none) ∧
    (∀ b, 1+l*x (some none) ≤ ∑ a, x (some (some (a,b)))) ∧
    (∀ a, 1+l*x (some none)+(l+1)*∑ b, x (some (some (a,b))) ≤
      x none + ∑ i, ∑ j, x (some (some (i,j)))) := by
  let v := fun a => ∑ j, (x j:ℝ)*rowGap gain loss l a j
  have h₁ : v (.inr none) = x (some none) := by
    simp [v,Fintype.sum_option,rowGap,gain,loss]
  have h₂ (b) : v (.inr (some b)) = (∑ a, (x (some (some (a,b))):ℝ))-l*x (some none) := by
    simp [v,Fintype.sum_option,Fintype.sum_prod_type,rowGap,gain,loss,mul_ite]
    ring
  have h₃ (a) : v (.inl a) = x none - (l:ℝ)*x (some none) +
      (∑ i, ∑ j, (x (some (some (i,j))):ℝ)) - (l+1:ℝ)*∑ b, x (some (some (a,b))) := by
    have e (i : Fin q) (j : Fin r) :
        (x (some (some (i,j))):ℝ)*rowGap gain loss l (Sum.inl a) (some (some (i,j))) =
          x (some (some (i,j))) - (if a=i then (l+1:ℝ)*x (some (some (i,j))) else 0) := by
      by_cases h : a=i <;> simp [rowGap,gain,loss,h];ring
    unfold v;rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_prod_type]
    simp only [e,sum_sub_distrib]
    simp [rowGap,gain,loss,←mul_sum];ring
  change (∀ a, 1 ≤ v a) ↔ _
  rw [Sum.forall,Option.forall]
  have h₄ (a) : 1 ≤ v (.inl a) ↔
      1+l*x (some none)+(l+1)*∑ b, x (some (some (a,b))) ≤
      x none + ∑ i, ∑ j, x (some (some (i,j))) := by
    rw [h₃,sub_add_eq_add_sub,sub_sub,le_sub_iff_add_le,←add_assoc]
    norm_cast
  have h₅ (b) : 1 ≤ v (.inr (some b)) ↔
      1+l*x (some none) ≤ ∑ a, x (some (some (a,b))) := by
    rw [h₂,le_sub_iff_add_le];norm_cast
  simp only [h₁,h₄,h₅]
  norm_cast
  tauto

end Triple
end Graviterra.Capped.Depth

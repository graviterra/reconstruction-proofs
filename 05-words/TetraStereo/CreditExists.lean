module

public import TetraStereo.Kakutani
public import TetraStereo.Credit
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Fintype.Pi

/-!
# Graviterra · Existence of simultaneous probability credits
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Apply Kakutani on distributions on the finite set of rank tables.
A table can receive mass only when it orders the incoming probabilities
weakly decreasingly. Each table contributes one fixed feasible response.
-/

set_option linter.deprecated false
open Finset
noncomputable section
namespace Graviterra.Delay

private lemma sortRanks {I : Type*} [Fintype I] (x : I → ℝ) :
    ∃ r : I → Fin (Fintype.card I + 1), Function.Injective r ∧
    ∀ j k, r j < r k → x k ≤ x j := by
  classical
  let e := Fintype.equivFin I
  let L (i j : I) := x j < x i ∨ (x j = x i ∧ e i < e j)
  have irr (i : I) : ¬ L i i := by simp [L]
  have trans {i j k : I} (a : L i j) (b : L j k) : L i k := by
    rcases a with a|⟨a,h⟩ <;> rcases b with b|⟨b,g⟩
    · exact Or.inl (b.trans a)
    · exact Or.inl (b.trans_lt a)
    · exact Or.inl (b.trans_eq a)
    · exact Or.inr ⟨b.trans a,h.trans g⟩
  let U (j : I) := univ.filter fun i => L i j
  let r (j : I) : Fin (Fintype.card I+1) := ⟨(U j).card,Nat.lt_succ_of_le (card_le_univ _)⟩
  have strict {i j : I} (h : L i j) : r i < r j := by
    apply Fin.mk_lt_mk.mpr
    apply card_lt_card
    refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,trans (mem_filter.mp hk).2 h⟩,?_⟩
    intro bad
    exact irr i (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ i,h⟩))).2
  refine ⟨r,?_,fun j k h => le_of_not_gt fun gt => h.not_ge (strict (i:=k) (j:=j) (Or.inl gt)).le⟩
  intro i j eq
  rcases lt_trichotomy (x j) (x i) with lt|a|gt
  · exact ((strict (i:=i) (j:=j) (Or.inl lt)).ne eq).elim
  · rcases lt_trichotomy (e i) (e j) with lt|eq'|gt
    · exact ((strict (i:=i) (j:=j) (Or.inr ⟨a,lt⟩)).ne eq).elim
    · exact e.injective eq'
    · exact ((strict (i:=j) (j:=i) (Or.inr ⟨a.symm,gt⟩)).ne eq.symm).elim
  · exact ((strict (i:=j) (j:=i) (Or.inl gt)).ne eq.symm).elim

private lemma support_fixed {Z : Type*} [Fintype Z] [Nonempty Z]
    (s : Z → Set (stdSimplex ℝ Z)) (closed : ∀ z, IsClosed (s z))
    (some : ∀ x, ∃ z, x ∈ s z) :
    ∃ m : stdSimplex ℝ Z, ∀ z, m.val z = 0 ∨ m ∈ s z := by
  classical
  let f := fun x : stdSimplex ℝ Z => {m : Z → ℝ | m ∈ stdSimplex ℝ Z ∧
    ∀ z, m z = 0 ∨ x ∈ s z}
  have cg : closedGraph f := by
    change IsClosed {p : stdSimplex ℝ Z × (Z → ℝ) | p.2 ∈ stdSimplex ℝ Z ∧
      ∀ z, p.2 z = 0 ∨ p.1 ∈ s z}
    have a : IsClosed {p : stdSimplex ℝ Z × (Z → ℝ) | p.2 ∈ stdSimplex ℝ Z} :=
      (isClosed_stdSimplex ℝ Z).preimage continuous_snd
    refine a.inter (s₂ := {p : stdSimplex ℝ Z × (Z → ℝ) | ∀ z, p.2 z = 0 ∨ p.1 ∈ s z}) ?_
    rw [Set.setOf_forall]
    refine isClosed_iInter fun z => ?_
    have b : IsClosed {p : stdSimplex ℝ Z × (Z → ℝ) | p.2 z = 0} :=
      isClosed_eq ((continuous_apply z).comp continuous_snd) continuous_const
    have c : IsClosed {p : stdSimplex ℝ Z × (Z → ℝ) | p.1 ∈ s z} :=
      (closed z).preimage continuous_fst
    exact b.union c
  have prop (x : stdSimplex ℝ Z) :
      f x ⊆ stdSimplex ℝ Z ∧ Convex ℝ (f x) ∧ (f x).Nonempty := by
    refine ⟨fun _ h => h.1,?_,?_⟩
    · intro a ha b hb c d hc hd sum
      refine ⟨convex_stdSimplex ℝ Z ha.1 hb.1 hc hd sum,?_⟩
      intro z
      by_cases h : x ∈ s z
      · exact Or.inr h
      exact Or.inl (by simp [(ha.2 z).resolve_right h,(hb.2 z).resolve_right h])
    · obtain ⟨z,h⟩ := some x
      refine ⟨_,single_mem_stdSimplex ℝ z,?_⟩
      intro u
      by_cases e : u = z
      · exact Or.inr (e.symm ▸ h)
      exact Or.inl (by simp [e])
  obtain ⟨x,hx⟩ := kakutani_fixed_point (stdSimplex ℝ Z) (convex_stdSimplex ℝ Z)
    (isCompact_stdSimplex ℝ Z) ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary Z)⟩ f cg prop
  exact ⟨x,hx.2⟩

/-- The integer split inequalities alone supply all local probability
credits. No a priori compatible response or fixed point is required. -/
public theorem exists_credit {I : Type*} [Fintype I] [DecidableEq I]
    (q : I → I → ℕ) (F : I → Finset I → ℕ)
    (positive : ∀ i U, 0 < F i U) (mono : ∀ i, Monotone (F i))
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (floors : ∀ i j, i ≠ j → ∀ U V : Finset I, j ∉ U → i ∉ V →
      q i j ≤ (F i (insert j U) - F i U) / F j V + (F j (insert i V) - F j V) / F i U) :
    ∃ p : I → I → ℝ, (∀ i j, 0 ≤ p i j) ∧ (∀ i j, p i j + p j i = 1) ∧
    let H := fun i j => univ.filter fun k => 1 - p i j < p k i
    let A := fun i j => F i (H i j)
    ((∀ i j, (F i ∅:ℝ) + (∑ k, if 1 - p i j < p k i
      then (q k i:ℝ) * (p k i * A k i) else 0) ≤ A i j) ∧
     (∀ i, (F i ∅:ℝ) + (∑ k, (q k i:ℝ) * (p k i * A k i)) ≤ F i univ) ∧
     (∀ k i j, 0 < q k i → 0 < p k i → 1 - p i j < p k i → A k i < A i j)) := by
  classical
  let Z := {r : I → I → Fin (Fintype.card I+1) // ∀ i, Function.Injective (r i)}
  let r (z : Z) (i j : I) := (z.val i j).val
  let S (z : Z) (i j : I) := univ.filter fun k => r z i k < r z i j
  have inj (z : Z) (i : I) : Function.Injective (r z i) :=
    fun _ _ e => z.property i (Fin.ext e)
  have order (p : I → I → ℝ) : ∃ z : Z, ∀ i j k, r z i j < r z i k → p k i ≤ p j i := by
    choose v hv using fun i => sortRanks (fun k => p k i)
    exact ⟨⟨v,fun i => (hv i).1⟩,fun i => (hv i).2⟩
  have : Nonempty Z := ⟨(order 0).choose⟩
  have out (z : Z) (i j : I) : j ∉ S z i j :=
    fun h => lt_irrefl _ (mem_filter.mp h).2
  choose d hd using fun z => response_box q F (S z) symm diag (out z) floors
  let P (m : stdSimplex ℝ Z) (i j : I) := ∑ z, m.val z * d z i j
  have cont (i j : I) : Continuous (fun m => P m i j) := by
    exact continuous_finsetSum _ fun z _ =>
      ((continuous_apply z).comp continuous_subtype_val).mul continuous_const
  let s (z : Z) := {m : stdSimplex ℝ Z |
    ∀ i j k, r z i j < r z i k → P m k i ≤ P m j i}
  have closed (z : Z) : IsClosed (s z) := by
    unfold s
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro j
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro k
    by_cases h : r z i j < r z i k
    · simp only [h,true_implies]
      exact isClosed_le (cont k i) (cont j i)
    · simp [h]
  obtain ⟨m,hm⟩ := support_fixed s closed (fun x => order (P x))
  let p := P m
  have opposite (i j : I) : p i j + p j i = 1 := by
    unfold p P
    rw [← sum_add_distrib]
    exact (sum_congr rfl (fun z _ => by rw [← mul_add,(hd z).2.1 i j,mul_one])).trans m.property.2
  refine ⟨p,fun i j => sum_nonneg fun z _ => mul_nonneg (m.property.1 z) ((hd z).1 i j),opposite,?_⟩
  obtain ⟨fallback,legal⟩ := order p
  let active (z : Z) := if m.val z = 0 then fallback else z
  have compatible (z : Z) (i j k : I) : r (active z) i j < r (active z) i k → p k i ≤ p j i := by
    by_cases h : m.val z = 0
    · simpa only [active,h,ite_true] using legal i j k
    · simpa only [active,h,ite_false] using ((hm z).resolve_left h) i j k
  have fixed (i j : I) : ∑ z, m.val z * d (active z) i j = p i j := by
    apply sum_congr rfl
    intro z _
    by_cases h : m.val z = 0 <;> simp [h,active]
  exact fixed_credit q F positive mono p opposite m.val (fun z => r (active z))
    (fun z => d (active z)) m.property.1 m.property.2 (fun z => inj (active z))
      compatible fixed (fun z => (hd (active z)).2.2)

#print axioms exists_credit

end Graviterra.Delay
end

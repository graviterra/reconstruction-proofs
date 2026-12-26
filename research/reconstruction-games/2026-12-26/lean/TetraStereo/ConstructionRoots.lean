module
public import TetraStereo.ConstructionAssignment
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-! Graviterra • enumerate the roots and certify the nonzero real trace after shifting. -/
open Polynomial
open scoped ComplexConjugate
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

abbrev overC (p : ℚ[X]) : ℂ[X] := p.map (algebraMap ℚ ℂ)

theorem overC_aeval (p : ℚ[X]) (x : ℂ) : (overC p).eval x = aeval x p := by
  rw [overC,eval_map,aeval_def]

theorem eval_conj (p : ℚ[X]) (x : ℂ) :
    (overC p).eval (conj x) = conj ((overC p).eval x) := by
  simp [aeval_eq_sum_range,Algebra.smul_def]

theorem eval_real (p : ℚ[X]) (α : ℝ) :
    (overC p).eval (α:ℂ) = ((aeval α p : ℝ) : ℂ) := by
  simp [aeval_eq_sum_range,Algebra.smul_def]

theorem root_recurrence (p : ℚ[X]) (hp : p.Monic) (hd : p.natDegree = n+1)
    (x : ℂ) (hx : (overC p).eval x = 0) :
    x^(n+1) = ∑ i : Fin (n+1), ((-p.coeff i.val : ℚ) : ℂ) * x^i.val := by
  have hm : (overC p).Monic := hp.map _
  have hdeg : (overC p).natDegree = n+1 := by simpa [overC] using hd
  rw [monic_expansion hm hdeg] at hx
  simp [overC,coeff_map] at hx
  simp [Finset.sum_neg_distrib]
  linear_combination hx

theorem real_trace {α : ℝ} (ha : Irrational α) (q : ℚ) (b : Fin n → ℂ)
    (hs : (q:ℂ) = (α:ℂ) + ∑ i, b i) : ∑ i, (b i - (α:ℂ)).re ≠ 0 := by
  intro he
  have hq := congrArg Complex.re hs
  simp at hq
  simp [Finset.sum_sub_distrib] at he
  apply ha
  refine ⟨q/((n:ℚ)+1),?_⟩
  push_cast
  rw [div_eq_iff (by positivity)]
  linarith

theorem sum_roots_real (p : ℚ[X]) (hp : p.Monic) (hs : p.Separable) :
    ((-p.nextCoeff : ℚ) : ℂ) = ∑ x ∈ (overC p).roots.toFinset, x := by
  have hsp := IsAlgClosed.splits (overC p)
  have hsum := hsp.nextCoeff_eq_neg_sum_roots_of_monic (hp.map _)
  rw [overC, nextCoeff_map_eq] at hsum
  have hnd : (overC p).roots.Nodup := nodup_roots hs.map
  have h : ∑ x ∈ (overC p).roots.toFinset, x = (overC p).roots.sum := by
    change ((overC p).roots.toFinset.val.map id).sum = _
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hnd,Multiset.map_id]
  rw [h]
  simpa [overC] using congrArg Neg.neg hsum


theorem root_data (α : ℝ) (ha : Irrational α) (p : ℚ[X]) (hp : p.Monic)
    (hd : p.natDegree = n+1) (hs : p.Separable) (hr : aeval α p = 0) :
    ∃ (a : Vec n ℂ) (σ : Equiv.Perm (Fin n)), Function.Injective a ∧
      a 0 = (α:ℂ) ∧ (∀ i, (overC p).eval (a i) = 0) ∧
      (∑ i : Fin n, (a i.succ - (α:ℂ)).re ≠ 0) ∧
      ∀ i, conj (a i.succ - (α:ℂ)) = a (σ i).succ - (α:ℂ) := by
  let V := (overC p).roots.toFinset
  have hne : overC p ≠ 0 := (hp.map _).ne_zero
  have hv (x : ℂ) : x ∈ V ↔ (overC p).eval x = 0 := by
    rw [show V = _ from rfl,Multiset.mem_toFinset,mem_roots hne]
    rfl
  have hα : (α:ℂ) ∈ V := (hv _).mpr (by rw [eval_real,hr,Complex.ofReal_zero])
  let W := V.erase (α:ℂ)
  have hw (x : ℂ) : x ∈ W ↔ x ≠ (α:ℂ) ∧ (overC p).eval x = 0 := by
    rw [show W = _ from rfl,Finset.mem_erase,hv]
  have hcw : Fintype.card W = n := by
    have hv' : V.card = n+1 := by
      unfold V
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hs.map),
        ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
      simpa [overC] using hd
    rw [Fintype.card_coe,Finset.card_erase_of_mem hα,hv']
    simp
  let f : Fin n ≃ W := (Fintype.equivFinOfCardEq hcw).symm
  let b : Fin n → ℂ := fun i => f i
  have hb (i) : b i ∈ W := (f i).property
  have hi : Function.Injective b := fun _ _ he => f.injective (Subtype.ext he)
  have hh (i) : conj (b i) ∈ W := by
    obtain ⟨hne',hz⟩ := (hw _).mp (hb i)
    apply (hw _).mpr
    refine ⟨fun h => hne' ?_,?_⟩
    · simpa using congrArg (starRingEnd ℂ) h
    · rw [eval_conj,hz,map_zero]
  let s := fun i => f.symm ⟨conj (b i),hh i⟩
  have hs' (i) : b (s i) = conj (b i) := by simp [b,s]
  have hin : Function.Involutive s := by
    intro i
    apply hi
    simp only [hs', starRingEnd_self_apply]
  let a : Vec n ℂ := Fin.cases (α:ℂ) b
  refine ⟨a,⟨s,s,hin,hin⟩,?_,by simp [a],?_,?_,?_⟩
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · simp [a,Ne.symm ((hw _).mp (hb l)).1]
    · simp [a,((hw _).mp (hb k)).1]
    · simp [a,hi.eq_iff]
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [a] using (hv _).mp hα
    · simpa [a] using ((hw _).mp (hb k)).2
  · have hsum : ((-p.nextCoeff : ℚ) : ℂ) = (α:ℂ) + ∑ i, b i := by
      rw [sum_roots_real p hp hs]
      have he : ∑ i, b i = ∑ x ∈ W, x := by
        rw [show (∑ i, b i) = ∑ x : W, (x:ℂ) from Equiv.sum_comp f Subtype.val]
        exact Finset.sum_coe_sort W (fun x => x)
      rw [he]
      exact (Finset.add_sum_erase V (fun x => x) hα).symm
    simpa only [a,Fin.cases_succ] using real_trace ha _ b hsum
  · intro i
    change conj (a i.succ - (α:ℂ)) = a (s i).succ - (α:ℂ)
    simp [a,hs']


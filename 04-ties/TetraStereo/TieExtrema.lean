module
public import TetraStereo.TiePool
public import Mathlib.Analysis.Real.Cardinality

/-!
# Graviterra · Worst-case counts over all indispensable lists

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A common irrational perturbation of a parabola gives arbitrary finite
lists with strict integral exposures and no ties on nonempty words.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {I D : Type} [Fintype I] [Fintype D]

lemma irrational_param : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ r : ℚ, θ ≠ r := by
  by_contra! h
  have incl : Set.Ioo (0:ℝ) 1 ⊆ Set.range (fun q : ℚ => (q:ℝ)) := by
    intro t ht
    obtain ⟨q,e⟩ := h t ht.1 ht.2
    exact ⟨q,e.symm⟩
  exact zero_lt_one.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_range _).mono incl))

lemma distinct_lists (I D : Type) [Fintype I] [Fintype D] [Nontrivial D] :
    ∃ A : I → D → ℝ, (∀ i, ∃ p, high A i p) ∧
      ∀ w, w ≠ 0 → Function.Injective (fun i => eval (A i) w) := by
  classical
  obtain ⟨a,b,ne⟩ := exists_pair_ne D
  obtain ⟨θ,pos,one,irr⟩ := irrational_param
  let n := Fintype.card I
  let t : I → ℕ := fun i => (Fintype.equivFin I i).val
  have lt (i) : t i < n := (Fintype.equivFin I i).isLt
  have inj : Function.Injective t := fun _ _ e => (Fintype.equivFin I).injective (Fin.ext e)
  let A : I → D → ℝ := fun i j =>
    (if j = a then (2:ℝ)*n*t i else 0) + (θ*t i - (t i:ℝ)^2)
  have val (w : D → ℕ) (i : I) : eval (A i) w =
      (w a : ℝ) * (2*n*t i) + (∑ j, (w j:ℝ)) * (θ*t i - (t i:ℝ)^2) := by
    simp only [A,eval,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,
      ite_true,sum_mul]
  have diff (w : D → ℕ) (i j) : eval (A i) w - eval (A j) w =
      ((t i:ℝ) - t j) * (2*n*(w a:ℝ) - ((t i:ℝ)+t j)*(∑ j, (w j:ℝ)) +
        θ*(∑ j, (w j:ℝ))) := by
    rw [val,val]
    ring
  refine ⟨A,?_,?_⟩
  · intro i
    let w : D → ℕ := Pi.single a (t i) + Pi.single b (n-t i)
    have size : ∑ j, (w j:ℝ) = n := by
      have s : ∑ j, w j = n := by
        simp [w,Pi.single_apply,sum_add_distrib,Nat.add_sub_of_le (lt i).le]
      exact_mod_cast s
    have hit : w a = t i := by simp [w,ne]
    refine ⟨w,fun j hj => sub_pos.mp ?_⟩
    rw [diff,size,hit,show (2*(n:ℝ)*t i - ((t i:ℝ)+t j)*n + θ*n) =
      (t i - (t j:ℝ) + θ) * n by ring,← mul_assoc]
    have npos : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (lt i)
    refine mul_pos ?_ npos
    rcases lt_or_gt_of_ne (inj.ne hj) with h|h
    · have e : (t j:ℝ) < t i := by exact_mod_cast h
      exact mul_pos (sub_pos.mpr e) (by linarith only [e,pos])
    have e : (t i:ℝ)+1 ≤ t j := by exact_mod_cast h
    exact mul_pos_of_neg_of_neg (by linarith only [e]) (by linarith only [e,one])
  intro w nw i j eq
  change eval (A i) w = eval (A j) w at eq
  have s := sub_eq_zero.mpr eq
  rw [diff] at s
  rcases mul_eq_zero.mp s with f|f
  · exact inj (by exact_mod_cast sub_eq_zero.mp f)
  let k := ∑ j, w j
  have kp : 0 < k := by
    by_contra! h
    have z : ∑ j, w j = 0 := Nat.eq_zero_of_le_zero h
    exact nw (funext fun j =>
      (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (w i))).mp z j (mem_univ _))
  have c : ∑ j, (w j:ℝ) = k := by simp [k]
  rw [c] at f
  apply False.elim
  apply irr ((((t i:ℚ) + t j)*k - 2*n*w a)/k)
  push_cast
  exact (eq_div_iff (by exact_mod_cast kp.ne' : (k:ℝ) ≠ 0)).mpr (by linarith only [f])

lemma no_tie_prices {A : I → D → ℝ} {H : (D → ℕ) → ℝ}
    (nt : ∀ w, w ≠ 0 → Function.Injective (fun i => eval (A i) w))
    (U : Finset (D → ℕ)) (s : ∀ w ∈ U, shared A H w) :
    total A H U = U.card + Fintype.card I * Fintype.card D ∧
    joint A H U = U.card + Fintype.card I * (Fintype.card D + 1) := by
  have zero (i) : dim (active A H U i) = 0 := by
    have bot : hull (active A H U i) = ⊥ := by
      apply le_bot_iff.mp
      apply Submodule.span_le.mpr
      rintro _ ⟨w,h,rfl⟩
      obtain ⟨j,k,n,a,b⟩ := s w h.1
      have z : w = 0 := Classical.byContradiction fun g => n (nt w g (a.trans b.symm))
      rw [z]
      change vector (0 : D → ℕ) = 0
      ext
      simp [vector]
    change finrank ℝ (hull (active A H U i)) = 0
    rw [bot,finrank_bot]
  simp [total,joint,zero,payment]

theorem maxima [Nontrivial D] (A : I → D → ℝ) (H : (D → ℕ) → ℝ)
    (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p) :
    (∃ E, 0 ∉ E ∧ Determines A H E ∧ E.card ≤ Fintype.card I * Fintype.card D) ∧
    (∃ E, 0 ∉ E ∧ Forces A H E ∧ E.card ≤ Fintype.card I * (Fintype.card D+1)) := by
  obtain ⟨⟨m,a,b⟩,⟨c,d,e⟩⟩ := shared_counts law ha
  have zero (i) : dim (active A H ∅ i) = 0 := by
    have t : active A H ∅ i = ∅ := Set.eq_empty_of_forall_notMem fun w h => notMem_empty _ h.1
    simp [dim,t]
  obtain ⟨E,z,h,k⟩ := (cleanDet law a).1
  obtain ⟨F,y,g,l⟩ := (cleanJoint law ha d).1
  refine ⟨⟨E,z,h,k.trans_le (b.2 ?_)⟩,⟨F,y,g,l.trans_le (e.2 ?_)⟩⟩
  · exact ⟨∅,by simp,by simp [total,payment,zero]⟩
  exact ⟨∅,by simp,by simp [joint,zero]⟩

theorem attain_maxima (I D : Type) [Fintype I] [Nonempty I] [Fintype D] [Nontrivial D] :
    ∃ (A : I → D → ℝ) (H : (D → ℕ) → ℝ),
      (∀ p, same A H p) ∧ (∀ i, ∃ p, high A i p) ∧
      IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A H E ∧ E.card = n}
        (Fintype.card I * Fintype.card D) ∧
      IsLeast {n | ∃ E, 0 ∉ E ∧ Forces A H E ∧ E.card = n}
        (Fintype.card I * (Fintype.card D+1)) := by
  obtain ⟨A,ha,nt⟩ := distinct_lists I D
  let H := fun w => univ.sup' univ_nonempty (fun i => eval (A i) w)
  have law (w) : same A H w := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => eval (A i) w)
    exact ⟨fun j => le_sup' (fun i => eval (A i) w) (mem_univ j),i,hi.symm⟩
  obtain ⟨⟨m,a,b⟩,⟨c,d,e⟩⟩ := shared_counts law ha
  obtain ⟨U,s,u⟩ := b.1
  obtain ⟨V,t,v⟩ := e.1
  obtain ⟨⟨E,_,h,k⟩,⟨F,_,g,l⟩⟩ := maxima A H law ha
  have le := (a.2 ⟨E,h,rfl⟩).trans k
  have ge := (d.2 ⟨F,g,rfl⟩).trans l
  rw [(no_tie_prices nt U s).1] at u
  rw [(no_tie_prices nt V t).2] at v
  refine ⟨A,H,law,ha,?_,?_⟩
  · rw [show Fintype.card I * Fintype.card D = m by omega]
    exact cleanDet law a
  rw [show Fintype.card I * (Fintype.card D+1) = c by omega]
  exact cleanJoint law ha d

#print axioms attain_maxima
end Graviterra.Ties
end

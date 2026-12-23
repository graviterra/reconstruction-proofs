module
public import TetraStereo.Rigidity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Explicit exposing gains for both layers

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

noncomputable section
namespace Graviterra.Rigidity
open Finset

variable {k : ℕ}

private def w (i : Fin k) : ℤ := ((k:ℤ)+1)^(k-i.val)

private lemma wp (i : Fin k) : 0 < w i := pow_pos (by omega) _

private lemma lex (S : Finset (Fin k)) (ne : S.Nonempty) :
    0 < ∑ i, w i * (second S ne).2 i := by
  let m := S.min' ne
  let r := k-m.val-1
  let b := ((k:ℤ)+1)^r
  have pb : 0 < b := pow_pos (by omega) _
  have wm : w m = ((k:ℤ)+1)*b := by
    unfold w b
    rw [show k-m.val = r+1 by unfold r;omega,pow_succ']
  have all (i) (hi : i ∈ univ.erase m) : -b ≤ w i * (second S ne).2 i := by
    have diff : i ≠ m := (mem_erase.mp hi).1
    simp only [second,show i ≠ S.min' ne from diff,ite_false]
    by_cases mem : i ∈ S
    · have lt : m.val < i.val := lt_of_le_of_ne (min'_le _ _ mem) (fun h => diff (Fin.ext h.symm))
      have e : k-i.val ≤ r := by unfold r;omega
      have small : w i ≤ b := pow_le_pow_right₀ (by omega) e
      simp [mem,small]
    simp [mem,pb.le]
  have h := sum_le_sum all
  calc
    0 < w m + ∑ _i ∈ univ.erase m, -b := by
      simp only [sum_const,nsmul_eq_mul,wm]
      have lt : ((univ.erase m).card : ℤ) ≤ k := by exact_mod_cast
        (show (univ.erase m).card ≤ k by simp)
      linarith [mul_le_mul_of_nonneg_right lt pb.le]
    _ ≤ w m + ∑ i ∈ univ.erase m, w i * (second S ne).2 i := by gcongr
    _ = ∑ i, w i * (second S ne).2 i := by
      conv => rhs; rw [←add_sum_erase _ _ (mem_univ m)]
      simp [second,m]

private def L (k : ℕ) : ℤ := 1 + ∑ i : Fin k, w i

private lemma pl (k : ℕ) : 0 < L k :=
  add_pos_of_pos_of_nonneg (by decide) (sum_nonneg fun i _ => (wp i).le)

private def corner (S : Finset (Fin k)) : Point k →+ ℤ where
  toFun x := ∑ i, if i ∈ S then L k*(x.1-x.2 i) else w i*x.2 i
  map_zero' := by simp
  map_add' x y := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    split <;> ring

private lemma corner_apply (S : Finset (Fin k)) (x : Point k) :
    corner S x = ∑ i, if i ∈ S then L k*(x.1-x.2 i) else w i*x.2 i := rfl

private lemma corner_zero (S : Finset (Fin k)) : corner S (cube S) = 0 := by
  rw [corner_apply]
  exact sum_eq_zero fun i _ => by simp only [cube];split <;> simp

private lemma corner_other (S T : Finset (Fin k)) (ne : S ≠ T) :
    0 < corner S (cube T) := by
  rw [corner_apply]
  have ex : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
    by_contra! h
    exact ne (Finset.ext h)
  obtain ⟨i,di⟩ := ex
  apply sum_pos'
  · intro j _
    simp only [cube]
    split_ifs <;> simp [(wp j).le,(pl k).le]
  refine ⟨i,mem_univ i,?_⟩
  by_cases h : i ∈ S
  · have n : i ∉ T := by tauto
    simp [cube,h,n,pl]
  have n : i ∈ T := by tauto
  simp [cube,h,n,wp]

private lemma sec_bound (S : Finset (Fin k)) (ne : S.Nonempty) (i) :
    -1 ≤ (second S ne).2 i ∧ (second S ne).2 i ≤ 1 := by
  simp only [second]
  split_ifs <;> omega

private lemma corner_second (S T : Finset (Fin k)) (ne : T.Nonempty) :
    0 < corner S (second T ne) := by
  rw [corner_apply]
  rcases S.eq_empty_or_nonempty with e|h
  · simpa [e] using lex T ne
  obtain ⟨m,hm⟩ := h
  let x := second T ne
  have hle (i) (_ : i ∈ (univ : Finset (Fin k))) :
      (if i = m then L k else 0) - w i ≤
        if i ∈ S then L k*(x.1-x.2 i) else w i*x.2 i := by
    have bound : -1 ≤ x.2 i ∧ x.2 i ≤ 1 := sec_bound T ne i
    have ht : x.1 = 2 := rfl
    have large := mul_le_mul_of_nonneg_left (show 1 ≤ x.1-x.2 i by omega) (pl k).le
    have small := mul_le_mul_of_nonneg_left bound.1 (wp i).le
    split_ifs with e d <;> first | exact (d (e.symm ▸ hm)).elim | linarith [wp i,pl k]
  refine lt_of_lt_of_le ?_ (sum_le_sum hle)
  rw [sum_sub_distrib]
  simp [L]


private def penalty (S : Finset (Fin k)) (h : S.Nonempty) (x : Point k) : ℤ :=
  2 * (∑ i ∈ S.erase (S.min' h), (x.1+2*x.2 i)) + (x.1-2*x.2 (S.min' h))

private def blade (S : Finset (Fin k)) (h : S.Nonempty) : Point k →+ ℤ where
  toFun x := ((k:ℤ)+1)*penalty S h x - ∑ i ∈ Sᶜ, x.2 i
  map_zero' := by simp [penalty]
  map_add' x y := by
    simp only [penalty,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    have eq (i) : x.1 + y.1 + 2*(x.2 i+y.2 i) =
        (x.1+2*x.2 i)+(y.1+2*y.2 i) := by ring
    simp only [eq,sum_add_distrib]
    ring

private lemma blade_eq (S : Finset (Fin k)) (h : S.Nonempty) (x : Point k) :
    blade S h x = ((k:ℤ)+1)*penalty S h x - ∑ i ∈ Sᶜ, x.2 i := rfl

private lemma large_penalty (S : Finset (Fin k)) (ne : S.Nonempty) (x : Point k)
    (bound : ∀ i, x.2 i ≤ 1) (pos : 0 < penalty S ne x) : 0 < blade S ne x := by
  have le : ∑ i ∈ Sᶜ, x.2 i ≤ (k:ℤ) := by
    calc
      _ ≤ ∑ _i ∈ Sᶜ, (1:ℤ) := sum_le_sum fun i _ => bound i
      _ = (Sᶜ.card : ℤ) := by simp
      _ ≤ k := by exact_mod_cast (show Sᶜ.card ≤ k by simpa using card_le_univ Sᶜ)
  have big := mul_le_mul_of_nonneg_left (show 1 ≤ penalty S ne x by omega)
    (show (0:ℤ) ≤ k+1 by omega)
  rw [blade_eq]
  omega

private lemma blade_cube (S : Finset (Fin k)) (ne : S.Nonempty) (h : 1 < S.card)
    (T : Finset (Fin k)) : 0 < blade S ne (cube T) := by
  have bound (i) : (cube T).2 i ≤ 1 := by simp only [cube];split <;> omega
  apply large_penalty S ne _ bound
  have one : (cube T).1 = 1 := rfl
  have big : 0 < ∑ i ∈ S.erase (S.min' ne), ((cube T).1 + 2*(cube T).2 i) := by
    apply sum_pos _ (erase_ne ne h)
    intro i _
    simp only [cube]
    split <;> omega
  unfold penalty
  have := bound (S.min' ne)
  omega

private lemma blade_zero (S : Finset (Fin k)) (ne : S.Nonempty) :
    blade S ne (second S ne) = 0 := by
  have van : penalty S ne (second S ne) = 0 := by
    have z : ∑ i ∈ S.erase (S.min' ne), ((second S ne).1+2*(second S ne).2 i) = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨diff,mem⟩ := mem_erase.mp hi
      simp [second,diff,mem]
    rw [penalty,z]
    simp [second]
  rw [blade_eq,van,mul_zero,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro i hi
  have out := mem_compl.mp hi
  have diff : i ≠ S.min' ne := by rintro rfl;exact out (card_min ne)
  simp [second,diff,out]

private lemma blade_other (S T : Finset (Fin k)) (ne : S.Nonempty)
    (ht : T.Nonempty) (diff : S ≠ T) : 0 < blade S ne (second T ht) := by
  let m := S.min' ne
  let x := second T ht
  let A := S.erase m
  have top : x.1 = 2 := rfl
  have bounds (i) : -1 ≤ x.2 i ∧ x.2 i ≤ 1 := sec_bound T ht i
  have row (i) : 0 ≤ x.1+2*x.2 i := by have := bounds i;omega
  let total := ∑ i ∈ A, (x.1+2*x.2 i)
  have up : 0 ≤ total := sum_nonneg fun i _ => row i
  by_cases large : 0 < penalty S ne x
  · exact large_penalty S ne _ (fun i => (bounds i).2) large
  change ¬ 0 < 2*total + (x.1-2*x.2 m) at large
  have zero : total = 0 := by have := bounds m;omega
  have eq : x.2 m = 1 := by have := bounds m;omega
  have same : m = T.min' ht := by
    by_contra bad
    simp only [x,second,bad,ite_false] at eq
    split at eq <;> omega
  have sub : S ⊆ T := by
    intro i hi
    by_cases ie : i = m
    · rw [ie,same];exact card_min ht
    have le : x.1+2*x.2 i ≤ total :=
      single_le_sum (f := fun j => x.1+2*x.2 j) (fun j _ => row j) (mem_erase.mpr ⟨ie,hi⟩)
    have low : x.2 i = -1 := by have := row i;omega
    by_contra out
    simp [x,second,←same,ie,out] at low
  have ex : ∃ i ∈ T, i ∉ S := by
    by_contra! rev
    exact diff (Subset.antisymm sub rev)
  have outside (i) (hi : i ∈ Sᶜ) : x.2 i = if i ∈ T then -1 else 0 := by
    have ie : i ≠ m := by rintro rfl;exact mem_compl.mp hi (card_min ne)
    simp [x,second,←same,ie]
  have neg : (∑ i ∈ Sᶜ, x.2 i) < 0 := by
    apply sum_neg'
    · intro i hi
      rw [outside i hi]
      split <;> omega
    obtain ⟨i,hi,out⟩ := ex
    exact ⟨i,mem_compl.mpr out,by rw [outside i (mem_compl.mpr out),ite_eq_left hi];decide⟩
  have van : penalty S ne x = 0 := by
    change 2*total+(x.1-2*x.2 m)=0
    omega
  rw [blade_eq,van,mul_zero,zero_sub]
  exact neg_pos.mpr neg


private lemma singleton (j : Fin k) :
    second {j} (singleton_nonempty j) = first j := by
  simp [second,first]
  funext i
  split <;> simp_all

/-- Integral exposing forms exist simultaneously, with exact zeros at
their assigned contacts. Their coefficients need no separation oracle. -/
public theorem expose (k : ℕ) :
    ∃ g : Team k → Point k →+ ℤ, (∀ a, g a (contact a) = 0) ∧
      (∀ a b, a ≠ b → 0 < g a (contact b)) ∧ (∀ a i, 0 < g a (first i)) := by
  let G : Team k → Point k →+ ℤ := Sum.elim corner fun S =>
    blade S.val (card_pos.mp (by have := S.property;omega))
  refine ⟨G,?_,?_,?_⟩
  · rintro (S|S)
    · exact corner_zero S
    exact blade_zero _ _
  · rintro (S|S) (T|T) ne
    · exact corner_other S T (fun h => ne (congrArg Sum.inl h))
    · exact corner_second S _ _
    · exact blade_cube _ _ S.property _
    exact blade_other _ _ _ _ (fun h => ne (congrArg Sum.inr (Subtype.ext h)))
  rintro (S|S) i <;> rw [←singleton i]
  · exact corner_second _ _ _
  exact blade_other _ _ _ _ (by
    intro e
    have h := S.property
    rw [e,card_singleton] at h
    omega)

/-- The contacts can be made strict blockers while retaining all private
wins and all designated exits. -/
public theorem strict_rows (k : ℕ) :
    ∃ g : Team k → Point k →+ ℤ, (∀ a, g a (contact a) < 0) ∧
      (∀ a b, a ≠ b → 0 < g a (contact b)) ∧ (∀ a i, 0 < g a (first i)) := by
  obtain ⟨g,zero,privateWin,other⟩ := expose k
  let G : Team k → Point k →+ ℤ := fun a =>
    { toFun := fun x => 3*g a x - x.1
      map_zero' := by simp
      map_add' := by intro u v; simp; ring }
  refine ⟨G,?_,?_,?_⟩
  · intro a
    change 3*g a (contact a) - (contact a).1 < 0
    have := head_pos a
    rw [zero];omega
  · intro a b ne
    change 0 < 3*g a (contact b) - (contact b).1
    have small : (contact b).1 ≤ 2 := by cases b <;> simp [contact,cube,second]
    have := privateWin a b ne
    omega
  intro a i
  change 0 < 3*g a (first i) - 2
  have := other a i
  omega

#print axioms strict_rows
end Graviterra.Rigidity

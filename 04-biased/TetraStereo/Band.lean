module
public import TetraStereo.Cube

@[expose] public section

/-!
# Graviterra · Bands of affordable supports
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {D : Type} [Fintype D] {N : ℕ} {F : Finset (Finset D)}

/-- Each affordable extension has a coordinate common to every retained
support inside it. -/
def Common (F : Finset (Finset D)) (N : ℕ) : Prop :=
  ∀ A ∈ F, ∀ S, A ⊆ S → S.card ≤ N →
    ∃ i ∈ S, ∀ C ∈ F, C ⊆ S → i ∈ C

lemma belongs (x : Word D N) (a : F → ℝ) (ha : ∀ i, 0 ≤ a i)
    (eq : ∑ j, a j • vect (indicator j.val) = vect x.val)
    (A : F) (hA : 0 < a A) : A.val ⊆ supp x.val := by
  intro i hi
  have coord : ∑ j, a j * (indicator j.val i : ℝ) = (x.val i : ℝ) := by
    simpa [vect] using congrFun eq i
  have le := single_le_sum (f := fun j => a j * (indicator j.val i : ℝ))
    (fun j _ => mul_nonneg (ha j) (Nat.cast_nonneg _)) (mem_univ A)
  rw [coord] at le
  simp [indicator,hi] at le
  exact mem_filter.mpr ⟨mem_univ _,Nat.cast_pos.mp (hA.trans_le le)⟩

theorem commonMixed (size : ∀ A ∈ F, N ≤ 2*A.card ∧ 0 < A.card ∧ A.card ≤ N)
    (mixed : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → N < 2*A.card ∨ N < 2*B.card)
    (hit : Common F N) : F.card ≤ H (Fintype.card D) N := by
  let V := fun j : F => indicator j.val
  have pos j : 0 < cost (V j) := by
    rw [show V j = indicator j.val from rfl,cost_ind]
    have := size j.val j.property
    omega
  have old (j) (_ : j ∈ (univ : Finset F)) : cost (V j) ≤ N :=
    (cost_ind _).trans_le (size j.val j.property).2.2
  suffices thin : Thin N V univ by simpa using (hullBound V univ pos old thin).1
  intro x a ha eq A hA
  obtain ⟨i,hi,h⟩ := hit _ A.property _ (belongs x a ha eq A hA)
    ((supp_bound _).trans x.property.2)
  have coord (s) : ∑ j, a j * (indicator j.val s : ℝ) = (x.val s : ℝ) := by
    simpa [V,vect] using congrFun eq s
  have massEq : (∑ j, a j) = (x.val i : ℝ) := by
    rw [← coord]
    refine sum_congr rfl ?_
    intro j _
    by_cases hj : 0 < a j
    · simp [indicator,h j.val j.property (belongs x a ha eq j hj)]
    simp [le_antisymm (le_of_not_gt hj) (ha j)]
  refine ⟨mem_univ _,fun B hB => ?_⟩
  by_contra ne
  obtain ⟨K,hK,large⟩ : ∃ K, 0 < a K ∧ N < 2*K.val.card := by
    rcases mixed _ B.property _ A.property (fun e => ne (Subtype.ext e)) with h|h
    · exact ⟨B,hB,h⟩
    exact ⟨A,hA,h⟩
  have lt : (∑ j, a j) * (N:ℝ) < 2 * (cost x.val : ℝ) := by
    have sum := congrArg mass eq
    simp only [map_sum,map_smul,smul_eq_mul,mass_vect] at sum
    rw [← sum, mul_sum, sum_mul]
    have big (j : F) : (N:ℝ) ≤ 2 * (cost (V j) : ℝ) := by
      unfold V
      rw [cost_ind]
      exact_mod_cast (size j.val j.property).1
    refine sum_lt_sum (fun j _ => ?_) ⟨K,mem_univ _,?_⟩
    · exact (mul_le_mul_of_nonneg_left (big j) (ha j)).trans_eq (by ring)
    have bigK : (N:ℝ) < 2 * (cost (V K) : ℝ) := by unfold V; rw [cost_ind]; exact_mod_cast large
    exact (mul_lt_mul_of_pos_left bigK hK).trans_eq (by ring)
  rw [massEq] at lt
  have lo : 0 < x.val i := (mem_filter.mp hi).2
  have up : x.val i < 2 := by
    by_contra! bad
    have le : 2 * (cost x.val : ℝ) ≤ (x.val i : ℝ) * (N:ℝ) :=
      mul_le_mul (by exact_mod_cast bad) (by exact_mod_cast x.property.2)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact lt.not_ge le
  have sum : ∑ j, a j = 1 := by rw [massEq,show x.val i = 1 by omega]; norm_num
  apply ne
  apply Subtype.ext
  apply Cube.eq_by_ind
  intro s
  have e := Cube.binary a ha sum (fun j => indicator j.val s) _ 0
    (fun _ => ⟨Nat.zero_le _,Cube.ind_small _ _⟩) (coord s)
  exact (e B hB).trans (e A hA).symm

theorem common (size : ∀ A ∈ F, N < 2*A.card ∧ A.card ≤ N)
    (hit : Common F N) : F.card ≤ H (Fintype.card D) N := by
  exact commonMixed (fun A hA => by have := size A hA; omega)
    (fun A hA _ _ _ => Or.inl (size A hA).1) hit

theorem blocks [DecidableEq D] (L : ℕ) (small : 2*L < N) (band : ∀ A ∈ F, N-L ≤ A.card ∧ A.card ≤ N)
    (B : Finset (Finset D)) (hits : ∀ A ∈ F, ∀ b ∈ B, (b ∩ A).Nonempty)
    (single : ∀ A ∈ F, ∀ S, A ⊆ S → S.card ≤ N → ∃ b ∈ B, (b ∩ S).card = 1) :
    F.card ≤ H (Fintype.card D) N := by
  apply common (fun A hA => by have := band A hA; omega)
  intro A hA S sub le
  obtain ⟨b,hb,one⟩ := single A hA S sub le
  obtain ⟨i,e⟩ := card_eq_one.mp one
  have hi : i ∈ b ∩ S := e.symm ▸ mem_singleton_self i
  refine ⟨i,(mem_inter.mp hi).2,?_⟩
  intro C hC cs
  obtain ⟨j,hj⟩ := hits C hC b hb
  obtain ⟨jb,jc⟩ := mem_inter.mp hj
  have ji : j ∈ b ∩ S := mem_inter.mpr ⟨jb,cs jc⟩
  rw [e,mem_singleton] at ji
  exact ji ▸ jc

theorem top (d N : ℕ) (pos : 0 < N) (small : N < d) :
    d.choose N ≤ J d N := by
  let F := (univ : Finset (Fin d)).powersetCard N
  have hit : Common F N := by
    intro A hA S sub le
    have size := (mem_powersetCard.mp hA).2
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    refine ⟨i,sub hi,?_⟩
    intro C hC cs
    have eq := (mem_powersetCard.mp hC).2
    exact (eq_of_subset_of_card_le cs (le.trans_eq eq.symm)).symm ▸ sub hi
  have result := common (fun A hA => by have := (mem_powersetCard.mp hA).2; omega) hit
  rw [early _ _ small]
  simpa [F,card_powersetCard] using result

theorem one (d : ℕ) (hd : 2 ≤ d) : J d 1 = d ∧ H d 1 = d := by
  have low := top d 1 (by decide) (by omega)
  have high := upper d 1
  simp [P,min_eq_left (show 1 ≤ d by omega)] at low high
  omega

theorem two_lower (d : ℕ) (hd : 0 < d) : d.choose 2 + 1 ≤ H d 2 := by
  let i : Fin d := ⟨0,hd⟩
  let pairs := (univ : Finset (Fin d)).powersetCard 2
  let F := insert {i} pairs
  have split (A : Finset (Fin d)) (mem : A ∈ F) : A = {i} ∨ A.card = 2 :=
    (mem_insert.mp mem).imp_right fun u => (mem_powersetCard.mp u).2
  have hit : Common F 2 := by
    intro A hA S sub le
    by_cases mem : i ∈ S
    · refine ⟨i,mem,?_⟩
      intro C hC sc
      rcases split C hC with rfl|eq
      · exact mem_singleton_self _
      exact (eq_of_subset_of_card_le sc (le.trans_eq eq.symm)).symm ▸ mem
    have full (C) (hC : C ∈ F) (cs : C ⊆ S) : C.card = 2 :=
      (split C hC).resolve_left (fun e => mem (cs (by rw [e]; exact mem_singleton_self _)))
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < A.card by rw [full A hA sub]; decide)
    refine ⟨j,sub hj,?_⟩
    intro C hC cs
    exact (eq_of_subset_of_card_le cs (le.trans_eq (full C hC cs).symm)).symm ▸ sub hj
  have size : ∀ A ∈ F, 2 ≤ 2*A.card ∧ 0 < A.card ∧ A.card ≤ 2 := by
    intro A hA
    rcases split A hA with rfl|e
    · simp
    omega
  have mixed : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 2 < 2*A.card ∨ 2 < 2*B.card := by
    intro A hA B hB ne
    rcases split A hA with rfl|e
    · have := (split B hB).resolve_left (Ne.symm ne)
      omega
    omega
  have out : {i} ∉ pairs := by simp [pairs]
  have h := commonMixed size mixed hit
  unfold F at h
  rw [card_insert_of_notMem out] at h
  simpa [pairs,card_powersetCard] using h


variable {I : Type} [Fintype I]

lemma forbid (v : I → Word D 2) (thin : Thin 2 (fun i => (v i).val) univ)
    (i j : I) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : Word D 2)
    (e : a • vect (v i).val + b • vect (v j).val = vect x.val) : i = j := by
  let w := fun k => (if k = i then a else 0) + (if k = j then b else 0)
  have non k : 0 ≤ w k := add_nonneg (ite_nonneg ha.le le_rfl) (ite_nonneg hb.le le_rfl)
  have eq : ∑ k, w k • vect (v k).val = vect x.val := by
    simpa [w,add_smul,sum_add_distrib,ite_smul] using e
  have pi : 0 < w i := by simp only [w,ite_true]; split_ifs <;> linarith
  have pj : 0 < w j := by simp only [w,ite_true]; split_ifs <;> linarith
  exact (thin x w non eq j pj).2 i pi

lemma cost_support (w : Word D 2) :
    ((supp w.val).card = 1 ∧
      (cost w.val : ℝ)⁻¹ • vect w.val = vect (indicator (supp w.val))) ∨
    ((supp w.val).card = 2 ∧ w.val = indicator (supp w.val)) := by
  have bound := (supp_bound w.val).trans w.property.2
  have nn : (supp w.val).Nonempty := by
    by_contra h
    have zero : w.val = 0 := by
      funext i
      by_contra nz
      exact h ⟨i,mem_filter.mpr ⟨mem_univ i,Nat.pos_of_ne_zero nz⟩⟩
    have := w.property.1
    simp [zero,cost] at this
  have pos := card_pos.mpr nn
  by_cases one : (supp w.val).card = 1
  · left
    refine ⟨one,?_⟩
    obtain ⟨i,e⟩ := card_eq_one.mp one
    have rest (j) (ne : j ≠ i) : w.val j = 0 := by
      by_contra nz
      have h : j ∈ supp w.val := mem_filter.mpr ⟨mem_univ j,Nat.pos_of_ne_zero nz⟩
      exact ne (mem_singleton.mp (e ▸ h))
    have c : cost w.val = w.val i := sum_eq_single_of_mem i (mem_univ _) (fun j _ => rest j)
    funext j
    by_cases hj : j = i
    · subst j
      simp [vect,indicator,e,← c,(pos_cost w).ne']
    simp [vect,indicator,e,hj,rest j hj]
  right
  have two : (supp w.val).card = 2 := by omega
  refine ⟨two,?_⟩
  have le (j) : indicator (supp w.val) j ≤ w.val j := by
    unfold indicator
    split
    · next h => exact (mem_filter.mp h).2
    omega
  funext i
  by_contra ne
  have lt : cost (indicator (supp w.val)) < cost w.val :=
    sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,lt_of_le_of_ne (le i) (Ne.symm ne)⟩
  rw [cost_ind,two] at lt
  exact lt.not_ge w.property.2

theorem two (d : ℕ) (hd : 0 < d) : H d 2 = d.choose 2 + 1 := by
  refine le_antisymm ?_ (two_lower d hd)
  apply csSup_le'
  rintro n ⟨I,D,_,_,g,rfl,rfl,h⟩
  obtain ⟨v,thin⟩ := thin_of_premise g h
  let U := (univ : Finset D).powersetCard 2
  let tag := fun i => if h : (supp (v i).val).card = 2
    then some (⟨supp (v i).val,mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩ : U) else none
  have inj : Function.Injective tag := by
    intro i j e
    rcases cost_support (v i) with ⟨oi,ei⟩|⟨ti,ei⟩ <;>
      rcases cost_support (v j) with ⟨oj,ej⟩|⟨tj,ej⟩
    · let x := indicator (supp (v i).val) + indicator (supp (v j).val)
      have c : cost x = 2 := by
        change (∑ k, (indicator (supp (v i).val) k + indicator (supp (v j).val) k)) = 2
        rw [sum_add_distrib]
        change cost (indicator _) + cost (indicator _) = 2
        rw [cost_ind,cost_ind,oi,oj]
      apply forbid v thin i j _ _ (inv_pos.mpr (pos_cost (v i))) (inv_pos.mpr (pos_cost (v j)))
        ⟨x,by omega,by omega⟩
      rw [ei,ej]
      funext k
      simp [vect,x]
    · simp [tag,oi,tj] at e
    · simp [tag,ti,oj] at e
    simp [tag,ti,tj] at e
    have same : (v i).val = (v j).val := ei.trans ((congrArg indicator e).trans ej.symm)
    apply forbid v thin i j (1/2) (1/2) (by norm_num) (by norm_num) (v j)
    rw [same,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  simpa [U,card_powersetCard] using Fintype.card_le_of_injective tag inj

end Graviterra.Uniform

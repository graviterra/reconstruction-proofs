module
public import TetraStereo.Radial
public import TetraStereo.Cyclic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
/-!
# Graviterra · Minimal facet and measurement counts for small bases
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Facets
open Finset Module Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)}
set_option maxHeartbeats 900000

def coord (j : D) := fun i : D => if i = j then 1 else (0:ℕ)

lemma read_coord (x : D → ℝ) (j) : eval x (coord j) = x j := by
  simp [eval,coord,ite_mul]

theorem basic_cost (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (full : CompletePanel H E) :
    (if A.card ≤ 1 then Fintype.card D else Fintype.card D + 1) ≤ E.card := by
  let L : (D → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun x w => eval x w.val
      map_add' := by intros;ext; simp [eval,mul_add,sum_add_distrib]
      map_smul' := by
        intro c x
        ext w
        simp only [eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
        exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _) }
  obtain ⟨a,ma,_⟩ := data.2 0 trivial
  have inj : Function.Injective L := by
    have test (x : D → ℝ) (hx : L x = 0) (j : D) : x j ≤ 0 := by
      let c := H (coord j) - a j + 1
      by_contra! pos
      let b := c / x j
      have cap' (w) (hw : w ∈ E) : eval (a + b • x) w ≤ H w := by
        change L (a + b • x) ⟨w,hw⟩ ≤ _
        rw [map_add,map_smul,hx,smul_zero,add_zero]
        exact data.1 a ma w trivial
      have bad := full _ cap' (coord j)
      rw [read_coord,Pi.add_apply,Pi.smul_apply,smul_eq_mul,show b*x j = c from div_mul_cancel₀ _ pos.ne'] at bad
      unfold c at bad
      linarith
    intro x y eq
    ext j
    exact le_antisymm (sub_nonpos.mp (test (x-y) (by rw [map_sub,eq,sub_self]) j))
      (sub_nonpos.mp (test (y-x) (by rw [map_sub,eq,sub_self]) j))
  have ge := LinearMap.finrank_le_finrank_of_injective inj
  simp only [finrank_pi,Fintype.card_coe] at ge
  split
  · exact ge
  rename_i many
  suffices Fintype.card D ≠ E.card by omega
  intro eq
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [eq])).mp inj
  obtain ⟨b,hb⟩ := onto (fun w => H w.val)
  have bp : b ∈ P H := full b (fun w hw => (congrFun hb ⟨w,hw⟩).le)
  have single (x) (mx : x ∈ A) : b = x := by
    have xp : x ∈ (P H).extremePoints ℝ := by rw [vertices data ha];exact mx
    let y := x + x - b
    have yp : y ∈ P H := by
      apply full
      intro w hw
      change L (x + x - b) ⟨w,hw⟩ ≤ H w
      rw [map_sub,map_add,hb,Pi.sub_apply,Pi.add_apply]
      change eval x w + eval x w - H w ≤ H w
      linarith [data.1 x mx w trivial]
    apply xp.2 bp yp
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext j
    simp only [y,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
    ring
  exact many (card_le_one.mpr fun x hx y hy => (single x hx).symm.trans (single y hy))

def point (i : D) := fun j : D => if j = i then (-1:ℝ) else 0

lemma eval_pt (i : D) (w : D → ℕ) : eval (point i) w = -(w i:ℝ) := by
  simp [eval,point,mul_ite]

theorem sharp_example (S : Finset D) (ne : S.Nonempty) :
    ∃ (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)), covers H Set.univ (S.image point) ∧
      (∀ a ∈ S.image point, ∃ w, strictAt (S.image point) a w ∧ ∀ j, 0 < w j) ∧
      CompletePanel H E ∧ E.card ≤ (if S.card ≤ 1 then Fintype.card D else Fintype.card D+1) := by
  choose f hf low using fun w : D → ℕ => exists_min_image S w ne
  let H := fun w : D → ℕ => -(w (f w):ℝ)
  let T := univ.image (coord (D:=D))
  let p := fun j : D => if j ∈ S then (1:ℕ) else 0
  let E := if S.card ≤ 1 then T else insert p T
  refine ⟨H,E,⟨?_,?_⟩,?_,?_,?_⟩
  · rintro _ h w _
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [eval_pt]
    exact neg_le_neg (Nat.cast_le.mpr (low w i hi))
  · exact fun w _ => ⟨point (f w),mem_image_of_mem _ (hf w),eval_pt _ _⟩
  · intro a ma
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ma
    refine ⟨fun j => if j = i then 1 else 2,?_,by intro j; by_cases h : j = i <;> simp [h]⟩
    intro b mb neq
    obtain ⟨j,_,rfl⟩ := mem_image.mp mb
    have diff : j ≠ i := fun e => neq (congrArg point e)
    norm_num [eval_pt,diff]
  · intro x hx w
    have c (j) : x j ≤ H (coord j) := by
      rw [← read_coord x j]
      apply hx
      have hit : coord j ∈ T := mem_image_of_mem _ (mem_univ j)
      unfold E
      split
      · exact hit
      exact mem_insert_of_mem hit
    have z (j) : x j ≤ 0 := (c j).trans (neg_nonpos.mpr (Nat.cast_nonneg _))
    by_cases one : S.card ≤ 1
    · rw [show H w = eval (point (f w)) w from (eval_pt _ _).symm]
      apply ev_mono
      intro j
      have e := card_le_one.mp one _ (hf (coord j)) _ (hf w)
      simpa only [H,e,←eval_pt,read_coord] using c j
    have hp : eval x p ≤ -1 := by
      have h := hx p (by simp [E,one])
      simpa [H,p,hf] using h
    have comp : eval x w ≤ w (f w) * eval x p := by
      simp only [eval,mul_sum]
      apply sum_le_sum
      intro j _
      rw [←mul_assoc]
      apply mul_le_mul_of_nonpos_right _ (z j)
      by_cases hj : j ∈ S
      · simpa [p,hj] using (Nat.cast_le.mpr (low w j hj) : (w (f w):ℝ) ≤ w j)
      simp [p,hj]
    exact comp.trans (by simpa [H] using mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) (w (f w))))
  have l : T.card ≤ Fintype.card D := card_image_le.trans card_univ.le
  unfold E
  split
  · exact l
  exact (card_insert_le _ _).trans (Nat.add_le_add_right l _)

#print axioms basic_cost
#print axioms sharp_example

theorem spare_minima [Nontrivial D] [DecidableEq D] {k m : ℕ}
    (positive : 0 < k) (small : k ≤ Fintype.card D) (spare : k < m) :
    IsLeast {n | ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ Determines H m E ∧ E.card = n}
      (k + threshold (Fintype.card D) k) := by
  have hd : 2 ≤ Fintype.card D := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  have eq : threshold (Fintype.card D) k =
      if k ≤ 1 then Fintype.card D else Fintype.card D + 1 := by
    split
    · rw [show k = 1 by omega,threshold_one]
    apply le_antisymm
    · exact (threshold_iff hd (by omega)).mpr ⟨le_rfl,by rw [simplex hd];omega⟩
    exact ((threshold_iff hd (by omega)).mp (le_refl _)).1
  have bound (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ))
      (card : A.card = k) (data : covers H Set.univ A)
      (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (det : Determines H m E) :
      k + threshold (Fintype.card D) k ≤ E.card := by
    obtain ⟨B,_,full,le⟩ := lower (card.trans_lt spare) data ha det
    have l := basic_cost data ha full
    rw [card,← eq] at l
    omega
  constructor
  · obtain ⟨S,_,size⟩ := exists_subset_card_eq (s := (univ : Finset D)) (by simpa using small)
    obtain ⟨H,E,data,ha,full,cap⟩ := sharp_example S (card_pos.mp (positive.trans_eq size.symm))
    have inj : Function.Injective (point (D:=D)) := by
      intro j i h
      by_contra e
      simpa [point,e] using congrFun h j
    have card := (card_image_of_injective S inj).trans size
    obtain ⟨F,c,d⟩ := upper (card.trans_lt spare) data ha full
    refine ⟨_,_,F,card,data,ha,d,le_antisymm ?_ (bound _ _ F card data ha d)⟩
    rw [size,←eq] at cap
    omega
  rintro _ ⟨A,H,E,card,data,ha,det,rfl⟩
  exact bound _ _ E card data ha det

#print axioms spare_minima
end Graviterra.Facets


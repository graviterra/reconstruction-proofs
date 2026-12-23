module
public import TetraStereo.Obstruction
public import TetraStereo.Uniform

/-!
# Graviterra · A decrease at the fourth copy
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

noncomputable section
namespace Graviterra.Four
open Finset Replication.FiniteBudget Graviterra.Uniform
open scoped Classical

variable {D I : Type} [Fintype D] [Fintype I] {N : ℕ}

private def pack (e : Fin 4 ≃ D) (x : D → ℕ) : Q :=
  ⟨x (e 0),x (e 1),x (e 2),x (e 3)⟩

private def unpack (e : Fin 4 ≃ D) (x : Q) : D → ℕ :=
  fun j => ![x.a,x.b,x.c,x.d] (e.symm j)

omit [Fintype D] in
private lemma back (e : Fin 4 ≃ D) (x : D → ℕ) : unpack e (pack e x) = x := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  simp only [unpack,pack,Equiv.symm_apply_apply]
  fin_cases j <;> rfl

private lemma size (e : Fin 4 ≃ D) (x : Q) : cost (unpack e x) = wt x := by
  unfold cost
  rw [←e.sum_comp]
  simp [unpack,wt,Fin.sum_univ_succ,add_assoc]

omit [Fintype D] in
private lemma unadd (e : Fin 4 ≃ D) (x y : Q) (j) :
    unpack e (plus x y) j = unpack e x j + unpack e y j := by
  obtain ⟨i,rfl⟩ := e.surjective j
  simp only [unpack,Equiv.symm_apply_apply]
  fin_cases i <;> rfl

omit [Fintype D] in
private lemma unmul (e : Fin 4 ≃ D) (x : Q) (c j) :
    unpack e (times c x) j = c * unpack e x j := by
  obtain ⟨i,rfl⟩ := e.surjective j
  simp only [unpack,Equiv.symm_apply_apply]
  fin_cases i <;> rfl

@[expose] public def code (x : Q) := x.a%2 + 2*(x.b%2) + 4*(x.c%2) + 8*(x.d%2)
@[expose] public def useful (x : Q) := x.a%2 = 1 ∨ x.b%2 = 1 ∨ x.c%2 = 1 ∨ x.d%2 = 1

private lemma encoded (e : Fin 4 ≃ D) (x y : D → ℕ)
    (eq : code (pack e x) = code (pack e y)) : oddSet x = oddSet y := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  simp only [code,pack] at eq
  simp only [oddSet,mem_filter,mem_univ,true_and]
  fin_cases i <;> norm_num <;> omega

private lemma alive (e : Fin 4 ≃ D) (x : D → ℕ)
    (h : oddSet x ≠ ∅) : useful (pack e x) := by
  obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp h
  obtain ⟨i,rfl⟩ := e.surjective j
  have := (mem_filter.mp hj).2
  simp only [useful,pack]
  fin_cases i <;> norm_num at this <;> tauto

private lemma limited (N : ℕ) (U : Finset Q) (good : Clean N U)
    (budget : ∀ x ∈ U, 0 < wt x ∧ wt x ≤ N)
    (odd : ∀ x ∈ U, useful x) (inj : Set.InjOn code U)
    (exclude : avoid N 5 [] (grid N)) :
    U.card ≤ 4 + (if N%2 = 0 then 7 else 8) := by
  have small := elimination good _ _ _ (by simp) exclude
  let A := U \ (grid N).toFinset
  let key := fun x : Q => x.a%2 + 2*(x.b%2) + 4*(x.c%2)
  have info (x) (hx : x ∈ A) :
      wt x % 2 = N % 2 ∧ useful x ∧ x ∈ U := by
    obtain ⟨h,n⟩ := mem_sdiff.mp hx
    refine ⟨?_,odd x h,h⟩
    by_contra bad
    exact n (List.mem_toFinset.mpr
      (in_grid N x (budget x h).1 (budget x h).2 bad (odd x h)))
  have one : Set.InjOn key A := by
    intro x hx y hy eq
    obtain ⟨px,_,ux⟩ := info x hx
    obtain ⟨py,_,uy⟩ := info y hy
    apply inj ux uy
    simp only [key,code,wt] at px py eq ⊢
    have a : x.a%2 = y.a%2 := by omega
    have b : x.b%2 = y.b%2 := by omega
    have c : x.c%2 = y.c%2 := by omega
    omega
  have bound : A.card ≤ if N%2 = 0 then 7 else 8 := by
    rw [←card_image_of_injOn one]
    split
    · rename_i hn
      have s : A.image key ⊆ (range 8).erase 0 := by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        obtain ⟨p,o,_⟩ := info x hx
        simp only [mem_erase,mem_range,wt,key,useful] at p o ⊢
        omega
      exact (card_le_card s).trans (by decide)
    have s : A.image key ⊆ range 8 := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      apply mem_range.mpr
      unfold key
      omega
    exact (card_le_card s).trans (by decide)
  have split : U.card ≤ A.card + (U ∩ (grid N).toFinset).card := by
    have eq : U = A ∪ (U ∩ (grid N).toFinset) := by ext x;simp [A]
    exact (congrArg card eq).trans_le (card_union_le _ _)
  omega

public lemma reduce (e : Fin 4 ≃ D) (g : I → D → ℝ) (p : Premise N g) :
    ∃ U : Finset Q, U.card = Fintype.card I ∧ Clean N U ∧
      (∀ x ∈ U, 0 < wt x ∧ wt x ≤ N) ∧ (∀ x ∈ U, useful x) ∧ Set.InjOn code U := by
  have minimal : Minimal (avg (N := N) g) := by
    constructor
    · intro w h
      obtain ⟨i,le⟩ := p.1 w
      exact le.not_gt ((div_pos_iff_of_pos_right (pos_cost w)).mp (h i))
    intro i
    obtain ⟨w,win⟩ := p.2 i
    exact ⟨w,fun j hj => div_pos (win j hj) (pos_cost w)⟩
  obtain ⟨b,_,no,havew⟩ := contacts minimal
  choose w hw ne using fun i => odd_contact (havew i)
  let v := fun i => pack e (w i).val
  have inject {i j} (eq : code (v i) = code (v j)) : i = j := by
    by_contra ij
    obtain ⟨z,hz⟩ := midpoint_exists (u := w i) (w := w j) (encoded e _ _ eq)
    apply no z
    intro k
    by_cases kj : k = j
    · subst k
      exact midpoint_win (u := w j) (w := w i)
        (fun t => (hz t).trans (Nat.add_comm _ _)) (contact_le (hw j)) ((hw i).2 j (Ne.symm ij))
    exact midpoint_win hz (contact_le (hw i)) ((hw j).2 k kj)
  let U := univ.image v
  have represented (x) (h : x ∈ U) : ∃ i, v i = x := by simpa [U] using h
  refine ⟨U,?_,?_,?_,?_,?_⟩
  · exact (card_image_of_injective _ (show Function.Injective v from
      fun _ _ h => inject (congrArg code h))).trans card_univ
  · intro x pos cap
    let y : Word D N := ⟨unpack e x,by rwa [size],by rwa [size]⟩
    obtain ⟨k,fail⟩ := not_forall.mp (no y)
    let f := fun u : Q => total (g k) (unpack e u) - b k * (cost (unpack e u):ℝ)
    have val (z : Word D N) : total (g k) z.val - b k * (cost z.val : ℝ) =
        (avg g k z-b k) * (cost z.val : ℝ) := by
      rw [avg,sub_mul,div_mul_cancel₀ _ (pos_cost z).ne']
    have form (i) : f (v i) = (avg g k (w i)-b k) * (cost (w i).val : ℝ) := by
      simp only [f,v,back]
      exact val (w i)
    have nn (u) (hu : u ∈ U) : 0 ≤ f u := by
      obtain ⟨i,rfl⟩ := represented _ hu
      rw [form]
      exact mul_nonneg (sub_nonneg.mpr (contact_le (hw i))) (pos_cost _).le
    have strict (i) (diff : i ≠ k) : 0 < f (v i) := by
      rw [form]
      exact mul_pos (sub_pos.mpr ((hw i).2 k (Ne.symm diff))) (pos_cost _)
    refine ⟨f,(val y).trans_le (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_gt fail)) (pos_cost _).le),?_,?_,nn,?_⟩
    · intro u z
      simp [f,total,cost,unadd,add_mul,sum_add_distrib]
      ring
    · intro c u
      simp [f,total,cost,unmul,mul_assoc,←mul_sum]
      ring
    intro u hu z hz diff
    obtain ⟨i,rfl⟩ := represented _ hu
    obtain ⟨j,rfl⟩ := represented _ hz
    by_cases h : i = k
    · exact add_pos_of_nonneg_of_pos (nn _ hu) (strict j
        (fun e => diff (congrArg v (h.trans e.symm))))
    exact add_pos_of_pos_of_nonneg (strict i h) (nn _ hz)
  · intro x hx
    obtain ⟨i,rfl⟩ := represented _ hx
    have h := size e (v i)
    simp only [v,back] at h
    unfold v
    rw [←h]
    exact (w i).property
  · intro x hx
    obtain ⟨i,rfl⟩ := represented _ hx
    exact alive e _ (ne i)
  intro x hx y hy eq
  obtain ⟨i,rfl⟩ := represented _ hx
  obtain ⟨j,rfl⟩ := represented _ hy
  exact congrArg v (inject eq)

private theorem high (N : ℕ) (checked : avoid N 5 [] (grid N)) :
    H 4 N ≤ 4 + (if N % 2 = 0 then 7 else 8) := by
  apply csSup_le'
  rintro n ⟨I,D,_,_,g,dim,rfl,h⟩
  let e := (Fintype.equivFinOfCardEq dim).symm
  obtain ⟨U,num,good,budget,odd,inj⟩ := reduce e g h
  rw [←num]
  exact limited N U good budget odd inj checked

public theorem four_upper : H 4 3 ≤ 12 ∧ H 4 4 ≤ 11 := by
  exact ⟨high 3 check_three,high 4 check_four⟩

#print axioms four_upper
end Graviterra.Four

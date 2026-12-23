module
public import TetraStereo.Vertices

/-!
# Graviterra · Planar forcing and determination extrema
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Each observed vertex is assigned its largest active normalized direction.
These directions are distinct, and all omit the global minimum. Consecutive
integral directions with quadratic heights attain the resulting bound.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D]
  {A : I → D → ℝ} {H : (D → ℕ) → ℝ} {Q : Finset (D → ℕ)}

private def mass (a b : D) (w : D → ℕ) := (w a:ℝ) + w b
private def ratio (a b : D) (w : D → ℕ) := (w a:ℝ) / mass a b w

private lemma read {a b : D} (ne : a ≠ b) (e : (univ : Finset D) = {a,b})
    (x : D → ℝ) (w : D → ℕ) :
    eval x w = mass a b w * (x b + ratio a b w * (x a - x b)) := by
  unfold eval ratio mass
  rw [e,sum_pair ne]
  by_cases p : (w a:ℝ) + w b = 0
  · have u : (w a:ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (w b)]
    have v : (w b:ℝ) = 0 := by linarith
    rw [u,v]
    simp
  field_simp
  ring

private lemma kernel (law : ∀ p, same A H p) (h : positions A H univ Q)
    (i : I) : vanish (active A H Q i) = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  have e := dimension (active A H Q i)
  rw [(rank_iff law _ _).mp h i (mem_univ _)] at e
  omega

private lemma varied {a b : D} (ne : a ≠ b) (e : (univ : Finset D) = {a,b})
    (law : ∀ p, same A H p) (h : positions A H univ Q) (i : I) (r : ℝ) :
    ∃ w ∈ active A H Q i, ratio a b w ≠ r := by
  by_contra! all
  let z := fun j => if j = a then 1-r else -r
  have za : z a = 1-r := by simp [z]
  have zb : z b = -r := by simp [z,Ne.symm ne]
  have null : z ∈ vanish (active A H Q i) := by
    intro w hw
    rw [read ne e,za,zb,all w hw]
    ring
  rw [kernel law h] at null
  have eq : z = 0 := null
  rw [eq] at za zb
  simp only [Pi.zero_apply] at za zb
  linarith

private lemma ordered {a b : D} (ne : a ≠ b) (e : (univ : Finset D) = {a,b})
    (law : ∀ p, same A H p) (h : positions A H univ Q)
    (i j : I) (slope : A j a - A j b ≤ A i a - A i b)
    (v : D → ℕ) (iv : v ∈ active A H Q i) (jv : v ∈ active A H Q j)
    (top : ∀ w ∈ active A H Q i, ratio a b w ≤ ratio a b v) :
    A i = A j := by
  have pos : 0 < mass a b v := by
    by_contra! bad
    have zero : mass a b v = 0 := le_antisymm bad (by unfold mass; positivity)
    have r : ratio a b v = 0 := by simp [ratio,zero]
    obtain ⟨w,hw,n⟩ := varied ne e law h i 0
    exact n (le_antisymm ((top w hw).trans_eq r) (by unfold ratio mass; positivity))
  have eq := iv.2.trans jv.2.symm
  rw [read ne e,read ne e] at eq
  have equal := mul_left_cancel₀ pos.ne' eq
  have diff : A i - A j ∈ vanish (active A H Q i) := by
    intro w hw
    have le : eval (A i) w ≤ eval (A j) w := by
      rw [read ne e,read ne e]
      apply mul_le_mul_of_nonneg_left _ (by unfold mass; positivity)
      linarith only [equal,mul_nonneg (sub_nonneg.mpr (top w hw)) (sub_nonneg.mpr slope)]
    have eq := le_antisymm le (((law w).1 j).trans_eq hw.2.symm)
    simp only [eval,Pi.sub_apply,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr eq
  rw [kernel law h] at diff
  exact sub_eq_zero.mp diff


/-- Any k nonnegative-normal halfspace vertices in the plane need
at least k+1 measured words, including when repetitions of direction
or a zero word are allowed. -/
theorem planar_bound (hd : Fintype.card D = 2)
    (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : V.Nonempty) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    V.card+1 ≤ Q.card := by
  let _ : Nonempty V := ne.to_subtype
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp (card_univ.trans hd)
  let X := fun i : V => i.val
  obtain ⟨H,law,_,h⟩ := tighten X G Q Subtype.val_injective
    (fun i _ => vertices i.property)
  let S (i : V) := Q.filter fun w => eval (X i) w = H w
  have mem (i : V) (w) : w ∈ S i ↔ w ∈ active X H Q i := mem_filter
  have has (i : V) : (S i).Nonempty := by
    obtain ⟨w,hit,_⟩ := varied ab e law h i 0
    exact ⟨w,(mem i w).mpr hit⟩
  choose f mf max using fun i : V => exists_max_image (S i) (ratio a b) (has i)
  have act (i : V) := (mem i _).mp (mf i)
  have top (i : V) (w) (hw : w ∈ active X H Q i) : ratio a b w ≤ ratio a b (f i) :=
    max i w ((mem i w).mpr hw)
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    rcases le_total (X j a - X j b) (X i a - X i b) with l|l
    · exact ordered ab e law h i j l (f i) (act i) (eq.symm ▸ act j) (top i)
    exact (ordered ab e law h j i l (f j) (act j) (eq ▸ act i) (top j)).symm
  have sub : univ.image f ⊆ Q := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact (act i).1
  obtain ⟨u,hu,low⟩ := exists_min_image Q (ratio a b)
    ((univ_nonempty.image f).mono sub)
  have out : u ∉ univ.image f := by
    intro hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨w,hit,ne⟩ := varied ab e law h i (ratio a b (f i))
    exact ne (le_antisymm (top i w hit) (low w hit.1))
  have lt := card_lt_card (show univ.image f ⊂ Q from ⟨sub,fun he => out (he hu)⟩)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at lt
  exact lt

private def row (a : D) (j : ℕ) : D → ℕ := fun u => if u = a then j else 1
private def point (a : D) (i : ℕ) : D → ℝ :=
  fun u => if u = a then 2*(i:ℝ)+1 else -(i:ℝ)*(i+1)

private lemma eval_row {a b : D} (ab : a ≠ b) (e : (univ : Finset D) = {a,b})
    (x : D → ℝ) (j : ℕ) :
    eval x (row a j) = j*x a + x b := by
  unfold eval
  rw [e,sum_pair ab]
  simp [row,ab.symm]

private lemma gap {a b : D} (ab : a ≠ b) (e : (univ : Finset D) = {a,b})
    (i j : ℕ) :
    (j:ℝ)^2 - eval (point a i) (row a j) = (j-i:ℝ) * ((j:ℝ)-i-1) := by
  rw [eval_row ab e]
  simp [point,ab.symm]
  ring

private lemma below {a b : D} (ab : a ≠ b) (e : (univ : Finset D) = {a,b})
    (i j : ℕ) : eval (point a i) (row a j) ≤ (j:ℝ)^2 := by
  rw [← sub_nonneg,gap ab e]
  rcases le_or_gt j i with h|h
  · have le : (j:ℝ) ≤ i := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have le : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  exact mul_nonneg (by linarith) (by linarith)

private lemma fixed {a b : D} (ab : a ≠ b) (e : (univ : Finset D) = {a,b})
    {x y : D → ℝ} {i j : ℕ} (step : j = i ∨ j = i+1)
    {u v : ℝ} (pu : 0 < u) (pv : 0 < v) (sum : u+v = 1)
    (mid : u • x + v • y = point a i)
    (hx : eval x (row a j) ≤ (j:ℝ)^2) (hy : eval y (row a j) ≤ (j:ℝ)^2) :
    eval x (row a j) = eval (point a i) (row a j) := by
  have tight : eval (point a i) (row a j) = (j:ℝ)^2 := by
    apply eq_of_sub_eq_zero
    rw [← neg_sub,gap ab e]
    rcases step with rfl|rfl <;> push_cast <;> ring
  have eq : u * eval x (row a j) + v * eval y (row a j) = (j:ℝ)^2 := by
    rw [← tight,← mid,eval_row ab e,eval_row ab e,eval_row ab e]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [tight]
  exact hx.eq_or_lt.resolve_right fun lt => by
    linarith only [eq,congrArg (· * (j:ℝ)^2) sum,mul_lt_mul_of_pos_left lt pu,
      mul_le_mul_of_nonneg_left hy pv.le]


theorem planar_examples (hd : Fintype.card D = 2) :
    ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧
      Q.card ≤ Fintype.card I + 1 := by
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp (card_univ.trans hd)
  let f := Fintype.equivFin I
  let A := fun i => point a (f i).val
  let Q := (range (Fintype.card I + 1)).image (row a)
  let G := fun w : D → ℕ => (w a:ℝ)^2
  have height (j) : G (row a j) = (j:ℝ)^2 := by simp [G,row]
  refine ⟨A,G,Q,?_,?_,card_image_le.trans (card_range _).le⟩
  · intro i j eq
    have h := congrFun eq a
    simp [A,point] at h
    apply f.injective
    apply Fin.ext
    exact_mod_cast h
  intro i _
  constructor
  · intro w hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    rw [height]
    exact below ab e _ _
  rintro x hx y hy ⟨u,v,pu,pv,sum,mid⟩
  let r := (f i).val
  have hit (j) (s : j = r ∨ j = r+1) :
      (j:ℝ)*x a + x b = j*A i a + A i b := by
    have hi : r < Fintype.card I := (f i).isLt
    have mem : row a j ∈ Q := mem_image_of_mem _ (mem_range.mpr (by omega))
    rw [← eval_row ab e,← eval_row ab e]
    exact fixed ab e s pu pv sum mid ((hx _ mem).trans_eq (height j)) ((hy _ mem).trans_eq (height j))
  have h₁ := hit r (Or.inl rfl)
  have h₂ := hit (r+1) (Or.inr rfl)
  push_cast at h₂
  ext j
  have m : j ∈ ({a,b} : Finset D) := e ▸ mem_univ j
  rcases mem_insert.mp m with rfl|m
  · linarith only [h₁,h₂]
  obtain rfl := mem_singleton.mp m
  have ax : x a = A i a := by linarith only [h₁,h₂]
  rw [ax] at h₁
  exact add_left_cancel h₁

theorem planar_minima [Nonempty I] (hd : Fintype.card D = 2) :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (2*Fintype.card I+1) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (2*Fintype.card I) := by
  let _ : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ans := envelope_reduction (I := I) (D := D) (fun k => k+1)
    (fun _ _ => le_rfl) (planar_bound hd) (planar_examples hd)
  rw [hd,show Fintype.card I + (Fintype.card I + 1) = 2*Fintype.card I+1 by omega,
    mul_comm (Fintype.card I) 2,min_eq_left (by omega)] at ans
  exact ans

end Graviterra.Ties
end

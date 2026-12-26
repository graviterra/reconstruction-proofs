module
public import TetraStereo.GamePlay

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

namespace Game
variable [Nonempty I] [Nonempty J] {G : Game I J} {α : ℝ}

omit [Nonempty J] in
def normalize (x : I → ℝ) (hx : ∀ i, 0 < x i) : Mix I where
  p i := x i / ∑ k, x k
  nonneg i := (div_pos (hx i) (sum_pos (fun j _ => hx j) univ_nonempty)).le
  prob := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (sum_pos (fun j _ => hx j) univ_nonempty).ne'

omit [Nonempty J] in
theorem norm_pos (x : I → ℝ) (hx : ∀ i, 0 < x i) (i : I) : 0 < (normalize x hx).p i :=
  div_pos (hx i) (sum_pos (fun j _ => hx j) univ_nonempty)

omit [Nonempty I] in
private theorem bound_wait (W : I → J → Prop) (x : Mix I)
    (hx : ∀ i, 0 < x.p i) (hit : ∀ j, ∃ i, ¬ W i j) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ j, (∑ i, x.p i * (if W i j then 1 else 0)) ≤ q := by
  let f (j : J) := ∑ i, x.p i * (if W i j then 1 else 0)
  obtain ⟨j, -, hj⟩ := exists_max_image univ f univ_nonempty
  refine ⟨f j, sum_nonneg (fun i _ => mul_nonneg (hx i).le (by split <;> norm_num)), ?_,
    fun k => hj k (mem_univ _)⟩
  obtain ⟨i,hi⟩ := hit j
  rw [← x.prob]
  apply sum_lt_sum
  · intro k _
    split <;> simp [x.nonneg]
  · exact ⟨i,mem_univ _,by simp [hi,hx]⟩

omit [Nonempty I] [Nonempty J] in
private theorem joint_flip (x : Mix I) (y : Mix J) (f : I → J → ℝ) :
    joint x y f = joint y x (fun j i => f i j) := by
  unfold joint
  rw [sum_comm]
  simp only [mul_comm (x.p _) (y.p _)]

omit [Nonempty I] [Nonempty J] in
private theorem joint_aux (x : Mix I) (y : Mix J) (f : I → J → ℝ) :
    joint x y f = ∑ j, y.p j * ∑ i, x.p i * f i j := by
  rw [joint_flip]
  simp only [joint,mul_sum,mul_assoc]

theorem row_control {x : I → ℝ} (hx : G.rowEqual x α) :
    ∃ q, ∀ c : Col I J, G.Control (fun _ => normalize x hx.1) c α q := by
  obtain ⟨q,hq,hu,hw⟩ := bound_wait G.loop _ (norm_pos x hx.1) hx.2.1
  refine ⟨q, fun c => ⟨hq,hu,fun h => ?_,fun h => ?_⟩⟩
  · rw [joint_aux]
    apply sum_eq_zero
    intro j _
    simp only [normalize,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← sum_mul,hx.2.2 j,zero_mul,mul_zero]
  · rw [joint_aux]
    apply le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) ((c h).nonneg j))
    rw [← sum_mul,(c h).prob,one_mul]

theorem col_control {y : J → ℝ} (hy : G.colEqual y α) :
    ∃ q, ∀ r : Row I J, G.Control r (fun _ => normalize y hy.1) α q := by
  obtain ⟨q,hq,hu,hw⟩ := bound_wait (fun j i => G.loop i j) _ (norm_pos y hy.1) hy.2.1
  refine ⟨q, fun r => ⟨hq,hu,fun h => ?_,fun h => ?_⟩⟩
  · rw [joint_flip,joint_aux]
    apply sum_eq_zero
    intro i _
    simp only [normalize,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← sum_mul,hy.2.2 i,zero_mul,mul_zero]
  · rw [joint_flip,joint_aux]
    apply le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) ((r h).nonneg i))
    rw [← sum_mul,(r h).prob,one_mul]

def Forces (G : Game I J) (α : ℝ) : Prop :=
  (∃ x q, ∀ c : Col I J, G.Control (fun _ => x) c α q) ∧
  (∃ y q, ∀ r : Row I J, G.Control r (fun _ => y) α q)

theorem equalizers_force (H : G.Equalizers α) : G.Forces α := by
  obtain ⟨x,y,hx,hy⟩ := H
  exact ⟨⟨_,row_control hx⟩,⟨_,col_control hy⟩⟩

end Game
end Graviterra.Absorption


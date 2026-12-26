module
public import TetraStereo.SmallTable

@[expose] public section
/-! Graviterra · Mass on the always absorbing action. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


open Game
variable {η : ℝ}

theorem Favored.mass {x : Vec n ℝ} (h : Favored B x)
    (hp : ∀ i, 0 < x i) (he : 1 ≤ B.w 0 * η) :
    1-η < (Game.normalize x hp).p 0 ∧ Eligible x η := by
  let W := B.w 0
  let t := ∑ i : Fin n, x i.succ
  have hw : 0 < W := B.pos 0
  have hη : 0 < η := pos_of_mul_pos_right (zero_lt_one.trans_le he) hw.le
  have h1 : 0 ≤ t := sum_nonneg (fun i _ => (hp _).le)
  have ht : 8*W^2*t ≤ n := by
    simpa [t, W, mul_sum] using
      sum_le_sum (s := univ) (fun i _ => h.2 i)
  have hn : (n:ℝ) ≤ W := by
    have hu := B.dim 0
    push_cast at hu
    change _ ≤ B.w 0
    linarith
  have h2 : 8*W*t ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hw).mp
    rw [mul_one]
    nlinarith
  have h3 : t < η * ∑ j, x j := by
    rw [Fin.sum_univ_succ]
    change t < η * (x 0 + t)
    apply (mul_lt_mul_iff_right₀ hw).mp
    rw [← mul_assoc]
    change 1 ≤ W * η at he
    nlinarith [h.1]
  constructor
  · change _ < x 0 / ∑ j, x j
    rw [lt_div_iff₀ (sum_pos (fun i _ => hp i) univ_nonempty),sub_mul,one_mul]
    nth_rw 1 [Fin.sum_univ_succ]
    linarith
  · exact ⟨hp,fun i => (single_le_sum (f := fun i : Fin n => x i.succ)
      (fun _ _ => (hp _).le) (mem_univ i)).trans_lt h3⟩

theorem Rapid.controls {D : Mat n ℚ} (h : Rapid B D α) (he : 1 ≤ B.w 0*η) (hη : η < 1) :
    (∃ x : Mix (Fin (n+1)), 1-η < x.p 0 ∧ (∀ i, 0 < x.p i) ∧
      ∀ c, (minimal D).Control (fun _ => x) c α η) ∧
    (∃ y : Mix (Fin (n+1)), 1-η < y.p 0 ∧ (∀ j, 0 < y.p j) ∧
      ∀ r, (minimal D).Control r (fun _ => y) α η) := by
  obtain ⟨x,y,fx,fy,hx,hy⟩ := h
  obtain ⟨_,u⟩ := row_control hx
  obtain ⟨_,v⟩ := col_control hy
  obtain ⟨mx,ex⟩ := fx.mass hx.1 he
  obtain ⟨my,ey⟩ := fy.mass hy.1 he
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le he) (B.pos _).le
  refine ⟨⟨_,mx,norm_pos _ hx.1,fun c => ⟨hp.le,hη,(u c).center,
    fun l => quick D ex hp (c l)⟩⟩,_,my,norm_pos _ hy.1,fun r =>
    ⟨hp.le,hη,(v r).center,fun l => ?_⟩⟩
  apply le_trans _ (quick D ey hp (r l))
  unfold joint
  rw [sum_comm]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have eq : (minimal D).waiting i j = (minimal D).waiting j i := by
    by_cases e : i = j
    · rw [e]
    · simp [waiting,minimal,e,Ne.symm e]
  rw [eq,mul_comm ((r l).p j)]

end Graviterra.Absorption.Small

module
public import TetraStereo.GameValues
public import TetraStereo.ConstructionDegree

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
open Graviterra.Construction Game
variable {n : ℕ} {α η : ℝ}

def minimal (B : Mat n ℚ) : Game (Fin (n+1)) (Fin (n+1)) where
  loop i j := i = j ∧ j ≠ 0
  reward i j := B i j

theorem entry (B : Mat n ℚ) (hb : ∀ i j, mask n ℝ i j = 0 → B i j = 0)
    (i j : Fin (n+1)) :
    (minimal B).gap α i j = Construction.cast B i j - α * mask n ℝ i j := by
  by_cases h : i = j ∧ j ≠ 0
  · have eq := hb i j (by simp [mask,h])
    simp only [gap,minimal,mask,Matrix.of_apply,ite_eq_left h,Construction.cast, Matrix.map_apply,eq,map_zero,mul_zero,sub_zero]
  · simp [gap, minimal,h,mask,Construction.cast]

theorem quick (B : Mat n ℚ) {x : Vec n ℝ} (h : Eligible x η) (hη : 0 < η)
    (c : Mix (Fin (n+1))) :
    joint (Game.normalize x h.1) c (minimal B).waiting ≤ η := by
  have lim (j : Fin (n+1)) :
      (∑ i, (Game.normalize x h.1).p i * (minimal B).waiting i j) ≤ η := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [waiting,minimal,hη.le]
    · simpa [waiting,minimal,Game.normalize,div_le_iff₀ (sum_pos (fun k _ => h.1 k) univ_nonempty)]
        using (h.2 i).le
  have eq : joint (Game.normalize x h.1) c (minimal B).waiting =
      ∑ j, c.p j * ∑ i, (Game.normalize x h.1).p i * (minimal B).waiting i j := by
    unfold joint
    rw [sum_comm]
    simp only [mul_sum, mul_assoc, mul_left_comm (c.p _)]
  rw [eq]
  apply le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (lim j) (c.nonneg j))
  rw [← sum_mul,c.prob,one_mul]

theorem minimal_game (ha : Irrational α) (h : IsAlgebraic ℚ α) (hη : 0 < η) (h1 : η < 1)
    (hd : max 3 (minpoly ℚ α).natDegree = n+1) :
    ∃ B : Mat n ℚ, (minimal B).Equalizers α ∧ (minimal B).StrongValue α ∧
      (∃ x : Mix (Fin (n+1)), (∀ i, 0 < x.p i) ∧
        ∀ c, (minimal B).Control (fun _ => x) c α η) ∧
      (∃ y : Mix (Fin (n+1)), (∀ j, 0 < y.p j) ∧
        ∀ r, (minimal B).Control r (fun _ => y) α η) := by
  obtain ⟨B,x,y,hb,hx,hy,hr,hl⟩ := exists_degree_masked α η hη ha h hd
  have hx' : (minimal B).rowEqual x α := by
    refine ⟨hx.1,fun j => ⟨0,fun ⟨e,f⟩ => f e.symm⟩,fun j => ?_⟩
    have hh := congrFun hl j
    change (∑ i, x i * Construction.cast B i j) = α * ∑ i, x i * mask n ℝ i j at hh
    rw [← sub_eq_zero.mpr hh,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [entry _ hb]; ring
  have hy' : (minimal B).colEqual y α := by
    refine ⟨hy.1,fun i => ⟨0,by simp [minimal]⟩,fun i => ?_⟩
    have hh := congrFun hr i
    change (∑ j, Construction.cast B i j * y j) = α * ∑ j, mask n ℝ i j * y j at hh
    rw [← sub_eq_zero.mpr hh,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [entry _ hb]; ring
  have H : (minimal B).Equalizers α := ⟨x,y,hx',hy'⟩
  obtain ⟨_,u⟩ := row_control hx'
  obtain ⟨_,v⟩ := col_control hy'
  refine ⟨B,H,strong H,⟨_,norm_pos _ hx.1,fun c => ⟨hη.le,h1,(u c).center,
    fun l => quick B hx hη (c l)⟩⟩,_,norm_pos _ hy.1,fun r => ⟨hη.le,h1,(v r).center,fun l => ?_⟩⟩
  apply le_trans _ (quick B hy hη (r l))
  unfold joint
  rw [sum_comm]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have he : (minimal B).waiting i j = (minimal B).waiting j i := by
    by_cases eq : i = j
    · rw [eq]
    · simp [waiting,minimal,eq,Ne.symm eq]
  rw [he,mul_comm ((r l).p j)]

end Graviterra.Absorption


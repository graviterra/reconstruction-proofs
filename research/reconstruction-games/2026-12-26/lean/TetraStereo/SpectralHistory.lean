module
public import TetraStereo.SpectralUnique

/-! # Graviterra. Deviations along a live history under perfect monitoring -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset Absorption Absorption.Game Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {a d : ℝ}
variable {x : I → ℝ} {y : J → ℝ}

def tail {K : Type} (r : Hist I J → K) (i : I) (j : J) (h : Hist I J) := r (h ++ [(i,j)])

/-- A response choosing one pure action now, then switching as a function of the observed row. -/
def respond (j : J) (f : I → Col I J) (h : Hist I J) : Mix J :=
  match h.reverse with
  | [] => ⟨fun k => if k=j then 1 else 0, fun k => by split <;> simp,by simp⟩
  | (i,_)::l => f i l.reverse

omit [Fintype I] in
theorem respond_tail (j : J) (f : I → Col I J) (i : I) : tail (respond j f) i j = f i := by
  funext h
  simp [tail,respond]

theorem tail_stage (r : Row I J) (c : Col I J) (i : I) (j : J) (n : ℕ) (h : Hist I J) :
    G.stage r c n (h ++ [(i,j)]) = G.stage (tail r i j) (tail c i j) n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [stage,stage]
    simp only [tail,←List.cons_append,ih]

theorem response_limit (r : Row I J) (j : J) (f : I → Col I J) (z : I → ℝ)
    (h : ∀ i, Tendsto (fun k => G.stage (tail r i j) (f i) k []) atTop (𝓝 (z i))) :
    Tendsto (fun k => G.stage r (respond j f) k []) atTop
      (𝓝 (∑ i, (r []).p i * (if G.loop i j then z i else G.reward i j))) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have eq (n : ℕ) : G.stage r (respond j f) (n+1) [] =
      ∑ i, (r []).p i * (if G.loop i j then G.stage (tail r i j) (f i) n [] else G.reward i j) := by
    rw [stage,joint]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single j]
    · rw [show (respond j f []).p j = 1 by simp [respond],mul_one]
      have he := tail_stage (G:=G) r (respond j f) i j n []
      rw [respond_tail] at he
      simp only [List.nil_append] at he
      rw [he]
    · intro k _ hk; simp [respond,hk]
    · simp
  simp only [eq]
  refine tendsto_finsetSum univ fun i _ => tendsto_const_nhds.mul ?_
  by_cases hl : G.loop i j
  · simpa [hl] using h i
  · simp only [hl,↓reduceIte]; exact tendsto_const_nhds

/-- A necessary condition for security under any criterion that agrees with
convergent expected stage rewards. Direction +1 is maximizing and -1 minimizing. -/
def Secure (G : Game I J) (a d : ℝ) (r : Row I J) : Prop :=
  ∀ c z, Tendsto (fun k => G.stage r c k []) atTop (𝓝 z) → 0 ≤ d*(z-a)

omit [Fintype J] in
theorem baseline (r : Row I J) (j : J) :
    (∑ i, (r []).p i * (if G.loop i j then a else G.reward i j)) - a =
      ∑ i, (r []).p i * G.gap a i j := by
  conv_lhs =>
    rhs
    rw [←one_mul a,←(r []).prob,sum_mul]
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold gap
  split <;> ring

variable [Nonempty I] [Nonempty J] {r : Row I J}

theorem secure_start (hy : G.colEqual y a) (H : Secure G a d r) (hd : d ≠ 0) :
    ∀ j, ∑ i, (r []).p i * G.gap a i j = 0 := by
  obtain ⟨q,hq⟩ := col_control hy
  have hp (j : J) : 0 ≤ d*(∑ i, (r []).p i * G.gap a i j) := by
    have hh := response_limit r j (fun _ _ => Game.normalize y hy.1) (fun _ => a)
      (fun i => (hq (tail r i j)).limit [])
    rw [←baseline]
    exact H _ _ hh
  have he : (∑ j, y j * (d*∑ i, (r []).p i * G.gap a i j)) = 0 := by
    simp only [mul_left_comm (y _) d,←mul_sum]
    rw [mul_eq_zero]
    right
    simp only [mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (y _) ((r []).p _),←mul_sum,hy.2.2,mul_zero,sum_const_zero]
  intro j
  have hn := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hy.1 k).le (hp k))).mp he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (hn j (mem_univ _))).resolve_left (hy.1 j).ne')).resolve_left hd

theorem secure_tail (hy : G.colEqual y a) (H : Secure G a d r) (hd : d ≠ 0) (i : I) (j : J)
    (hp : 0 < (r []).p i) (hl : G.loop i j) : Secure G a d (tail r i j) := by
  intro c z hz
  let f (k : I) : Col I J := if k=i then c else fun _ => Game.normalize y hy.1
  let w (k : I) : ℝ := if k=i then z else a
  obtain ⟨q,hq⟩ := col_control hy
  have hc : ∀ k, Tendsto (fun n => G.stage (tail r k j) (f k) n []) atTop (𝓝 (w k)) := by
    intro k
    by_cases hk : k=i
    · subst k; simpa [f,w] using hz
    · simpa [f,w,hk] using (hq (tail r k j)).limit []
  have hs := H _ _ (response_limit r j f w hc)
  have he : (∑ k, (r []).p k * (if G.loop k j then w k else G.reward k j)) - a =
      (r []).p i*(z-a) := by
    have heq := baseline (G:=G) (a:=a) r j
    rw [secure_start hy H hd] at heq
    conv_lhs => rhs; rw [←sub_eq_zero.mp heq]
    rw [←sum_sub_distrib]
    rw [sum_eq_single i]
    · simp [w,hl];ring
    · intro k _ hk; simp [w,hk]
    · simp
  rw [he,mul_left_comm] at hs
  exact nonneg_of_mul_nonneg_right hs hp

end Graviterra.Spectral

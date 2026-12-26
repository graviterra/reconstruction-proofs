module
public import TetraStereo.GameEndpoint
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sequences

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

namespace Game
variable {G : Game I J} {α : ℝ}

variable {r δ : ℝ}
/-- For a binary-reward table, a win scores 1, a loss costs t, a loop scores 0. -/
def score (G : Game I J) (t : ℝ) (i : I) (j : J) : ℝ :=
  if G.loop i j then 0 else (1+t)*(G.reward i j : ℝ)-t

def word (G : Game I J) (t : ℝ) (z : J → ℕ) :=
  ∀ i, 1 ≤ ∑ j, (z j:ℝ) * G.score t i j

def cut (G : Game I J) (r : ℝ) :=
  ¬ ∃ y : Mix J, ∀ i, 0 < ∑ j, y.p j * G.score r i j

theorem dual [Nonempty I] (hr : 0 < r) (H : G.cut r) :
    ∃ x : Mix I, ∀ j, (∑ i, x.p i * G.gap (r/(1+r)) i j) ≤ 0 := by
  rcases alternative (fun j i => G.score r i j) with h|⟨x,hx⟩
  · exact (H h).elim
  refine ⟨x, fun j => ?_⟩
  have e (i) : G.score r i j = (1+r)*G.gap (r/(1+r)) i j := by
    unfold score gap
    split
    · simp
    · rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
  have h := hx j
  simp only [e,mul_left_comm (x.p _) (1+r), ← mul_sum] at h
  exact nonpos_of_mul_nonpos_right h (by positivity)

omit [Fintype I] in
theorem scaled_word [Nonempty I] {z : J → ℕ} (hw : G.word (r-δ) z) :
    ∃ y : Mix J, (0:ℝ) < ∑ j, (z j:ℝ) ∧
      ∀ i, 1 ≤ (∑ j, (z j:ℝ)) * ∑ j, y.p j * G.score (r-δ) i j := by
  let s := ∑ j, (z j:ℝ)
  have hp : 0 < s := by
    by_contra! he
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun j => (z j:ℝ))
      fun j _ => Nat.cast_nonneg _).mp (he.antisymm (sum_nonneg fun _ _ => Nat.cast_nonneg _))
    have h := hw (Classical.arbitrary I)
    simp [fun j => hz j (mem_univ _)] at h
    exact one_pos.not_ge h
  refine ⟨⟨fun j => (z j:ℝ)/s,fun j => div_nonneg (Nat.cast_nonneg _) hp.le,?_⟩,
    hp,fun i => ?_⟩
  · simp only [← sum_div];exact div_self hp.ne'
  · simp only [div_mul_eq_mul_div,← sum_div]
    rw [show ∑ j,(z j:ℝ) = s from rfl,mul_div_cancel₀ _ hp.ne']
    exact hw i

theorem sharp_estimate (hr : 0 < r) (hd : δ < 1+r) (x : Mix I)
    (hx : ∀ j, (∑ i, x.p i * G.gap (r/(1+r)) i j) ≤ 0)
    (y : Mix J) (s : ℝ) (hp : 0 < s)
    (hw : ∀ i, 1 ≤ s * ∑ j, y.p j * G.score (r-δ) i j) :
    1+r ≤ (δ*s)*(1-joint x y G.waiting) := by
  have lo : 1 ≤ s * joint x y (G.score (r-δ)) := by
    have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hw i) (x.nonneg i)
    simpa only [joint,mul_one,x.prob,mul_sum,mul_assoc,mul_left_comm (x.p _) s] using h
  have hi : joint x y (G.gap (r/(1+r))) ≤ 0 := by
    unfold joint
    rw [sum_comm]
    have h := sum_nonpos (s := univ) fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (y.nonneg j) (hx j)
    simpa only [mul_sum,mul_assoc,mul_left_comm (y.p _) (x.p _)] using h
  have e : (1+r)*joint x y (G.score (r-δ)) =
      ((1+r)*(1+r-δ))*joint x y (G.gap (r/(1+r))) + δ*(1-joint x y G.waiting) := by
    conv_rhs => rhs; rhs; lhs; rw [← joint_const x y 1]
    simp only [joint,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold score gap waiting
    split
    · ring
    · field_simp;ring
  have he : (1+r)*joint x y (G.score (r-δ)) ≤ δ*(1-joint x y G.waiting) :=
    e.le.trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) (sub_nonneg.mpr hd.le)) hi))
  linarith [mul_le_mul_of_nonneg_left lo (show 0 ≤ 1+r by positivity),
    mul_le_mul_of_nonneg_left he hp.le]

theorem sharp_cost [Nonempty I] (hr : 0 < r) (hd : 0 < δ) (h : δ < 1+r) (H : G.cut r)
    {z : J → ℕ} (hw : G.word (r-δ) z) : 1+r ≤ δ * ∑ j,(z j:ℝ) := by
  obtain ⟨x,hx⟩ := dual hr H
  obtain ⟨y,hp,hz⟩ := scaled_word hw
  exact (sharp_estimate hr h x hx y _ hp hz).trans
    (mul_le_of_le_one_right (mul_pos hd hp).le (sub_le_self _ (joint_wait G x y)))


/-- Equality in the asymptotic coefficient forces rationality even for
an arbitrary sequence of feasible words, without optimality assumptions. -/
theorem endpoint [Nonempty I] (hr : 0 < r) (H : G.cut r)
    (d : ℕ → ℝ) (z : ℕ → J → ℕ) (hd : Tendsto d atTop (𝓝 0))
    (hw : ∀ n, G.word (r-d n) (z n))
    (lim : Tendsto (fun n => d n * ∑ j, (z n j:ℝ)) atTop (𝓝 (1+r))) :
    ∃ a : ℚ, (a:ℝ) = r := by
  obtain ⟨x,hx⟩ := dual hr H
  choose y hy hs using fun n => scaled_word (hw n)
  obtain ⟨b,φ,hφ,hb⟩ := compactMix y
  have ha : Tendsto (fun n => joint x (y (φ n)) G.waiting) atTop (𝓝 (joint x b G.waiting)) := by
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_const_nhds.mul (hb j)).mul_const _
  have no : joint x b G.waiting = 0 := by
    have e : 1+r ≤ (1+r)*(1-joint x b G.waiting) := by
      refine ge_of_tendsto ((lim.comp hφ.tendsto_atTop).mul (tendsto_const_nhds.sub ha)) ?_
      have ht := (hd.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (show 0 < 1+r by positivity))
      exact ht.mono fun n hn => sharp_estimate hr hn x hx _ _ (hy (φ n)) (hs (φ n))
    exact le_antisymm (by nlinarith [mul_nonneg hr.le (joint_wait G x b)]) (joint_wait G x b)
  have lo (i) : 0 ≤ ∑ j, b.p j * G.gap (r/(1+r)) i j := by
    have hu : Tendsto (fun n => ∑ j, (y (φ n)).p j * G.score (r-d (φ n)) i j)
        atTop (𝓝 (∑ j, b.p j * G.score r i j)) := by
      refine tendsto_finsetSum _ fun j _ => (hb j).mul ?_
      by_cases e : G.loop i j
      · simp [score,e]
      · simp only [score,e,↓reduceIte]
        have ht : Tendsto (fun n => r-d (φ n)) atTop (𝓝 r) := by
          simpa using (tendsto_const_nhds (x := r)).sub (hd.comp hφ.tendsto_atTop)
        exact ((tendsto_const_nhds.add ht).mul_const _).sub ht
    have he : 0 ≤ ∑ j, b.p j * G.score r i j := ge_of_tendsto hu (Eventually.of_forall fun n =>
      (pos_of_mul_pos_right (one_pos.trans_le (hs (φ n) i)) (hy _).le).le)
    have e (j) : G.score r i j = (1+r)*G.gap (r/(1+r)) i j := by
      unfold score gap
      split
      · simp
      · rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
    simp only [e,mul_left_comm (b.p _) (1+r),← mul_sum] at he
    exact nonneg_of_mul_nonneg_right he (by positivity)
  have h := rational_saddle x b lo hx no
  obtain ⟨a,ea⟩ := (not_not.mp h : r/(1+r) ∈ Set.range ((↑) : ℚ → ℝ))
  refine ⟨a/(1-a),?_⟩
  push_cast
  rw [ea]
  have e : 1-r/(1+r) = 1/(1+r) := by field_simp;ring
  rw [e]
  field_simp

end Game
end Graviterra.Absorption


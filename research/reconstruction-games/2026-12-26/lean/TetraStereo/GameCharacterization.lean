module
public import TetraStereo.GameSaddle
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

private theorem bracket {q C w δ : ℝ} (hw : 0 ≤ w) (hu : w ≤ q) (hq : q < 1)
    (hδ : 0 < δ) (hp : 0 ≤ C) (hC : |α| ≤ C * (1-q)) :
    0 ≤ 0+(α-(α-δ*C))+((1-δ)*(α-δ*C)-α)*w ∧
    0+(α-(α+δ*C))+((1-δ)*(α+δ*C)-α)*w ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hu 1) hp
  have bound := hC.trans h
  have wh : |α*w| ≤ C*(1-w) := by
    rw [abs_mul,abs_of_nonneg hw]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu.trans hq.le)).trans bound
  have k := mul_nonneg (mul_nonneg hδ.le hp) hw
  have a := mul_le_mul_of_nonneg_left (abs_le.mp wh).1 hδ.le
  have b := mul_le_mul_of_nonneg_left (abs_le.mp wh).2 hδ.le
  constructor <;> linarith [mul_nonneg hδ.le k]

theorem saddle_rate [Nonempty I] [Nonempty J] (H : G.StrongValue α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ v ∈ Set.Icc (α-δ*C) (α+δ*C), ∃ r c, G.DiscountSaddle δ v r c := by
  obtain ⟨⟨x,p,_,_,hp,hx⟩,⟨y,r,_,_,hr,hy⟩⟩ := H
  let q := max p r
  have hq : q < 1 := max_lt hp hr
  let C := |α| / (1-q)
  have hC : 0 ≤ C := div_nonneg (abs_nonneg _) (sub_nonneg.mpr hq.le)
  have he : |α| ≤ C*(1-q) := (div_mul_cancel₀ _ (sub_pos.mpr hq).ne').symm.le
  refine ⟨C,hC,fun δ hδ => saddle G (by linarith [mul_nonneg hδ.le hC]) x y ?_ ?_⟩
  · intro j
    have h := (hx (fun _ => point j)).1
    have b := bracket (joint_wait G x (point j))
      ((h.bound []).trans (le_max_left _ r)) hq hδ hC he
    have eq : 0 ≤ joint x (point j) (G.aux δ (α-δ*C)) := by
      rw [aux_joint _ _ _ _ _ α,show joint x (point j) (G.gap α) = 0 from h.center []]
      exact b.1
    simpa [joint,point] using eq
  · intro i
    have h := (hy (fun _ => point i)).1
    have b := bracket (joint_wait G (point i) y)
      ((h.bound []).trans (le_max_right p _)) hq hδ hC he
    have eq : joint (point i) y (G.aux δ (α+δ*C)) ≤ 0 := by
      rw [aux_joint _ _ _ _ _ α,show joint (point i) y (G.gap α) = 0 from h.center []]
      exact b.2
    simpa [joint,point,ite_mul] using eq

theorem has_limit [Nonempty I] [Nonempty J] (H : G.StrongValue α) : G.Limit α := by
  obtain ⟨C,_,hc⟩ := saddle_rate H
  let δ := fun n : ℕ => (1/(2:ℝ))^n
  have hp (n) : 0 < δ n := by unfold δ; positivity
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num)
  choose v hv x y hs using fun n => hc (δ n) (hp n)
  refine ⟨δ,v,x,y,fun n => ⟨hp n,pow_le_one₀ (by norm_num) (by norm_num)⟩,hd,?_,hs⟩
  have h : Tendsto (fun n => δ n*C) atTop (𝓝 0) := by simpa using hd.mul_const C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := α)).sub h)
    (by simpa using (tendsto_const_nhds (x := α)).add h)
    (fun n => (hv n).1) (fun n => (hv n).2)

theorem rational_game (a : ℚ) :
    ∃ G : Game (Fin 1) (Fin 1), G.StrongValue a ∧ G.Limit a ∧ Fintype.card G.continuations = 0 := by
  let G : Game (Fin 1) (Fin 1) := ⟨fun _ _ => False,fun _ _ => a⟩
  have eq : G.Equalizers a :=
    ⟨fun _ => 1,fun _ => 1,by simp [rowEqual,gap,G],by simp [colEqual,gap,G]⟩
  refine ⟨G,strong eq,has_limit (strong eq),Fintype.card_eq_zero_iff.mpr ?_⟩
  exact ⟨fun z => z.property⟩

/-- Deterministic characterization, including both optimal sizes and both
average and discounted payoff certificates. -/
theorem characterization (α : ℝ) :
    IsAlgebraic ℚ α ↔ ∃ (n : ℕ) (G : Game (Fin n) (Fin n)),
      G.Limit α ∧ G.StrongValue α ∧
      (Irrational α → n = max 3 (minpoly ℚ α).natDegree ∧
        Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree) ∧
      (¬Irrational α → n = 1 ∧ Fintype.card G.continuations = 0) := by
  constructor
  · intro h
    by_cases hi : Irrational α
    · obtain ⟨n,G,hn,he,_,hs⟩ := both_minima hi h
      have hn' : 0 < n := by omega
      let : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
      exact ⟨n,G,has_limit hs,hs,fun _ => ⟨hn,he⟩,fun f => (f hi).elim⟩
    · have h' : α ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp hi
      obtain ⟨a,rfl⟩ := h'
      obtain ⟨G,hs,hl,hz⟩ := rational_game a
      exact ⟨1,G,hl,hs,fun h => (hi h).elim,fun _ => ⟨rfl,hz⟩⟩
  · rintro ⟨n,G,h,_⟩
    exact algebraic_limit h

end Game
end Graviterra.Absorption


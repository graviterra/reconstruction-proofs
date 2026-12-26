module
public import TetraStereo.GameLower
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

theorem compactMix (x : ℕ → Mix I) : ∃ (a : Mix I) (φ : ℕ → ℕ),
    StrictMono φ ∧ ∀ i, Tendsto (fun n => (x (φ n)).p i) atTop (𝓝 (a.p i)) := by
  have H (n : ℕ) : (x n).p ∈ Set.Icc (0:I → ℝ) 1 :=
    ⟨(x n).nonneg,fun i => (single_le_sum (f := (x n).p)
      (fun j _ => (x n).nonneg j) (mem_univ i)).trans (x n).prob.le⟩
  obtain ⟨a,ha,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq H
  have he : (∑ i, a i) = 1 := by
    have hu := tendsto_finsetSum univ (fun i _ => tendsto_pi_nhds.mp h i)
    exact tendsto_nhds_unique hu (by simp [Mix.prob])
  exact ⟨⟨a,ha.1,he⟩,φ,hφ,tendsto_pi_nhds.mp h⟩

omit [Fintype J] in
theorem gap_limit {a : Mix I} {x : ℕ → Mix I} {v : ℕ → ℝ}
    (hx : ∀ i, Tendsto (fun n => (x n).p i) atTop (𝓝 (a.p i)))
    (hv : Tendsto v atTop (𝓝 α)) (G : Game I J) (j : J) :
    Tendsto (fun n => ∑ i, (x n).p i * G.gap (v n) i j) atTop
      (𝓝 (∑ i, a.p i * G.gap α i j)) := by
  refine tendsto_finsetSum _ fun i _ => (hx i).mul ?_
  by_cases h : G.loop i j
  · simp only [gap,h,↓reduceIte];exact tendsto_const_nhds
  · simp only [gap,h,↓reduceIte];exact tendsto_const_nhds.sub hv

theorem pos_mass (x : Mix I) : ∃ i, 0 < x.p i := by
  by_contra! h
  have ht := sum_nonpos (s := univ) (fun i _ => h i)
  rw [x.prob] at ht
  exact one_pos.not_ge ht

/-- Saddle conditions for the discounted one-state recursion. At an
absorbing move the same payoff is received immediately and thereafter.
At a loop the continuation value is multiplied by 1-δ. -/
structure DiscountSaddle (G : Game I J) (δ v : ℝ) (x : Mix I) (y : Mix J) : Prop where
  row : ∀ j, δ*v ≤ ∑ i, x.p i * G.gap ((1-δ)*v) i j
  col : ∀ i, (∑ j, y.p j * G.gap ((1-δ)*v) i j) ≤ δ*v

def Limit (G : Game I J) (α : ℝ) : Prop :=
  ∃ (δ v : ℕ → ℝ) (x : ℕ → Mix I) (y : ℕ → Mix J),
    (∀ n, 0 < δ n ∧ δ n ≤ 1) ∧ Tendsto δ atTop (𝓝 0) ∧
    Tendsto v atTop (𝓝 α) ∧ ∀ n, G.DiscountSaddle (δ n) (v n) (x n) (y n)

private theorem restrict_win (G : Game I J) (b : Mix J) (x : Mix I) (v : ℝ)
    (h : ∀ j, 0 < ∑ i, x.p i * G.gap v i j) :
    ∃ a : Mix I, (∀ i, 0 < a.p i → ∃ j, 0 < b.p j ∧ ¬G.loop i j) ∧
    ∀ j, 0 < b.p j → 0 < ∑ i, a.p i * G.gap v i j := by
  let hit i := ∃ j, 0 < b.p j ∧ ¬G.loop i j
  let z i := if hit i then x.p i else 0
  have hz (i) : 0 ≤ z i := by unfold z; split; exact x.nonneg _; exact le_rfl
  have eq (j) (hj : 0 < b.p j) : 0 < ∑ i, z i * G.gap v i j := by
    rw [← show (∑ i, x.p i * G.gap v i j) = ∑ i, z i * G.gap v i j by
      refine sum_congr rfl fun i _ => ?_
      by_cases e : G.loop i j
      · simp [gap,e]
      · simp [z,show hit i from ⟨j,hj,e⟩]]
    exact h j
  have p : 0 < ∑ i, z i := by
    refine sum_pos' (fun i _ => hz i) ?_
    by_contra! hf
    obtain ⟨j,hj⟩ := pos_mass b
    have hzero (i) := (hf i (mem_univ _)).antisymm (hz i)
    simpa [hzero] using eq j hj
  refine ⟨⟨fun i => z i / ∑ k, z k,fun i => div_nonneg (hz i) p.le,?_⟩,?_,?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ p.ne']
  · intro i hi
    by_contra hn
    change ¬ hit i at hn
    simp [z,hn] at hi
  · intro j hj
    simp only [div_mul_eq_mul_div,← sum_div]
    exact div_pos (eq j hj) p


theorem positive_limit (ha : 0 < α) (H : G.Limit α) :
    ∃ (a : Mix I) (b : Mix J),
    (∀ i, 0 < a.p i → ∃ j, 0 < b.p j ∧ ¬G.loop i j) ∧
    (∀ j, 0 < b.p j → 0 ≤ ∑ i, a.p i * G.gap α i j) ∧
    (∀ i, (∑ j, b.p j * G.gap α i j) ≤ 0) := by
  obtain ⟨δ,v,x,y,hδ,hd,hv,hs⟩ := H
  let t n := (1-δ n)*v n
  have T : Tendsto t atTop (𝓝 α) := by
    simpa [t] using ((tendsto_const_nhds (x := (1:ℝ))).sub hd).mul hv
  obtain ⟨b,ψ,hψ,hb⟩ := compactMix y
  have col (i) : (∑ j, b.p j * G.gap α i j) ≤ 0 := by
    have hc := gap_limit hb (T.comp hψ.tendsto_atTop) G.flip i
    have hz : Tendsto (fun n => δ (ψ n) * v (ψ n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hd.mul hv).comp hψ.tendsto_atTop
    exact le_of_tendsto_of_tendsto hc hz (Eventually.of_forall fun n => (hs (ψ n)).col i)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.eventually (lt_mem_nhds ha))
  have row (n : ℕ) (j : J) : 0 < ∑ i, (x (n+N)).p i * G.gap (t (n+N)) i j :=
    (mul_pos (hδ (n+N)).1 (hN (n+N) (by omega))).trans_le ((hs (n+N)).row j)
  choose z hz hr using fun n => restrict_win G b (x (n+N)) (t (n+N)) (row n)
  obtain ⟨a,φ,hφ,ha'⟩ := compactMix z
  have hu : Tendsto (fun n => t (φ n + N)) atTop (𝓝 α) :=
    T.comp (tendsto_atTop_mono (f := φ) (fun n => Nat.le_add_right (φ n) N) hφ.tendsto_atTop)
  refine ⟨a,b,?_,?_,col⟩
  · intro i hi
    obtain ⟨n,hn⟩ := ((ha' i).eventually (lt_mem_nhds hi)).exists
    exact hz (φ n) i hn
  · intro j hj
    exact ge_of_tendsto (gap_limit ha' hu G j) (Eventually.of_forall fun n => (hr (φ n) j hj).le)

end Game
end Graviterra.Absorption


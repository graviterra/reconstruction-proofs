module
public import TetraStereo.SynthesisPayoff
public import TetraStereo.SpectralUniform

@[expose] public section
/-! Graviterra · Secure terminal and long-run play on every feasible history. -/
noncomputable section
namespace Graviterra.Absorption.Binary
open Finset Matrix Filter Topology Game Module
open scoped Classical IntermediateField
variable {I : Type} [Fintype I] {G : Game I I}
  {u v : Mix I} {θ ε α : ℝ} {l b : ℚ}


open Graviterra.Spectral

theorem average_terminal (G : Game I I) (r : Row I I) (c : Col I I) (h : Hist I I) :
    Tendsto (fun n => G.average r c n h) atTop (𝓝 (G.terminalPayoff r c h)) := by
  have hs := ((tendsto_add_atTop_iff_nat 1).mpr (G.stage_terminal r c h)).cesaro
  simpa only [average,div_eq_mul_inv,mul_comm] using hs

theorem live_stage {r r' : Row I I} {c c' : Col I I}
    (hx : ∀ h, Live G h → (r h).p = (r' h).p)
    (hy : ∀ h, Live G h → (c h).p = (c' h).p) (k : ℕ)
    (h : Hist I I) (hh : Live G h) : G.stage r c k h = G.stage r' c' k h := by
  induction k generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [stage,stage,joint,joint,hx h hh,hy h hh]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    next p =>
      rw [ih ((i,j)::h) (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact p
        · exact hh z hz)]
    · rfl

theorem live_terminal {r r' : Row I I} {c c' : Col I I}
    (hx : ∀ h, Live G h → (r h).p = (r' h).p)
    (hy : ∀ h, Live G h → (c h).p = (c' h).p) :
    G.terminalPayoff r c [] = G.terminalPayoff r' c' [] :=
  tendsto_nhds_unique ((G.stage_terminal r c []).congr'
    (Eventually.of_forall fun k => live_stage hx hy k [] (by simp [Live])))
    (G.stage_terminal r' c' [])

def Optimal (G : Game I I) (u v : Mix I) (α : ℝ) : Prop :=
  (∀ c h, HasSum (G.hit (fun _ => u) c h) 1 ∧ G.terminalPayoff (fun _ => u) c h = α) ∧
  (∀ r h, HasSum (G.hit r (fun _ => v) h) 1 ∧ G.terminalPayoff r (fun _ => v) h = α) ∧
  (∀ r, (∀ c, α ≤ G.terminalPayoff r c []) ↔ ∀ h, Live G h → (r h).p = u.p) ∧
  (∀ c, (∀ r, G.terminalPayoff r c [] ≤ α) ↔ ∀ h, Live G h → (c h).p = v.p) ∧
  (∀ r, UniformRow G α r ↔ ∀ h, Live G h → (r h).p = u.p) ∧
  (∀ c, UniformCol G α c ↔ ∀ h, Live G h → (c h).p = v.p)

theorem Plays.optimal (h : Plays G α u v)
    (hc : ∀ c, G.Control (fun _ => u) c α ε)
    (hr : ∀ r, G.Control r (fun _ => v) α ε) : Optimal G u v α := by
  have lim (d : ℝ) (hd : 0 < d) : ∃ N : ℕ, ∀ n ≥ N, |α| * (1-ε)⁻¹ / n < d ∧ 0 < n := by
    have E : Tendsto (fun n : ℕ => |α| * (1-ε)⁻¹ / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact eventually_atTop.mp ((E.eventually (gt_mem_nhds hd)).and (eventually_gt_atTop 0))
  refine ⟨fun c => (hc c).stop,fun r => (hr r).stop,fun r => ⟨?_,?_⟩,fun c => ⟨?_,?_⟩,
    fun r => ⟨fun h1 => h.2.1 _ h1.max,?_⟩,fun c => ⟨fun h1 => h.2.2 _ h1.min,?_⟩⟩
  · intro x
    apply h.2.1
    intro c z hz
    rw [tendsto_nhds_unique hz (G.stage_terminal r c [])]
    exact x c
  · intro x c
    rw [live_terminal (r':=fun _ => u) (c':=c) x (fun _ _ => rfl),((hc c).stop []).2]
  · intro x
    apply h.2.2
    intro r z hz
    rw [tendsto_nhds_unique hz (G.stage_terminal r c [])]
    exact x r
  · intro x r
    rw [live_terminal (r':=r) (c':=fun _ => v) (fun _ _ => rfl) x,((hr r).stop []).2]
  · intro x d hd
    obtain ⟨N,L⟩ := lim d hd
    refine ⟨N,fun n hn c => ?_⟩
    have e : G.average r c n [] = G.average (fun _ => u) c n [] := by
      unfold average
      congr 1
      exact sum_congr rfl fun k _ => live_stage x (fun _ _ => rfl) _ [] (by simp [Live])
    rw [e]
    linarith [(abs_le.mp ((hc c).uniform (L n hn).2 [])).1,(L n hn).1]
  · intro x d hd
    obtain ⟨N,L⟩ := lim d hd
    refine ⟨N,fun n hn r => ?_⟩
    have e : G.average r c n [] = G.average r (fun _ => v) n [] := by
      unfold average
      congr 1
      exact sum_congr rfl fun k _ => live_stage (fun _ _ => rfl) x _ [] (by simp [Live])
    rw [e]
    linarith [(abs_le.mp ((hr r).uniform (L n hn).2 [])).2,(L n hn).1]

theorem Realizes.optimal (h : Realizes G u v α ε) (he : 0 < ε) (hu : ε < 1) : Optimal G u v α :=
  h.unique.optimal (h.controls he hu).1 (h.controls he hu).2

theorem TwoReward.optimal (h : TwoReward G u v l b α ε) : Optimal G u v α :=
  h.unique.optimal h.row_control h.col_control

end Graviterra.Absorption.Binary

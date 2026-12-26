module
public import TetraStereo.SpectralHistory

/-! # Graviterra. Full degree forces uniqueness at every feasible history -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset Absorption Absorption.Game Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {a d : ℝ}
variable {x : I → ℝ} {y : J → ℝ}

def Live (G : Game I J) (h : Hist I J) := ∀ u ∈ h, G.loop u.1 u.2

def MaxSecure (G : Game I J) (a : ℝ) (r : Row I J) : Prop :=
  ∀ c z, Tendsto (fun k => G.stage r c k []) atTop (𝓝 z) → a ≤ z
def MinSecure (G : Game I J) (a : ℝ) (c : Col I J) : Prop :=
  ∀ r z, Tendsto (fun k => G.stage r c k []) atTop (𝓝 z) → z ≤ a

def turn {K : Type} (r : Hist I J → K) (h : Hist J I) := r (h.map Prod.swap)

theorem turn_stage (r : Row J I) (c : Col J I) (k : ℕ) (h : Hist I J) :
    G.stage (turn c) (turn r) k h = (transpose G).stage r c k (h.map Prod.swap) := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [stage,stage,joint,joint,sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [mul_comm ((turn c h).p i) ((turn r h).p j),ih,List.map_cons]
    rfl

variable [Nonempty I] [Nonempty J]

theorem secure_play (hx : G.rowEqual x a) (hy : G.colEqual y a)
    (hdeg : (minpoly ℚ a).natDegree = Fintype.card I)
    (r : Row I J) (h : Hist I J) (hl : Live G h) (H : Secure G a d r) (hd : d ≠ 0) :
    (r h).p = (Game.normalize x hx.1).p := by
  induction h using List.reverseRecOn generalizing r with
  | nil => exact row_unique hx hy hdeg _ (secure_start hy H hd)
  | append_singleton l ij ih =>
    obtain ⟨i,j⟩ := ij
    have hp : 0 < (r []).p i := by
      rw [row_unique hx hy hdeg _ (secure_start hy H hd)]
      exact norm_pos _ _ _
    exact ih (tail r i j) (fun u hu => hl u (List.mem_append_left _ hu))
      (secure_tail hy H hd i j hp (hl (i,j) (by simp)))

theorem optimal_history (hx : G.rowEqual x a) (hy : G.colEqual y a)
    (hi : (minpoly ℚ a).natDegree = Fintype.card I)
    (hj : (minpoly ℚ a).natDegree = Fintype.card J) :
    (MaxSecure G a (fun _ => Game.normalize x hx.1) ∧
     MinSecure G a (fun _ => Game.normalize y hy.1)) ∧
    (∀ (r : Row I J), MaxSecure G a r → ∀ h, Live G h →
      (r h).p = (Game.normalize x hx.1).p) ∧
    (∀ (c : Col I J), MinSecure G a c → ∀ h, Live G h →
      (c h).p = (Game.normalize y hy.1).p) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro c z hz
    obtain ⟨_,hc⟩ := row_control hx
    exact (tendsto_nhds_unique ((hc c).limit []) hz).le
  · intro r z hz
    obtain ⟨_,hr⟩ := col_control hy
    exact (tendsto_nhds_unique hz ((hr r).limit [])).le
  · intro r hr h hl
    refine secure_play (d:=1) hx hy hi r h hl ?_ one_ne_zero
    intro c z hz
    rw [one_mul]
    exact sub_nonneg.mpr (hr _ _ hz)
  · intro c hc h hl
    have hsec : Secure (transpose G) a (-1) (turn c) := by
      intro r z hz
      have ht : Tendsto (fun k => G.stage (turn r) c k []) atTop (𝓝 z) := by
        have ht : turn (turn c) = c := by
          funext l
          simp [turn,List.map_map,Function.comp_def]
        have he (k : ℕ) : G.stage (turn r) c k [] = (transpose G).stage (turn c) r k [] := by
          simpa only [ht,List.map_nil] using (turn_stage (G:=G) (turn c) r k [])
        simp only [he]; exact hz
      simpa using sub_nonneg.mpr (hc _ _ ht)
    have hli : Live (transpose G) (h.map Prod.swap) := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact hl v hv
    have ht := secure_play (G:=transpose G) hy hx hj (turn c) _ hli hsec (by norm_num)
    simpa [turn,List.map_map,Function.comp_def] using ht

end Graviterra.Spectral

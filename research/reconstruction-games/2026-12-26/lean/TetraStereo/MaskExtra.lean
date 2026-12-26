module
public import TetraStereo.MaskDichotomy

@[expose] public section
/-! Graviterra · An unattained zero infimum with a single extra action. -/
noncomputable section
namespace Graviterra.Absorption.MaskPrice
open Finset Matrix Filter Topology Graviterra.Construction Game
open scoped Classical
variable {n : ℕ} {α η ρ : ℝ}


open Graviterra.Laws
variable {I : Type} [Fintype I] [Nonempty I] {G : Game I I}

theorem Stationary.rapid (h : Stationary G α η) : G.RapidValue α η := by
  obtain ⟨x,y,hx,hy,hr,hc⟩ := h
  refine ⟨has_limit (strong ⟨x,y,hx,hy⟩),fun _ => Game.normalize x hx.1,
    fun _ => Game.normalize y hy.1,?_,?_,fun _ _ => hr,fun _ _ => hc⟩
  · intro c z hz
    obtain ⟨_,h'⟩ := row_control hx
    exact (tendsto_nhds_unique ((h' c).limit []) hz).le
  · intro r z hz
    obtain ⟨_,h'⟩ := col_control hy
    exact (tendsto_nhds_unique hz ((h' r).limit [])).le

theorem positive (ha : Irrational α) (i j : I) (h : ¬ G.loop i j) :
    0 < height G α := by
  apply lt_of_lt_of_le _ (point_le i j)
  rw [Game.gap,ite_eq_right h,abs_pos,sub_ne_zero]
  exact fun e => ha ⟨G.reward i j,e⟩

theorem stationary_pos (ha : Irrational α) (h : Stationary G α η) :
    0 < height G α := by
  let j := Classical.arbitrary I
  obtain ⟨_,_,hx,_,_⟩ := h
  obtain ⟨i,hi⟩ := hx.2.1 j
  exact positive ha i j hi

theorem behavioral_pos (ha : Irrational α) (he : η < 1) (h : G.RapidValue α η) :
    0 < height G α := by
  let j := Classical.arbitrary I
  obtain ⟨_,r,_,_,_,hw,_⟩ := h
  by_cases e : ∀ i, G.loop i j
  · have hi := hw [] (by simp [Spectral.Live]) j
    simp [waiting,e,(r []).prob, not_le.mpr he] at hi
  · obtain ⟨i,hi⟩ := not_forall.mp e
    exact positive ha i j hi

theorem extra_offer (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    (he : 0 < η) (hp : 0 < ρ) :
    ∃ G : Game (Index (n+1)) (Index (n+1)), Stationary G α η ∧ height G α ≤ ρ ∧
      Fintype.card G.continuations = n+1 := by
  obtain ⟨u,hu,hus,hsmall⟩ := small_law (n+1) he
  obtain ⟨B,x,y,_,_,hx,hy,_,_,hr,hc,hw,_⟩ := prescribed_game α ha hd hu hu hus hus
    (half_pos he) hp
  refine ⟨localGame B,⟨x,y,hx,hy,fun j => ?_,fun i => ?_⟩,
    height_le (fun i j => (hw i j).le),localized_count _⟩
  · have ht := local_wait B (Game.normalize x hx.1) (point j) he (fun i _ => by
      simp only [Game.normalize];linarith [(abs_lt.mp (hr (some i))).2,hsmall i])
    simpa [joint,point] using ht
  · have ht := local_wait' B (point i) (Game.normalize y hy.1) he (fun j _ => by
      simp only [Game.normalize];linarith [(abs_lt.mp (hc (some j))).2,hsmall j])
    simpa [joint,point] using ht

theorem zero_of_upper {s : Set ℝ} (h : 0 ∈ lowerBounds s)
    (hu : ∀ ρ : ℝ, 0 < ρ → ∃ x ∈ s, x ≤ ρ) : sInf s = 0 := by
  obtain ⟨x,hx,_⟩ := hu 1 one_pos
  apply le_antisymm _ (le_csInf ⟨x,hx⟩ h)
  by_contra! hp
  obtain ⟨y,hy,hb⟩ := hu _ (half_pos hp)
  linarith [csInf_le (show BddBelow s from ⟨0,h⟩) hy]

theorem extra (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1) (he : 0 < η) :
    Fintype.card (Index (n+1)) = (minpoly ℚ α).natDegree + 1 ∧
    price (Index (n+1)) α η = 0 ∧ behavioral (Index (n+1)) α η = 0 := by
  refine ⟨by simp [Index,hd],zero_of_upper nonnegative ?_,zero_of_upper ?_ ?_⟩
  · intro ρ hp
    obtain ⟨G,h,hu,_⟩ := extra_offer ha hd he hp
    exact ⟨_,⟨G,h,rfl⟩,hu⟩
  · rintro _ ⟨G,_,rfl⟩
    exact (abs_nonneg _).trans (point_le none none)
  · intro ρ hp
    obtain ⟨G,h,hu,_⟩ := extra_offer ha hd he hp
    exact ⟨_,⟨G,h.rapid,rfl⟩,hu⟩

end Graviterra.Absorption.MaskPrice

module
public import TetraStereo.ConstructionThreshold
public import TetraStereo.RectangularPlay
public import TetraStereo.RectangularOptimal

@[expose] public section
/-! Graviterra · Stationary and behavioral versions of the price. -/
noncomputable section
namespace Graviterra.Absorption.MaskPrice
open Finset Matrix Filter Topology Graviterra.Construction Graviterra.Spectral Game
open scoped Classical
variable {n : ℕ} {α η ρ : ℝ}


variable {I : Type} [Fintype I] [Nonempty I] {G : Game I I}

def Stationary (G : Game I I) (α η : ℝ) : Prop :=
  ∃ x y, ∃ (hx : G.rowEqual x α) (hy : G.colEqual y α),
    (∀ j, (∑ i, (Game.normalize x hx.1).p i * G.waiting i j) ≤ η) ∧
    (∀ i, (∑ j, (Game.normalize y hy.1).p j * G.waiting i j) ≤ η)

theorem stationary_iff (ha : α ≠ 0)
    (hd : (minpoly ℚ α).natDegree = Fintype.card I) :
    Stationary G α η ↔ G.RapidValue α η := by
  constructor
  · rintro ⟨x,y,hx,hy,hr,hc⟩
    obtain ⟨⟨h1,h2⟩,_,_⟩ := optimal_history hx hy hd hd
    exact ⟨has_limit (strong ⟨x,y,hx,hy⟩),_,_,h1,h2,fun _ _ => hr,fun _ _ => hc⟩
  · rintro ⟨hlim,r,c,hr,hc,hw,hv⟩
    obtain ⟨x,y,hx,hy⟩ := limit_equalizers ha hlim hd hd
    obtain ⟨_,hu,ht⟩ := optimal_history hx hy hd hd
    have hl : Live G [] := by simp [Live]
    exact ⟨x,y,hx,hy,fun j => by rw [← hu r hr [] hl];exact hw [] hl j,
      fun i => by rw [← ht c hc [] hl];exact hv [] hl i⟩

def height (G : Game I I) (α : ℝ) : ℝ := univ.sup' univ_nonempty
  fun t : I × I => |G.gap α t.1 t.2|

theorem point_le (i j : I) : |G.gap α i j| ≤ height G α :=
  le_sup' (fun t : I × I => |G.gap α t.1 t.2|) (mem_univ (i,j))

theorem height_le (h : ∀ i j, |G.gap α i j| ≤ ρ) : height G α ≤ ρ :=
  sup'_le univ_nonempty _ (fun t _ => h t.1 t.2)

def prices (I : Type) [Fintype I] [Nonempty I] (α η : ℝ) : Set ℝ :=
  {v | ∃ G : Game I I, Stationary G α η ∧ v = height G α}

def price (I : Type) [Fintype I] [Nonempty I] (α η : ℝ) : ℝ := sInf (prices I α η)

def behavioral (I : Type) [Fintype I] [Nonempty I] (α η : ℝ) : ℝ :=
  sInf {v | ∃ G : Game I I, G.RapidValue α η ∧ v = height G α}

theorem identical (ha : α ≠ 0) (hd : (minpoly ℚ α).natDegree = Fintype.card I) :
    price I α η = behavioral I α η := by
  simp only [price,prices,behavioral,stationary_iff ha hd]

theorem nonnegative : 0 ∈ lowerBounds (prices I α η) := by
  rintro _ ⟨G,_,rfl⟩
  let i := Classical.arbitrary I
  exact (abs_nonneg _).trans (point_le i i)

theorem price_le (h : Stationary G α η) : price I α η ≤ height G α :=
  csInf_le ⟨0,nonnegative⟩ (show height G α ∈ prices I α η from ⟨G,h,rfl⟩)

end Graviterra.Absorption.MaskPrice

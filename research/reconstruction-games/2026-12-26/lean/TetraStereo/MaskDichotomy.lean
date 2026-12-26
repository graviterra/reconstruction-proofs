module
public import TetraStereo.MaskUpper

@[expose] public section
/-! Graviterra · Exact infimum price dichotomy for deterministic recursive games. -/
noncomputable section
namespace Graviterra.Absorption.MaskPrice
open Finset Matrix Filter Topology Graviterra.Construction Game
open scoped Classical
variable {n : ℕ} {α η ρ : ℝ}


theorem cubic (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = 3) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      (prices (Fin 3) α η).Nonempty ∧
      price (Fin 3) α η = behavioral (Fin 3) α η ∧
      c/η ≤ price (Fin 3) α η ∧ price (Fin 3) α η ≤ C/η := by
  obtain ⟨c,hc,lo⟩ := cubic_lower α ha hd
  obtain ⟨C,hC,up⟩ := cubic_upper ha hd
  have he : ∀ᶠ η in 𝓝 (0:ℝ), 3*η < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num)
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [up,self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with η hu hp hη
  obtain ⟨G,hg,hh⟩ := hu
  have hne : (prices (Fin 3) α η).Nonempty := ⟨_,G,hg,rfl⟩
  have ht : (minpoly ℚ α).natDegree = Fintype.card (Fin 3) := by simpa using hd
  refine ⟨hne,identical ha.ne_zero ht,le_csInf hne ?_,(price_le hg).trans hh⟩
  rintro _ ⟨T,st,rfl⟩
  obtain ⟨u,v,x,y,hq,hb,hx,hy,hr,hl,eq⟩ := rapid_matrices ha.ne_zero (n := 2)
    hd (Fintype.card_fin _) (Fintype.card_fin _) ((stationary_iff ha.ne_zero ht).mp st)
  refine lo _ _ x y η _ hp hη hq hb hx hy hr hl (fun i j => ?_)
  rw [eq]
  exact point_le _ _

theorem higher (ha : Irrational α) (hn : n ≠ 0)
    (hd : (minpoly ℚ α).natDegree = n+1+1+1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      (prices (Fin (n+1+1+1)) α η).Nonempty ∧
      price (Fin (n+1+1+1)) α η = behavioral (Fin (n+1+1+1)) α η ∧
      c ≤ price (Fin (n+1+1+1)) α η ∧ price (Fin (n+1+1+1)) α η ≤ C := by
  obtain ⟨c,hc,lo⟩ := full_degree_lower α ha hd
  obtain ⟨C,hC,up⟩ := bounded_upper ha hn hd
  have he : ∀ᶠ η in 𝓝 (0:ℝ), ((↑(n+1+1:ℕ):ℝ)+1)*η < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num)
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with η hp hη
  obtain ⟨G,hg,hh,_⟩ := up η hp
  have hne : (prices (Fin (n+1+1+1)) α η).Nonempty := ⟨_,G,hg,rfl⟩
  have ht : (minpoly ℚ α).natDegree = Fintype.card (Fin (n+1+1+1)) := by simpa using hd
  refine ⟨hne,identical ha.ne_zero ht,le_csInf hne ?_,(price_le hg).trans hh⟩
  rintro _ ⟨T,st,rfl⟩
  obtain ⟨u,v,x,y,hq,_,hx,hy,hr,hl,eq⟩ := rapid_matrices ha.ne_zero
    hd (Fintype.card_fin _) (Fintype.card_fin _) ((stationary_iff ha.ne_zero ht).mp st)
  refine lo _ _ x y hq hr hl (fast_cross hq hη hx hy) _ (fun i j => ?_)
  rw [eq]
  exact point_le _ _

end Graviterra.Absorption.MaskPrice

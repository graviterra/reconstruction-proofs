module
public import TetraStereo.MaskCertificate

@[expose] public section
/-! Graviterra · Upper certificates for the two price regimes. -/
noncomputable section
namespace Graviterra.Absorption.MaskPrice
open Finset Matrix Filter Topology Graviterra.Construction Game
open scoped Classical
variable {n : ℕ} {α η ρ : ℝ}


theorem cubic_upper (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∃ G : Game (Fin 3) (Fin 3), Stationary G α η ∧ height G α ≤ C/η := by
  obtain ⟨_,C,_,hC,h⟩ := fixed_size_rate α ha (n := 2) le_rfl hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with η hη he
  obtain ⟨B,x,y,hb,hx,hy,hr,hl,hh⟩ := hη.1
  have hq : Construction.Binary (mask 2 ℚ) := mask_entries
  have hz (i : Fin 3) : mask 2 ℚ i 0 ≠ 0 := by simp [mask]
  have h0 (j : Fin 3) : mask 2 ℚ 0 j ≠ 0 := by
    by_cases e : 0 = j
    · rw [←e];exact hz _
    · simp [mask,e]
  refine ⟨table (mask 2 ℚ) B,table_stationary hq hb hz h0 hx.1 hy.1
    (normal_wait he hx).1 (normal_wait he hy).2 (by rwa [cast_mask]) (by rwa [cast_mask]),
    height_le fun i j => ?_⟩
  rw [table_gap hq hb,cast_mask]
  exact (hh i j).le

theorem bounded_upper (ha : Irrational α) (hn : n ≠ 0)
    (hd : (minpoly ℚ α).natDegree = n+1+1+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η →
      ∃ G : Game (Fin (n+1+1+1)) (Fin (n+1+1+1)), Stationary G α η ∧ height G α ≤ C ∧
      ∀ i j, G.loop i j ↔ (i=j ∧ j ≠ 0) ∨ (i=(penult n).succ ∧ j=(Fin.last _).succ) := by
  obtain ⟨C,hC,h⟩ := threshold_upper α ha hn hd
  refine ⟨C,hC,fun η he => ?_⟩
  obtain ⟨B,x,y,hb,hx,hy,hw,hv,hr,hl,hh⟩ := h η he
  have hq : Construction.Binary (pattern n ℚ) := extra_binary
  have hz (i) : pattern n ℚ i 0 ≠ 0 := by simp [pattern_zero]
  have h0 (j) : pattern n ℚ 0 j ≠ 0 := by
    rintro e
    rcases (pattern_zero _ _).mp e with ⟨e,ne⟩|⟨e,_⟩
    · exact ne e.symm
    · exact (Fin.succ_ne_zero _) e.symm
  refine ⟨table (pattern n ℚ) B,table_stationary hq hb hz h0 hx hy hw hv
    (by rwa [pattern_cast]) (by rwa [pattern_cast]),height_le fun i j => ?_,pattern_zero⟩
  rw [table_gap hq hb,pattern_cast]
  exact (hh i j).le

end Graviterra.Absorption.MaskPrice

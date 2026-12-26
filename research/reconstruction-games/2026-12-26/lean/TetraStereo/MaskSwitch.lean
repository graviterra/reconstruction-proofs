module
public import TetraStereo.MaskScarcity

@[expose] public section
/-! Graviterra · The sharp one-cell transition at every degree at least four. -/
noncomputable section
namespace Graviterra.Absorption.MaskPrice
open Finset Matrix Filter Topology Graviterra.Construction Game
open scoped Classical
variable {n : ℕ} {α η ρ : ℝ}


def capped (n r : ℕ) (α η : ℝ) : Set ℝ :=
  {v | ∃ G : Game (Fin (n+1)) (Fin (n+1)), Stationary G α η ∧
    Fintype.card G.continuations ≤ r ∧ v = height G α}

def constrained (n r : ℕ) (α η : ℝ) := sInf (capped n r α η)

theorem capped_nonnegative (n r : ℕ) : 0 ∈ lowerBounds (capped n r α η) := by
  rintro _ ⟨G,h,_,rfl⟩
  exact nonnegative (show height G α ∈ prices _ α η from ⟨G,h,rfl⟩)

theorem scarce_upper (ha : Irrational α) (hn : 2 ≤ n) (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∃ G : Game (Fin (n+1)) (Fin (n+1)), Stationary G α η ∧ height G α ≤ C/η ∧ Fintype.card G.continuations = n := by
  obtain ⟨_,C,_,hC,h⟩ := fixed_size_rate α ha hn hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with η hη he
  obtain ⟨B,x,y,hb,hx,hy,hr,hl,hh⟩ := hη.1
  have hq : Construction.Binary (mask n ℚ) := mask_entries
  have hz (i : Fin (n+1)) : mask n ℚ i 0 ≠ 0 := by simp [mask]
  have h0 (j : Fin (n+1)) : mask n ℚ 0 j ≠ 0 := by
    by_cases e : 0 = j
    · rw [←e];exact hz _
    · simp [mask,e]
  refine ⟨table (mask n ℚ) B,table_stationary hq hb hz h0 hx.1 hy.1
    (normal_wait he hx).1 (normal_wait he hy).2 (by rwa [cast_mask]) (by rwa [cast_mask]),
    height_le fun i j => ?_,?_⟩
  · rw [table_gap hq hb,cast_mask]
    exact (hh i j).le
  · have hh' : table (mask n ℚ) B = minimal B := by
      unfold table minimal
      congr 1
      ext i j
      simp [mask]
    rw [hh',minimal_count]


theorem scarce (ha : Irrational α) (hn : 2 ≤ n) (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      (capped n n α η).Nonempty ∧
      c/η ≤ constrained n n α η ∧ constrained n n α η ≤ C/η := by
  obtain ⟨c,hc,lo⟩ := scarce_lower ha hd
  obtain ⟨C,hC,up⟩ := scarce_upper ha hn hd
  have he : ∀ᶠ η in 𝓝 (0:ℝ), ((n:ℝ)+1)*η < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num)
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [up,self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with η hu hp hη
  obtain ⟨G,hg,hh,hg'⟩ := hu
  have hm : height G α ∈ capped n n α η := ⟨G,hg,hg'.le,rfl⟩
  have hne : (capped n n α η).Nonempty := ⟨_,hm⟩
  refine ⟨hne,le_csInf hne ?_,(csInf_le ⟨0,capped_nonnegative _ _⟩ hm).trans hh⟩
  rintro _ ⟨T,st,ht,rfl⟩
  exact lo η hp hη T st ht

theorem additional (ha : Irrational α) (hn : n ≠ 0)
    (hd : (minpoly ℚ α).natDegree = n+1+1+1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      (capped (n+1+1) (n+1+1+1) α η).Nonempty ∧
      c ≤ constrained (n+1+1) (n+1+1+1) α η ∧
      constrained (n+1+1) (n+1+1+1) α η ≤ C := by
  obtain ⟨c,_,hc,_,lo⟩ := higher ha hn hd
  obtain ⟨C,hC,up⟩ := bounded_upper ha hn hd
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [lo,self_mem_nhdsWithin] with η hl hp
  obtain ⟨G,hg,hh,hg'⟩ := up η hp
  have hm : height G α ∈ capped (n+1+1) (n+1+1+1) α η :=
    ⟨G,hg,(pattern_count hg').le,rfl⟩
  have hne : (capped (n+1+1) (n+1+1+1) α η).Nonempty := ⟨_,hm⟩
  refine ⟨hne,le_csInf hne ?_,(csInf_le ⟨0,capped_nonnegative _ _⟩ hm).trans hh⟩
  rintro _ ⟨T,st,_,rfl⟩
  exact hl.2.2.1.trans (price_le st)

end Graviterra.Absorption.MaskPrice

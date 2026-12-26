module
public import TetraStereo.SpectralExtremal
public import TetraStereo.GameValues

/-! # Graviterra. A full-degree binary game near zero has one win in each row and column. -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset Absorption Absorption.Game
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {n : ℕ} {t a : ℝ}

def Binary (G : Game I J) : Prop :=
  ∀ i j, ¬G.loop i j → G.reward i j = 0 ∨ G.reward i j = 1

def Win (G : Game I J) (i : I) (j : J) := ¬G.loop i j ∧ G.reward i j = 1

def transpose (G : Game I J) : Game J I := ⟨fun j i => G.loop i j,fun j i => G.reward i j⟩

def dual (G : Game I J) : Game I J := ⟨G.loop,fun i j => 1-G.reward i j⟩

def Table (G : Game I J) (n : ℕ) : Prop :=
  Binary G ∧ ∃ (p : I ≃ Fin (n+1)) (q : J ≃ Fin (n+1)),
    ∀ i j, (G.loop i j ↔ (q j).val+1=(p i).val) ∧ (Win G i j ↔ q j=p i)

omit [Fintype I] [Fintype J] in
theorem Binary.dual_ok (h : Binary G) : Binary (dual G) := by
  intro i j he
  rcases h i j he with hu|hu <;> simp [dual,hu]

theorem dual_eq (h : G.Equalizers a) : (dual G).Equalizers (1-a) := by
  have he (i : I) (j : J) : (dual G).gap (1-a) i j = -G.gap a i j := by
    simp only [gap,dual,Rat.cast_sub,Rat.cast_one]
    split <;> ring
  obtain ⟨x,y,hx,hy⟩ := h
  exact ⟨x,y,⟨hx.1,hx.2.1,fun j => by simp [he,hx.2.2 j]⟩,
    ⟨hy.1,hy.2.1,fun i => by simp [he,hy.2.2 i]⟩⟩

omit [Fintype I] in
theorem win_balance (h : Binary G) (y : J → ℝ) (i : I) :
    (∑ j, y j * G.gap a i j) = (∑ j ∈ univ.filter (Win G i), y j) -
      a * ((∑ j, y j) - ∑ j ∈ univ.filter (G.loop i), y j) := by
  rw [sum_filter,sum_filter,←sum_sub_distrib,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : G.loop i j
  · simp [gap,he,Win]
  rcases h i j he with hu|hu <;> simp [gap,he,Win,hu] <;> ring

omit [Fintype I] in
theorem normlaw [Nonempty J] {y : J → ℝ} (h : G.colEqual y a) :
    G.colEqual (Game.normalize y h.1).p a := by
  refine ⟨norm_pos _ _,h.2.1,fun i => ?_⟩
  simp only [Game.normalize,div_mul_eq_mul_div,←sum_div,h.2.2 i,zero_div]

omit [Fintype I] in
theorem hasWin {y : J → ℝ} (h : Binary G) (e : G.colEqual y a) (ha : 0 < a) (i : I) :
    ∃ j, Win G i j := by
  obtain ⟨j,hj⟩ := e.2.1 i
  have hs : 0 < (∑ j, y j) - ∑ j ∈ univ.filter (G.loop i), y j := by
    rw [←sum_sdiff_eq_sub (subset_univ _)]
    exact sum_pos (fun k _ => e.1 k) ⟨j,by simp [hj]⟩
  have he := e.2.2 i
  rw [win_balance h] at he
  by_contra! hh
  have hem : univ.filter (Win G i) = ∅ := by ext j; simp [hh]
  rw [hem,sum_empty] at he
  exact (mul_pos ha hs).ne (by linarith)

omit [Fintype I] in
theorem val_positive [Nonempty I] {y : J → ℝ} (h : Binary G) (e : G.colEqual y a)
    (hd : 2 ≤ (minpoly ℚ a).natDegree) : 0 < a := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hn : a ≠ 0 := by intro he; subst a; simp at hd
  by_contra! hh
  have hneg := hh.lt_of_ne hn
  have hs : 0 < ∑ j, y j * G.gap a i j := by
    obtain ⟨j,hj⟩ := e.2.1 i
    refine sum_pos' (fun k _ => mul_nonneg (e.1 k).le ?_) ⟨j,mem_univ _,mul_pos (e.1 j) ?_⟩
    · by_cases he : G.loop i k
      · simp [gap,he]
      rcases h i k he with hw|hw <;> simp [gap,he,hw] <;> linarith
    · rcases h i j hj with hw|hw <;> simp [gap,hj,hw] <;> linarith
  rw [e.2.2 i] at hs
  exact lt_irrefl _ hs

theorem win_permutation (h : Binary G) (x : I → ℝ) (y : Mix J)
    (hx : G.rowEqual x a) (hy : G.colEqual y.p a) (ha : 0 < a) (hs : n*a < 1)
    (hi : Fintype.card I = n+1) (hj : Fintype.card J = n+1) :
    ∃ p : I ≃ J, ∀ i j, Win G i j ↔ p i = j := by
  have hcol (j : J) : ∃ i, Win G i j :=
    hasWin (G:=transpose G) (fun j i => h i j) hx ha j
  have hsum (i : I) : (∑ j ∈ univ.filter (Win G i), y.p j) ≤ a := by
    have he := hy.2.2 i
    rw [win_balance h,y.prob] at he
    have hs' : 0 ≤ ∑ j ∈ univ.filter (G.loop i), y.p j := sum_nonneg fun j _ => y.nonneg j
    nlinarith
  have hub (j : J) : y.p j ≤ a := by
    obtain ⟨i,hij⟩ := hcol j
    exact le_trans (single_le_sum (f:=y.p) (fun k _ => y.nonneg k)
      (mem_filter.mpr ⟨mem_univ _,hij⟩)) (hsum i)
  choose f hf using hasWin h hy ha
  have huniq (i : I) (j : J) (hw : Win G i j) : f i = j := by
    by_contra hne
    let W := univ.filter (Win G i)
    have h2 : 2 ≤ W.card := by
      have hle : {f i,j} ⊆ W := insert_subset (mem_filter.mpr ⟨mem_univ _,hf i⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hw⟩))
      simpa [hne] using card_le_card hle
    have h3 : (univ \ W).card + 1 ≤ n := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,hj]
      have hc := card_le_univ W
      omega
    have hsum' : (∑ j ∈ univ \ W, y.p j) ≤ (univ \ W).card * a := by
      simpa using sum_le_sum (s:=univ \ W) (fun j _ => hub j)
    rw [sum_sdiff_eq_sub (subset_univ _), y.prob] at hsum'
    have h4 : (↑(univ \ W).card + 1 : ℝ) ≤ n := by exact_mod_cast h3
    have h5 : ∑ j ∈ W, y.p j ≤ a := hsum i
    nlinarith
  have hsur : Function.Surjective f := fun j => by
    obtain ⟨i,hw⟩ := hcol j
    exact ⟨i,huniq i j hw⟩
  have hb := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsur,hi.trans hj.symm⟩
  refine ⟨Equiv.ofBijective f hb,fun i j => ?_⟩
  change Win G i j ↔ f i = j
  exact ⟨huniq i j,fun he => he ▸ hf i⟩

end Graviterra.Spectral

module
public import TetraStereo.BinaryLaws
public import TetraStereo.BinaryPrimes
public import TetraStereo.PencilFinal
public import TetraStereo.RankFinal
public import TetraStereo.CountPlan
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset
open scoped Classical IntermediateField
namespace Graviterra.Absorption.Binary
open Game

open Filter Topology
/-- The simultaneous conclusions concern one and the same binary table. -/
structure Realizes {I : Type} [Fintype I] (G : Game I I) (u v : Mix I)
    (α ε : ℝ) : Prop where
  binary : Spectral.Binary G
  strong : G.StrongValue α
  uniform : G.Uniform α
  discounted : G.Discounted α
  limit : G.Limit α
  converges : ∀ r c h, ∃ z, Tendsto (fun k => G.stage r c k h) atTop (𝓝 z)
  unique : Plays G α u v
  row_pos : ∀ i, 0 < u.p i
  col_pos : ∀ j, 0 < v.p j
  row_near : ∀ i, |(Fintype.card I:ℝ)*u.p i - 1| < ε
  col_near : ∀ j, |(Fintype.card I:ℝ)*v.p j - 1| < ε
  row_fast : ∀ w, joint u w G.waiting ≤ ε
  col_fast : ∀ w, joint w v G.waiting ≤ ε
  row_field : IntermediateField.adjoin ℚ (Set.range u.p) = ℚ⟮α⟯
  col_field : IntermediateField.adjoin ℚ (Set.range v.p) = ℚ⟮α⟯
  rank : (center G α).rank + 1 = Fintype.card I
  columns : Distinguishes G
  rows : Distinguishes (Spectral.transpose G)

variable {n p t : ℕ} {α ε μ : ℝ}
  {D Q : Matrix (Fin n) (Fin n) ℚ} {x y : Fin n → ℝ} {P N : Word n p}

theorem compile_game [NeZero n] [Fact p.Prime]
    (hc : Pencil.Coarse α (ε/4) μ D Q x y) (he : 0 < ε) (hu : ε < 1)
    (hi : Irreducible (Polynomial.cyclotomic p ℚ⟮α⟯))
    (ht : 0 < t) (cnt : Counts D Q P N ε t) (cross : Cross P N) :
    ∃ (G : Game (Move n p) (Move n p)) (u v : Mix (Move n p)), Realizes G u v α ε := by
  have dis := fun i j => (cnt i j).2.2.1
  obtain ⟨s,hs⟩ := Graviterra.Rank.choose ℚ⟮α⟯ hi (symb P N α) (in_field α)
    (nonconst dis cross α)
  let u : Mix (Move n p) := ⟨clone p x,fun i => (clone_pos hc.xpos i).le,clone_mass hc.xsum⟩
  let v : Mix (Move n p) := ⟨clone p y,fun j => (clone_pos hc.ypos j).le,clone_mass hc.ysum⟩
  have hx := left_equal cnt s hu hc.xpos hc.left
  have hy := right_equal cnt s hu hc.ypos hc.right
  have H := strong (G:=code P N s) (α:=α) ⟨_,_,hx,hy⟩
  obtain ⟨rank,hopt⟩ := secure u v hx hy (kernel cnt s ht hc.right_unique hs)
  have bin : Spectral.Binary (code P N s) := by
    intro i j _
    simp only [code]
    split <;> simp
  refine ⟨code P N s,u,v,bin,H,H.uniform,H.discounted,has_limit H,all_limits bin,hopt,
    hx.1,hy.1,near he hc.xclose,near he hc.yclose,?_,
    fast v (right_fast cnt s hc.ypos hc.ysum),cloned_field hc.xspan,cloned_field hc.yspan,
    rank,separated dis cross s,?_⟩
  · intro w
    have h : joint w u (Spectral.transpose (code P N s)).waiting ≤ ε := by
      rw [transpose_code]
      exact fast _ (right_fast cnt.flipped (flip s) hc.xpos hc.xsum) _
    rw [joint,sum_comm]
    apply le_trans (le_of_eq _) h
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [mul_comm (u.p i)]
    rfl
  · rw [transpose_code]
    exact separated (fun i j => dis j i) (swapped cross) (flip s)

/-- GAMES §§1–4. Every prescribed algebraic interior target has a single
binary realization with all the stated optimal play guarantees. -/
theorem binary_game (ha : IsAlgebraic ℚ α) (h₀ : 0 < α) (h₁ : α < 1)
    (he : 0 < ε) (hu : ε < 1) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (G : Game I I)
      (u v : Mix I), Realizes G u v α ε := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show 1 - ε/4 < 1 by linarith)
  have hm : (q:ℝ) ∈ ℚ⟮α⟯ := by simp
  obtain ⟨n,hn,D,Q,x,y,hc⟩ := Pencil.coarse α (ε/4) q ha h₀ h₁ (by positivity) hm
    (by linarith) hq'
  let : NeZero n := ⟨hn.ne'⟩
  let := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  obtain ⟨B,hB⟩ := Graviterra.Cyclotomic.large ℚ⟮α⟯
  obtain ⟨p,hp,t,hl,ht,P,N,cnt,cross⟩ := prime_words hc he hu hq hq' B
  obtain ⟨G,u,v,h⟩ := compile_game hc he hu (hB p hp.out hl) ht
    (show Counts D Q P N ε t from cnt) cross
  exact ⟨Move n p,inferInstance,inferInstance,G,u,v,h⟩

end Graviterra.Absorption.Binary

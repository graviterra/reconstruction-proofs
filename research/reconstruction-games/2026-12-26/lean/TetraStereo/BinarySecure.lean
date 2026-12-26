module
public import TetraStereo.BinaryBlocks
public import TetraStereo.LawHistory
public import Mathlib.LinearAlgebra.Matrix.Rank
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset
open scoped Classical IntermediateField
namespace Graviterra.Absorption.Binary
open Game

variable {I : Type} [Fintype I] [Nonempty I] {x y : I → ℝ} {α : ℝ} {G : Game I I}

def center (G : Game I I) (α : ℝ) : Matrix I I ℝ := of (G.gap α)

omit [Nonempty I] in
private theorem rank_null (A : Matrix I I ℝ) :
    A.rank + finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card I := by
  rw [← finrank_range_mulVecLin,LinearMap.finrank_range_add_finrank_ker,finrank_pi]

theorem nullity (hx : G.rowEqual x α) (hy : G.colEqual y α)
    (hr : ∀ v : I → ℝ, (∀ a, ∑ b, G.gap α a b * v b = 0) → ∃ c : ℝ, v = c • y) :
    (center G α).rank + 1 = Fintype.card I ∧
    ∀ v : I → ℝ, (∀ b, ∑ a, v a * G.gap α a b = 0) → ∃ c : ℝ, v = c • x := by
  obtain ⟨a⟩ := ‹Nonempty I›
  have nx : x ≠ 0 := fun e => (hx.1 a).ne' (congrFun e a)
  have ny : y ≠ 0 := fun e => (hy.1 a).ne' (congrFun e a)
  let A := center G α
  have r : LinearMap.ker A.mulVecLin = Submodule.span ℝ {y} := by
    apply le_antisymm
    · intro v hv
      have ev : ∀ a, ∑ b, G.gap α a b * v b = 0 :=
        fun i => congrFun (LinearMap.mem_ker.mp hv) i
      obtain ⟨c,hc⟩ := hr v ev
      exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
      ext i
      change ∑ b, G.gap α i b * y b = 0
      simpa only [mul_comm (y _)] using hy.2.2 i
  have er := rank_null A
  rw [r,finrank_span_singleton ny] at er
  refine ⟨er,?_⟩
  have left (v : I → ℝ) (h : ∀ b, ∑ a, v a * G.gap α a b = 0) :
      v ∈ LinearMap.ker Aᵀ.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext i
    change ∑ b, G.gap α b i * v b = 0
    simpa only [mul_comm (v _)] using h i
  have l : Submodule.span ℝ {x} = LinearMap.ker Aᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem]
      exact left x hx.2.2
    rw [finrank_span_singleton nx]
    have t := rank_null Aᵀ
    rw [rank_transpose] at t
    omega
  intro v hv
  have w := left v hv
  rw [← l,Submodule.mem_span_singleton] at w
  obtain ⟨c,hc⟩ := w
  exact ⟨c,hc.symm⟩

def Plays (G : Game I I) (α : ℝ) (u v : Mix I) :=
  (Spectral.MaxSecure G α (fun _ => u) ∧ Spectral.MinSecure G α (fun _ => v)) ∧
  (∀ r, Spectral.MaxSecure G α r → ∀ h, Spectral.Live G h → (r h).p = u.p) ∧
  (∀ c, Spectral.MinSecure G α c → ∀ h, Spectral.Live G h → (c h).p = v.p)

omit [Nonempty I] in
private theorem unity {u : Mix I} (xs : ∑ i, x i = 1) (h : ∃ c : ℝ, u.p = c • x) :
    u.p = x := by
  obtain ⟨c,hc⟩ := h
  have e := u.prob
  rw [hc] at e
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,xs,mul_one] at e
  rw [hc,e,one_smul]

theorem secure (u v : Mix I) (hx : G.rowEqual u.p α) (hy : G.colEqual v.p α)
    (hr : ∀ z : I → ℝ, (∀ a, ∑ b, G.gap α a b * z b = 0) → ∃ c : ℝ, z = c • v.p) :
    (center G α).rank + 1 = Fintype.card I ∧ Plays G α u v := by
  obtain ⟨rk,hl⟩ := nullity hx hy hr
  have un : Game.normalize u.p hx.1 = u := by
    cases u with
    | mk u _ hu => simp only [Game.normalize,hu,div_one]
  have vn : Game.normalize v.p hy.1 = v := by
    cases v with
    | mk u _ hu => simp only [Game.normalize,hu,div_one]
  refine ⟨rk,?_⟩
  have law := Spectral.law_unique hx hy
    (fun w hw => by rw [un];exact unity u.prob (hl _ hw))
    (fun w hw => by
      rw [vn]
      exact unity v.prob (hr _ fun a => by simpa only [mul_comm (w.p _)] using hw a))
  rw [un,vn] at law
  exact law
end Graviterra.Absorption.Binary

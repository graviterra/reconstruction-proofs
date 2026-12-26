module
public import TetraStereo.SynthesisLeading

@[expose] public section
/-! Graviterra · The absorption mass determines the sharp asymptotic here. -/
noncomputable section
namespace Graviterra.Absorption.Binary
open Finset Matrix Filter Topology Game Module
open scoped Classical IntermediateField
variable {I : Type} [Fintype I] [Nonempty I] {G : Game I I}
  {u v : Mix I} {θ ε α : ℝ} {l b : ℚ}


open Graviterra.Cost Graviterra.Capped
variable {n p t : ℕ} {r μ : ℝ} {D Q : Matrix (Fin n) (Fin n) ℚ}
    {x y : Fin n → ℝ} {P N : Word n p}

/-- Keep the witness shifts and probability vectors visible to calculate
the coefficient for the same table. -/
theorem concrete [NeZero n] [Fact p.Prime]
    (hc : Pencil.Coarse α (ε/4) μ D Q x y) (he : 0 < ε) (hu : ε < 1)
    (hi : Irreducible (Polynomial.cyclotomic p ℚ⟮α⟯))
    (ht : 0 < t) (cnt : Counts D Q P N ε t) (cross : Cross P N) :
    ∃ (s : Shift n p) (u v : Mix (Move n p)), u.p = clone p x ∧ v.p = clone p y ∧
      Realizes (code P N s) u v α ε := by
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
  refine ⟨s,u,v,rfl,rfl,bin,H,H.uniform,H.discounted,has_limit H,all_limits bin,hopt,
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


def lossMass (G : Game I I) (u v : Mix I) :=
  u.p ⬝ᵥ (fun a => ∑ b, (if a ∈ defeats G b then (1:ℝ) else 0) * v.p b)

omit [Nonempty I] in
theorem loss_identity (hr : 0 < r) (h : Realizes G u v (r/(1+r)) ε)
    (he : 0 < ε) (hu : ε < 1) :
    (1+r)*lossMass G u v = 1 - joint u v G.waiting := by
  have hx := ((h.controls he hu).1 (fun _ => v)).center []
  change joint u v (G.gap (r/(1+r))) = 0 at hx
  have h0 := congrArg ((1+r)*·) hx
  rw [mul_zero] at h0
  conv_rhs => rw [←joint_const u v 1,← sub_zero (_ - _),← h0]
  unfold joint lossMass
  rw [dotProduct]
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : G.loop i j
  · simp [defeats,e,waiting,Game.gap]
  rcases h.binary i j e with w|w <;>
    simp [defeats,e,waiting,Game.gap,w] <;> field_simp
  ring

end Graviterra.Absorption.Binary

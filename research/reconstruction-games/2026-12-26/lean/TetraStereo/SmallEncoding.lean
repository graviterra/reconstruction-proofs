module
public import TetraStereo.SmallSpeed

@[expose] public section
/-! Graviterra · Polynomial encoding theorems for SMALL §§4–6. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


open Game
variable {h l : ℕ}

/-- Convert a positive integral multiple of the monic minimal polynomial into
the input certificate. A primitive representative always suffices. -/
theorem source_of_integral {p : Polynomial ℚ} (F : Polynomial ℤ) (d : ℕ)
    (hp : 0 < d) (hd : d ≤ 2^h) (he : F.map (Int.castRingHom ℚ) = (d:ℚ) • p)
    (hb : ∀ i, (F.coeff i).natAbs ≤ 2^h) : Source p h := by
  refine ⟨d,hp,hd,fun i => ⟨F.coeff i,?_,hb i⟩⟩
  simpa [Polynomial.coeff_map] using congrArg (fun q : Polynomial ℚ => q.coeff i) he.symm

/-- At the minimum action count, choose the prescribed continuation error
η with 2⁻ˡ ≤ η < 1. A signed numerator and a positive denominator of each
reward are at most 2^((8(m+h+l+1))^60) in absolute value. -/
theorem minimal_bits (ha : Irrational α) (halg : IsAlgebraic ℚ α)
    (hd : max 3 (minpoly ℚ α).natDegree = n+1) (H : Source (minpoly ℚ α) h)
    {η : ℝ} (he : (2^l:ℝ)⁻¹ ≤ η) (hη : η < 1) :
    ∃ D : Mat n ℚ, (∀ i j, Encoded (budget (n+1) (h+l)) (D i j)) ∧
      (minimal D).Equalizers α ∧ (minimal D).StrongValue α ∧
      (minimal D).Uniform α ∧ (minimal D).Discounted α ∧ (minimal D).Limit α ∧
      (∃ x : Mix (Fin (n+1)), 1-η < x.p 0 ∧ (∀ i, 0 < x.p i) ∧
        ∀ c, (minimal D).Control (fun _ => x) c α η) ∧
      (∃ y : Mix (Fin (n+1)), 1-η < y.p 0 ∧ (∀ j, 0 < y.p j) ∧
        ∀ r, (minimal D).Control r (fun _ => y) α η) := by
  let S := Scale.model (n+1) (h+l)
  obtain ⟨D,hd',hr⟩ := realize_minimum (B := S) ha halg hd H (Scale.raw_lower (by omega))
  have hp : (2:ℝ)^l ≤ S.w 0 := Scale.raw_lower (by omega)
  have ht : 1 ≤ S.w 0*η := by
    rw [mul_comm,←inv_le_iff_one_le_mul₀ (S.pos 0)]
    exact (one_div_le_one_div_of_le (by positivity) hp |> fun hl => by simpa using hl :
      (S.w 0)⁻¹ ≤ ((2:ℝ)^l)⁻¹).trans he
  have hst := strong hr.equalizers
  exact ⟨D,fun i j => (hd'.bits i j).encode (by decide),hr.equalizers,hst,hst.uniform,
    hst.discounted,has_limit hst,hr.controls ht hη⟩

/-- With exactly one extra action, all diagonal pairs continue and all
off-diagonal pairs absorb, with no loss of polynomial encoding size. -/
theorem diagonal_bits (ha : Irrational α) (halg : IsAlgebraic ℚ α)
    (H : Source (minpoly ℚ α) h) :
    ∃ (m : ℕ) (G : Game (Fin (m+1)) (Fin (m+1))),
      m = (minpoly ℚ α).natDegree ∧ G.loop = Eq ∧
      (∀ i j, Encoded (budget m h) (G.reward i j)) ∧
      G.Equalizers α ∧ G.StrongValue α ∧ G.Uniform α ∧ G.Discounted α ∧ G.Limit α := by
  have hd := (minpoly.two_le_natDegree_iff halg.isIntegral).mpr ha
  by_cases e : (minpoly ℚ α).natDegree = 2
  · obtain ⟨G,hl,hb,he⟩ := quad_bits (S := Scale.model 2 h) ha halg e h H
      (Scale.raw_lower le_rfl)
    have hs := strong he
    exact ⟨2,G,e.symm,hl,fun i j => (hb i j).encode (by decide),he,hs,hs.uniform,
      hs.discounted,has_limit hs⟩
  let t := (minpoly ℚ α).natDegree - 1
  have hn : max 3 (minpoly ℚ α).natDegree = t+1 := by dsimp [t];omega
  obtain ⟨D,hg,hr⟩ := realize_minimum (B := Scale.model (t+1) h) ha halg hn H
    (Scale.raw_lower le_rfl)
  have he := split_equal D hr.equalizers
  have hs := strong he
  exact ⟨t+1,splitTable D,by omega,rfl,fun i j => (hg.split_bits i j).encode (by decide),
    he,hs,hs.uniform,hs.discounted,has_limit hs⟩

end Graviterra.Absorption.Small

module
public import TetraStereo.SpectralMatrix

/-! # Graviterra. Sharp radius at full characteristic degree, with or without fixed diagonal -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Polynomial Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : I → Finset I} {n l : ℕ} {t s : ℝ} {z : ℂ}

theorem above_path (g : Endpoint n (n+1) t) (f : Endpoint n n s)
    (hc : Fintype.card I = n+1) (hi : Irreducible (mask ℚ E).charpoly)
    (hz : aeval z (mask ℚ E).charpoly = 0) (hr : t⁻¹ ≤ ‖z‖) :
    (Shape E n (n+1) ∧ z = (t⁻¹:ℝ)) ∨ (Shape E n n ∧ z = (s⁻¹:ℝ)) := by
  have hd := (mask_irr_iff hz).mp hi
  rw [hc] at hd
  obtain ⟨v,hv⟩ := (mask_root _ _).mp hz
  have hu := (inv_le_iff_one_le_mul₀ g.pos).mp hr
  rw [mul_comm] at hu
  obtain ⟨l,hl,hshape⟩ := rigid g hc hv hu hd
  have hb := g.pisot.1.le.trans hr
  rcases hl.2 with rfl | rfl
  · rw [(hshape.charpoly g).1] at hz
    exact Or.inl ⟨hshape,g.other _ hz hb⟩
  · rw [(hshape.charpoly f).1] at hz
    exact Or.inr ⟨hshape,f.other _ hz hb⟩

def winner (n : ℕ) (diag : Bool) := if diag ∨ Odd (n+1) then n+1 else n

theorem winner_size (hn : 2 ≤ n) (d : Bool) : Size n (winner n d) := by
  refine ⟨hn,?_⟩
  unfold winner
  split <;> simp

theorem unique_max {d : Bool} (g : Endpoint n (winner n d) t)
    (hc : Fintype.card I = n+1) (hi : Irreducible (mask ℚ E).charpoly)
    (hdiag : d → ∀ i, i ∉ E i) (hz : aeval z (mask ℚ E).charpoly = 0) :
    t⁻¹ ≤ ‖z‖ ↔ Shape E n (winner n d) ∧ z = (t⁻¹:ℝ) := by
  have hn := g.size.1
  constructor
  · intro hr
    unfold winner at g ⊢
    split at g
    · rename_i hdo
      rw [ite_eq_left hdo]
      obtain ⟨s,f⟩ := endpoint_exists (n:=n) (l:=n) ⟨hn,Or.inr rfl⟩
      rcases above_path g f hc hi hz hr with he|⟨he,rfl⟩
      · exact he
      rcases hdo with hd|ho
      · have := he.no_loop f.size (hdiag hd)
        omega
      have hb := (inv_lt_inv₀ f.pos g.pos).mpr ((parity g f).2 ho)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr f.pos)] at hr
      linarith
    · rename_i hdo
      rw [ite_eq_right hdo]
      obtain ⟨s,f⟩ := endpoint_exists (n:=n) (l:=n+1) ⟨hn,Or.inl rfl⟩
      have heven : Even (n+1) := Nat.not_odd_iff_even.mp (fun h => hdo (Or.inr h))
      have hb := (inv_lt_inv₀ f.pos g.pos).mpr ((parity f g).1 heven)
      rcases above_path f g hc hi hz (hb.le.trans hr) with ⟨_,rfl⟩ | he
      · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr f.pos)] at hr
        linarith
      exact he
  · rintro ⟨_,rfl⟩
    simp [abs_of_pos g.pos]

/-- Every complex root has modulus at most the displayed inverse endpoint. Equality
identifies the matrix up to reindexing and forces the positive real root. -/
theorem extremal {d : Bool} (g : Endpoint n (winner n d) t)
    (hc : Fintype.card I = n+1) (hi : Irreducible (mask ℚ E).charpoly)
    (hdiag : d → ∀ i, i ∉ E i) :
    (∀ z : ℂ, aeval z (mask ℚ E).charpoly = 0 → ‖z‖ ≤ t⁻¹) ∧
    ((∃ z : ℂ, aeval z (mask ℚ E).charpoly = 0 ∧ ‖z‖ = t⁻¹) ↔ Shape E n (winner n d)) := by
  constructor
  · intro z hz
    rcases le_total ‖z‖ t⁻¹ with h|h
    · exact h
    rw [((unique_max g hc hi hdiag hz).mp h).2]
    simp [abs_of_pos g.pos]
  · constructor
    · rintro ⟨z,hz,he⟩
      exact ((unique_max g hc hi hdiag hz).mp he.ge).1
    · intro h
      obtain ⟨y,hy⟩ := h.law g
      exact ⟨(t⁻¹:ℝ),(mask_root _ _).mpr ⟨_,hy.eigen y g.pos⟩,by
        simp [abs_of_pos g.pos]⟩

theorem attainment (hn : 2 ≤ n) (d : Bool) :
    ∃ t : ℝ, Endpoint n (winner n d) t ∧
      Irreducible (mask ℚ (canonical n (winner n d))).charpoly ∧
      (d → ∀ i, i ∉ canonical n (winner n d) i) ∧
      aeval (t⁻¹:ℝ) (mask ℚ (canonical n (winner n d))).charpoly = 0 := by
  obtain ⟨t,g⟩ := endpoint_exists (winner_size hn d)
  have hs := canonical_shape n (winner n d)
  refine ⟨t,g,(hs.charpoly g).2,?_,hs.root g⟩
  intro hd
  rw [winner,ite_eq_left (Or.inl hd)]
  exact canonical_diagonal n

end Graviterra.Spectral

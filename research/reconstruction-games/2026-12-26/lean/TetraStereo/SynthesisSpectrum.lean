module
public import TetraStereo.SynthesisThreshold

@[expose] public section
/-! Graviterra · Real orders, general rival sets and the sharp spectrum. -/
noncomputable section
namespace Graviterra.Cost
open Finset Filter Topology Graviterra.Capped Graviterra.Capped.Peel Graviterra.Endpoint
open scoped Classical IntermediateField
variable {V : Type} [Fintype V] {C : Set V → Set V} {i : V} {A : Set V}
  {r c t : ℝ} {h : ℕ}


variable {α β a : ℝ}

theorem higher {W : ℝ → ℕ} (hab : α < β)
    (ht : Tendsto (fun δ : ℝ => δ^α*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Tendsto (fun δ : ℝ => δ^β*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hz : Tendsto (fun δ : ℝ => δ^(β-α)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (sub_pos.mpr hab)
  have H := hz.mul ht
  rw [zero_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hd
  rw [←mul_assoc,←Real.rpow_add (show 0 < δ from hd),sub_add_cancel]

/-- Local formulation permitting a priori arbitrary real exponents. -/
def LeadingAt (C : Set V → Set V) (i : V) (A : Set V) (r α c : ℝ) :=
  Closed C ∧ (∀ k, ¬Budget C i A r k) ∧ c ≠ 0 ∧
    ∃ W : ℝ → ℕ,
      (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, Budget C i A (r-δ) k ↔ W δ ≤ k) ∧
      Tendsto (fun δ : ℝ => δ^α*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 c)

theorem LeadingAt.forced (hr : 0 < r) (H : LeadingAt C i A r α c) :
    IsAlgebraic ℚ r ∧ (∃ m : ℕ, 0 < m ∧ α = m) ∧ 0 < c ∧ c ∈ ℚ⟮r⟯ ∧
      (α = 1 → 1+r < c ∨ (c = 1+r ∧ ∃ q : ℚ, (q:ℝ) = r)) := by
  obtain ⟨cl,bad,hc,W,least,lim⟩ := H
  obtain ⟨ha,m,a,U,hu,limu,hm,hp,mem,b⟩ :=
    from_local cl hr bad (least.mono fun δ l => ⟨W δ,(l _).mpr le_rfl⟩)
  have l : Tendsto (fun δ : ℝ => δ^(m:ℝ)*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    apply limu.congr'
    filter_upwards [small_delta hr,least] with δ hd hl
    have eq : U δ = W δ := le_antisymm
      ((hu δ hd.1 hd.2.1 _).mp ((hl _).mpr le_rfl))
      ((hl _).mp ((hu δ hd.1 hd.2.1 _).mpr le_rfl))
    rw [eq,Real.rpow_natCast]
  have e : α = (m:ℝ) := by
    rcases lt_trichotomy α (m:ℝ) with lt|eq|gt
    · exact False.elim (hp.ne' (tendsto_nhds_unique l (higher lt lim)))
    · exact eq
    · exact False.elim (hc (tendsto_nhds_unique lim (higher gt l)))
  subst α
  obtain rfl := tendsto_nhds_unique lim l
  exact ⟨ha,⟨m,hm,rfl⟩,hp,mem,fun h => b (by exact_mod_cast h)⟩

/-- Every leading term attained with an arbitrary rival set is attained
with *all* other labels as rivals. The exponent has to be an integer. -/
theorem real_spectrum (hr : 0 < r) :
    (∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (C : Set (Option I) → Set (Option I)),
      LeadingAt C none (Set.range some) r α c) ↔
      IsAlgebraic ℚ r ∧ (∃ m : ℕ, 0 < m ∧ α = m) ∧ 0 < c ∧ c ∈ ℚ⟮r⟯ ∧
      (α = 1 → 1+r < c ∨ (c = 1+r ∧ ∃ q : ℚ, (q:ℝ) = r)) := by
  constructor
  · rintro ⟨I,_,_,C,h⟩
    exact h.forced hr
  · rintro ⟨ha,⟨m,hm,rfl⟩,hp,mem,b⟩
    obtain ⟨I,_,_,C,W,cl,cut,least,lim⟩ :=
      prescription hr ha hm hp mem (fun h => b (by exact_mod_cast h))
    exact ⟨I,inferInstance,inferInstance,C,cl,fun k hk =>
      lt_irrefl r ((cut r hr.le).mp ⟨k,hk⟩),hp.ne',W,least,by simpa using lim⟩

end Graviterra.Cost

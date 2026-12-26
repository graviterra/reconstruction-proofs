module
public import TetraStereo.SynthesisSimultaneous

@[expose] public section
/-! Graviterra · The local threshold definition gives a global cut and a true price. -/
noncomputable section
namespace Graviterra.Cost
open Finset Filter Topology Graviterra.Capped Graviterra.Capped.Peel Graviterra.Endpoint
open scoped Classical IntermediateField
variable {V : Type} [Fintype V] {C : Set V → Set V} {i : V} {A : Set V}
  {r c t : ℝ} {h : ℕ}


theorem transport (cl : Closed C) {u : ℝ} (hu : 0 ≤ u) (le : u ≤ t)
    {k j : ℕ} (kj : k ≤ j) (H : Budget C i A t k) : Budget C i A u j := by
  obtain ⟨z,hz,w⟩ := (possible_iff cl (hu.trans le) i A k).mpr H
  apply (possible_iff cl hu i A j).mp
  refine ⟨z,hz.trans kj,fun a ha => (w a ha).trans <| sum_le_sum fun e _ => ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold rowGap
  split_ifs <;> linarith

theorem global_cut (cl : Closed C) (hr : 0 < r)
    (bad : ∀ k, ¬Budget C i A r k)
    (below : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ k, Budget C i A (r-δ) k) :
    ∀ t : ℝ, 0 ≤ t → ((∃ k, Budget C i A t k) ↔ t < r) := by
  intro t ht
  constructor
  · rintro ⟨k,hk⟩
    exact lt_of_not_ge fun h => bad k (transport cl hr.le h le_rfl hk)
  · intro h
    obtain ⟨δ,⟨k,hk⟩,_,hs⟩ := (below.and (Ioo_mem_nhdsGT (sub_pos.mpr h))).exists
    exact ⟨k,transport cl ht (by linarith) le_rfl hk⟩

/-- A leading term is automatic from the local approach to the threshold.
The least budget W is valid on the entire interval of feasible losses. -/
theorem from_local (cl : Closed C) (hr : 0 < r)
    (bad : ∀ k, ¬Budget C i A r k)
    (below : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ k, Budget C i A (r-δ) k) :
    IsAlgebraic ℚ r ∧ ∃ (m : ℕ) (a : ℝ) (W : ℝ → ℕ),
      (∀ δ : ℝ, 0 < δ → δ ≤ r → ∀ k, Budget C i A (r-δ) k ↔ W δ ≤ k) ∧
      Tendsto (fun δ => δ^m*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 a) ∧
      0 < m ∧ 0 < a ∧ a ∈ ℚ⟮r⟯ ∧
      (m = 1 → 1+r < a ∨ (a = 1+r ∧ ∃ q : ℚ, (q:ℝ) = r)) := by
  have cut := global_cut cl hr bad below
  obtain ⟨ha,m,a,hm,hl⟩ := automatic cl hr cut
  let W := fun δ => price (plus A (C:=C) (i:=i)) (minus A) (r-δ)
  have least (δ : ℝ) (hd : 0 < δ) (hle : δ ≤ r) (k : ℕ) :
      Budget C i A (r-δ) k ↔ W δ ≤ k := by
    have hn := sub_nonneg.mpr hle
    obtain ⟨j,hj⟩ := (cut _ hn).mpr (sub_lt_self r hd)
    let S := {n | possibleAt (plus A (C:=C) (i:=i)) (minus A) (r-δ) n}
    have s : S.Nonempty := ⟨j,(possible_iff cl hn i A j).mpr hj⟩
    constructor
    · exact fun h => Nat.sInf_le (s:=S) ((possible_iff cl hn i A k).mpr h)
    · exact fun h => transport cl hn le_rfl h
        ((possible_iff cl hn i A _).mp (Nat.sInf_mem (s:=S) s))
  have lim : Tendsto (fun δ => δ^m*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 a) := hl.2.2.1
  refine ⟨ha,m,a,W,least,lim,hm,hl.1,hl.2.1,?_⟩
  exact (necessary cl hr hl.1.ne' cut W
    ((small_delta hr).mono fun δ hd => least δ hd.1 hd.2.1) lim).2.2.2.2

end Graviterra.Cost

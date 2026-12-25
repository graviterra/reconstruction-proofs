module
public import TetraStereo.Envelopes
public import TetraStereo.PairTest
public import TetraStereo.ExactTimes

@[expose] public section
/-!
# Graviterra · The two-copy theorem and the spectrum at fixed orders
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Rigidity
open Graviterra.Filtration Graviterra.Scores Graviterra.DelaySpectrum
open scoped Classical

variable {V : Type} [Fintype V] {C : Set V → Set V} {A : Set V} {i : V} {n : ℕ}

theorem possible (cl : Closed C) (hn : 1 ≤ n) :
    Covers C i A n ↔ ∃ (D : Type) (_ : Fintype D) (s : V → D → ℕ),
      closedBy s 1 = C ∧ i ∉ closedBy s n A := by
  constructor
  · exact fun cov => ⟨Column C,inferInstance,binary C,binary_one cl,binary_lower cl hn cov⟩
  rintro ⟨D,inst,s,base,win⟩
  rw [← base]
  exact covers_of_win hn win

theorem necessary (cl : Closed C) (hn : 1 ≤ n) :
    Compatible C i A n ↔ ∀ (D : Type) [Fintype D] (s : V → D → ℕ),
      closedBy s 1 = C → i ∉ closedBy s n A := by
  constructor
  · intro h D inst s base
    rw [← base] at h
    exact win_of_compatible hn h
  intro h
  exact heavy_upper cl le_rfl
    (h _ (table C i (fun _ => n + 1)) (table_one cl i _ (fun _ => Nat.succ_pos _)))

theorem rigidity_at (cl : Closed C) (hn : 1 ≤ n) :
    RigidAt C n ↔ ∀ i A, Covers C i A n → Compatible C i A n := by
  constructor
  · intro fixed i A cov
    obtain ⟨D,inst,s,base,win⟩ := (possible cl hn).mp cov
    apply (necessary cl hn).mpr
    intro E je t ht
    rw [← fixed D E s t base ht]
    exact win
  intro h D E _ _ s t hs ht
  funext A
  ext i
  apply not_iff_not.mp
  constructor
  · exact fun w => (necessary cl hn).mp (h i A ((possible cl hn).mpr
      ⟨D,inferInstance,s,hs,w⟩)) E t ht
  · exact fun w => (necessary cl hn).mp (h i A ((possible cl hn).mpr
      ⟨E,inferInstance,t,ht,w⟩)) D s hs

theorem two_copies (cl : Closed C) :
    (RigidAt C 2 ↔ PairTest C) ∧ (PairTest C ↔ ∀ n, 1 ≤ n → RigidAt C n) := by
  have eq : RigidAt C 2 ↔ PairTest C := rigidity_at cl (by decide)
  exact ⟨eq,fun h n hn => (rigidity_at cl hn).mpr fun i A => amplify cl h i A n,
    fun h => eq.mp (h 2 (by decide))⟩

variable {D : Type} [Fintype D] [Nonempty D] {s : V → D → ℕ}

theorem fixed_order_spectrum (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) :
    (∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      ∀ k, 1 ≤ k → i ∈ closedBy t k A) ∧
    ∀ N, 1 ≤ N → (Covers (closedBy s 1) i A N ↔
      ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
        i ∈ closedBy t (N-1) A ∧ i ∉ closedBy t N A) := by
  constructor
  · obtain ⟨t,same,base,stable⟩ := strict_forever strict i
    exact ⟨t,same,same.strict strict,base,fun k hk => (stable k hk A).mpr hit⟩
  intro N hn
  refine ⟨delay_of_cover strict out hit N,?_⟩
  rintro ⟨t,_,_,base,_,win⟩
  rw [← base]
  exact covers_of_win hn win

end Graviterra.Rigidity
end

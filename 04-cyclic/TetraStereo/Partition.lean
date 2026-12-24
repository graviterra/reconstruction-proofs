module
public import TetraStereo.TriangleRank
public import TetraStereo.Signs

@[expose] public section
/-!
# Graviterra · Upper bound for the number of vertices
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ties
open Finset Graviterra.Cyclic
open scoped Classical
variable {K I D : Type} [Fintype K] [Fintype I] [Fintype D]
set_option maxHeartbeats 900000

theorem split_count (extra : Bool) (d : ℕ) (hd : 2 ≤ d) (hp : d ≤ Fintype.card K)
    (v : I → K → ℝ) (cost : ∀ i, (univ.filter (fun k => v i k ≠ 0)).card ≤ d)
    (upper : ∀ S : Finset I, (∀ i ∈ S, (plus (v i)).card ≤ d/2) →
      S.card + extra.toNat ≤ (Fintype.card K - d + d/2).choose (d/2))
    (lower : ∀ S : Finset I, (∀ i ∈ S, (minus (v i)).card ≤ d-d/2-1) →
      S.card ≤ (Fintype.card K - d + (d-d/2-1)).choose (d-d/2-1)) :
    Fintype.card I + extra.toNat ≤ F d (Fintype.card K) := by
  let S := univ.filter (fun i => (plus (v i)).card ≤ d/2)
  have a := upper S (fun _ h => (mem_filter.mp h).2)
  have b := lower Sᶜ (by
    intro i hi
    have bad : ¬ (plus (v i)).card ≤ d/2 := fun h =>
      (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)
    have t := cost i
    rw [← width] at t
    omega)
  rw [←binomial_split d _ hd hp]
  have := card_add_card_compl S
  omega


theorem fiber_count (extra : Bool) (hd : 2 ≤ Fintype.card D)
    (L : (K → ℝ) →ₗ[ℝ] (D → ℝ)) (surj : Function.Surjective L)
    (c : D → ℝ) (q : I → ℝ) (inj : Function.Injective q)
    (v : I → K → ℝ) (fiber : ∀ i, L (v i) = c)
    (cost : ∀ i, (univ.filter (fun k => v i k ≠ 0)).card ≤ Fintype.card D)
    (z : K → ℝ) (fz : extra = true → L z = c)
    (hp : ∀ i j, q j < q i → ∃ k ∈ plus (v i), v j k = 0)
    (hn : ∀ i j, q i < q j → ∃ k ∈ minus (v i), v j k = 0)
    (hz : extra = true → ∀ i, ∃ k ∈ plus (v i), z k = 0) :
    Fintype.card I + extra.toNat ≤ F (Fintype.card D) (Fintype.card K) := by
  have le : Fintype.card D ≤ Fintype.card K := by
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective surj
  apply split_count extra _ hd le v cost
  · intro S low
    have h (i : S) (k) (hk : k ∈ plus (v i)) : v i k ≠ 0 :=
      (mem_filter.mp hk).2.ne'
    have ii : Function.Injective (fun i : S => q i) := inj.comp Subtype.val_injective
    rw [← Fintype.card_coe]
    cases extra with
    | false =>
      exact triangle_rank L surj c _ ii _ (fun i : S => v i) (fun i => fiber i)
        (fun i => plus (v i)) (fun i => low _ i.property) h (fun i j => hp i j)
    | true =>
      exact triangle_extra L surj c _ ii _ (fun i : S => v i) (fun i => fiber i)
        (fun i => plus (v i)) (fun i => low _ i.property) h (fun i j => hp i j)
        z (fz rfl) (fun i => hz rfl i)
  intro S low
  have h (i : S) (k) (hk : k ∈ minus (v i)) : v i k ≠ 0 :=
    (mem_filter.mp hk).2.ne
  have ii : Function.Injective (fun i : S => -q i) := by
    intro i j e
    exact Subtype.ext (inj (neg_injective e))
  rw [← Fintype.card_coe]
  exact triangle_rank L surj c _ ii _ (fun i : S => v i) (fun i => fiber i)
    (fun i => minus (v i)) (fun i => low _ i.property) h
    (fun i j e => hn i j (neg_lt_neg_iff.mp e))

#print axioms fiber_count
end Graviterra.Ties
end


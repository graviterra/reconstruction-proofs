module
public import TetraStereo.AsymptoticCertified
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


open Poly
theorem closed_plane {K : IntermediateField ℚ ℝ} {p : ℝ × (Unit → ℝ) → Prop}
    (h : Test (Poly.plane K) p) : IsClosed {z | p z} := by
  induction h with
  | bot => simp
  | alt _ _ l r => exact l.union r
  | @block I _ f hf =>
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    obtain ⟨g,u,⟨a,b,_,_,eq⟩,_,e⟩ := hf i
    simp_rw [e,eq]
    fun_prop

variable [Fintype I] {T : ℕ} {c : ℝ}

/-- A search stage. Enumerate T through M, check the dual budgets, then
solve the finite disjunction of LPs at zero perturbation and cost T−1. -/
def Pass (P N : J → Set I) (r : ℝ) (n M T : ℕ) :=
  T ≤ M ∧ Cutoff P N r M n Set.univ T ∧
    Program P N r M n Set.univ (0,fun _ => (T:ℝ)-1)

theorem Leading.halts (h : Leading P N r n c) :
    ∀ᶠ M : ℕ in atTop, ∃ T, Pass P N r n M T := by
  obtain ⟨T,b⟩ := exists_nat_gt (c+1)
  filter_upwards [eventually_ge_atTop T,cutoff_eventual P N r n Set.univ T,h.2.2.2.2.1]
    with M mt cert v
  obtain ⟨y,nn,pf,le⟩ := v
  change (∑ j, y j) ≤ c at le
  exact ⟨T,mt,cert,y,nn,pf,show (∑ j, y j) ≤ (T:ℝ)-1 by linarith⟩

theorem Pass.exact (hr : 0 < r) (ha : IsAlgebraic ℚ r) (h : Leading P N r n c)
    (p : Pass P N r n M T) :
    IsLeast {a : ℝ | Program P N r M n Set.univ (0,fun _ => a)} c := by
  obtain ⟨_,cert,pr⟩ := p
  have cost := h.2.2.2.1 _ _ pr
  have lt : c < (T:ℝ) := by linarith
  have tend := h.2.2.1
  have id0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have t0 : Tendsto (fun δ : ℝ => (M:ℝ)*δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using id0.const_mul (M:ℝ)
  have t1 : Tendsto (fun δ : ℝ => fun _ : Unit => scaled P N r n δ)
      (𝓝[>] (0:ℝ)) (𝓝 (fun _ => c)) := tendsto_pi_nhds.mpr fun _ => tend
  refine ⟨?_,fun a z => h.2.2.2.1 M a z⟩
  apply (closed_plane (program_test P N ha M n Set.univ)).mem_of_tendsto (t0.prodMk_nhds t1)
  obtain ⟨_,_,_,_,rate⟩ := h.2.2.2.2.2
  filter_upwards [small_delta hr,rate,tend.eventually (gt_mem_nhds lt)] with δ hd ok l
  obtain ⟨x,b,win⟩ := ok.1
  let u (j : J) := (x j:ℝ)
  have nn (j) : 0 ≤ u j := Nat.cast_nonneg _
  have bound : δ^n*(∑ j, u j) ≤ scaled P N r n δ :=
    mul_le_mul_of_nonneg_left (by unfold u;exact_mod_cast b) (pow_nonneg hd.1.le _)
  have e : r-(r-δ) = δ := by ring
  have t := cert.sound (t:=r-δ) (τ:=(M:ℝ)*δ) hr (sub_lt_self _ hd.1) (by rw [e])
    (x:=u) (fun j => ⟨x j,rfl⟩) ⟨nn,win⟩ (by rw [e];exact bound.trans (le_of_lt l))
  rw [e] at t
  exact ⟨δ^n • u,fun j => mul_nonneg (pow_nonneg hd.1.le _) (nn j),t,
    (total_scale _ _).le.trans bound⟩


end Graviterra.Capped.Peel

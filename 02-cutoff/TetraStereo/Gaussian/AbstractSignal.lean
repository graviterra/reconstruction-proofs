module
public import TetraStereo.Gaussian.AbstractRecovery
/-!
# Graviterra · Intrinsic readout optimization on complete rank diagrams
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach.Signal
open Filter Topology

/-- Readout optimization with the cost defined by the observed hull of
all preserving endomorphisms. The value z is fixed by the trajectory
maximum at width one. At every output width the optimal readout earns
the same multiple of z, attained by a first-coordinate readout. -/
theorem readout_optimization {W : Type} [AddCommGroup W] (S : System W)
    (s : Contrast S) (c : Decreasing S) (X U : W →+ W)
    (h : Observes S X) (k : Observes S U) (e : prediction S U = 0) :
    (∀ (K : Type) [Fintype K] (F : Family W K) (n : ℕ),
      (S.D _).old (hull S F n) ∧
      (∀ T, Preserves S T → ∀ y ∈ F T, trail T y n ∈ hull S F n) ∧
      ∀ P, (S.D _).old P → (∀ T, Preserves S T → ∀ y ∈ F T, trail T y n ∈ P) →
        hull S F n ≤ P) ∧
    (∀ (K : Type) [Fintype K] (F G : Family W K),
      (∀ T, Preserves S T → F T = G T) → (∀ n, hull S F n = hull S G n) ∧
        cost S U F = cost S U G) ∧
    (∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
      (P : AddSubgroup (I → W)), (S.D I).old P →
      ∀ (b a : J → I) (l : K → I),
        0 ≤ cost S U (response P b a l) ∧
        cost S U (response P b a l) ≤ (S.R J).r (P.map (select W b))) ∧
    (∀ (K : Type) [Fintype K] (F : Family W K), Presents S F →
      Antitone (fun n => size S F (n+1) - size S F n) ∧
      Tendsto (fun n => size S F (n+1) - size S F n) atTop (𝓝 (score S F U)) ∧
      Tendsto (fun n : ℕ => size S F n - ((n:ℝ)+1)*score S F U) atTop (𝓝 (cost S U F))) ∧
    (∀ (K : Type) [Fintype K] (n : ℕ) (P : AddSubgroup (K × Fin (n+2) → W)),
      (S.D _).old P → ∀ j ≥ n, size S (initial n P) j =
        cost S U (initial n P) + ((j:ℝ)+1)*score S (initial n P) U) ∧
    ∀ x : ℝ, 1 ≤ x → ∃ z : ℝ,
      (∀ (K : Type) [Fintype K],
        IsGreatest {y : ℝ | ∃ F : Family W K, Presents S F ∧ net S U X F x = y}
          (Fintype.card K * z)) ∧
      ∀ n : ℕ, (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 → ∀ (K : Type) [Fintype K],
        IsGreatest {y : ℝ | ∃ P, (S.D (K × Fin (n+2))).old P ∧ value S X n x P = y}
          (Fintype.card K * z) ∧
        ∃ P, (S.D (K × Fin (n+2))).old P ∧ Presents S (initial n P) ∧
          value S X n x P = Fintype.card K * z ∧
          net S U X (initial n P) x = Fintype.card K * z := by
  have t := from_graph s h.1 h.2
  have u := from_graph s k.1 k.2
  refine ⟨fun _ _ F n => ⟨named c F n,fun _ a _ b => generates F a b n,
    fun _ p g => least_hull p g⟩,?_,fun _ _ _ _ _ _ _ p => bounds c u e p,
    fun _ _ F f => ⟨increments_decrease c F,increments_limit c u e f,convergence c u e f⟩,?_,?_⟩
  · intro K _ F G eq
    have a (n) : hull S F n = hull S G n := by
      apply le_antisymm
      · apply least_hull (named c G n)
        intro T p y b
        exact generates G p ((eq T p) ▸ b) n
      apply least_hull (named c F n)
      intro T p y b
      exact generates F p ((eq T p).symm ▸ b) n
    refine ⟨a,?_⟩
    unfold cost size score
    simp only [a,eq U u.preserve]
  · intro K _ n P p j hj
    rw [exact_cost c u e p]
    exact sub_eq_iff_eq_add.mp (after c u e p j hj)
  intro x hx
  refine ⟨optimum t.columns x,recovery c t u e hx,?_⟩
  intro n hl hr K _
  obtain ⟨P,p,d,b⟩ := tight c t u e n hl hr K
  exact ⟨t.width_max n x hl hr K,P,p,present p,d,b⟩

#print axioms readout_optimization
end Graviterra.General.Reach.Signal
end

module
public import TetraStereo.AsymptoticTrial
public import TetraStereo.AsymptoticSpectrum
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I]

/-- ONE §5 and THREE-LIMIT §§1–3 starting only with the exact integer
feasibility interval of a disjoint binary matrix pair. The named price
really is its minimum. The LP cutoff is independently checkable. -/
theorem integer_threshold (hr : 0 < r) (dis : ∀ j, Disjoint (P j) (N j))
    (cut : ∀ t : ℝ, 0 ≤ t → ((∃ k, possibleAt P N t k) ↔ t < r)) :
    IsAlgebraic ℚ r ∧
    (∀ t, 0 ≤ t → t < r → IsLeast {k | possibleAt P N t k} (price P N t)) ∧
    ∃ (h : ℕ) (c : ℝ), Run P N r Set.univ h ∧ 1 ≤ h ∧
      h * max (1 + max r (1/r)) ((minpoly ℚ r).natDegree : ℝ) ≤ (Fintype.card I : ℝ) ∧
      Leading P N r h c ∧
      IsLeast {a | ∃ y, Variational P N r h Set.univ y ∧ (∑ j, y j) = a} c ∧
      (∀ᶠ M : ℕ in atTop, ∃ T, Pass P N r h M T) ∧
      (∀ M T, Pass P N r h M T →
        Poly.Test (Poly.plane ℚ⟮r⟯) (Program P N r M h Set.univ) ∧
        IsLeast {a : ℝ | Program P N r M h Set.univ (0,fun _ => a)} c) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
        c-B*δ ≤ scaled P N r h δ ∧
        Cost.normalizedError r c h (fun δ => price P N (r-δ)) δ ≤ B) := by
  have least (t) (ht : 0 ≤ t) (lt : t < r) :
      IsLeast {k | possibleAt P N t k} (price P N t) :=
    ⟨Nat.sInf_mem (s:={k|possibleAt P N t k}) ((cut t ht).mpr lt),
      fun _ h => Nat.sInf_le (s:={k|possibleAt P N t k}) h⟩
  rcases isEmpty_or_nonempty I with empty|ne
  · have ex : possibleAt P N r 0 := ⟨0,by simp,fun i => isEmptyElim i⟩
    exact ((lt_irrefl _) ((cut r hr.le).mp ⟨0,ex⟩)).elim
  have below (t : ℝ) (ht : 0 ≤ t) : Positive P N t ↔ t < r :=
    (integral_positive ht).symm.trans (cut t ht)
  rcases isEmpty_or_nonempty J with empty|inh
  · obtain ⟨x,_,win⟩ := (below 0 le_rfl).mpr hr
    obtain ⟨i⟩ := ne
    have h := win i
    simp at h
  obtain ⟨ha,h,c,run,hp,joint,tests,lead⟩ := finite_threshold hr dis
    (fun t ht => (below t ht).mpr) (fun h => (lt_irrefl _) ((below r hr.le).mp h))
  exact ⟨ha,least,h,c,run,hp,joint,lead,lead.variational hr ha,lead.halts,
    fun M _ p => ⟨tests M,p.exact hr ha lead⟩,
    Cost.rate_bound hr ha lead (Eventually.of_forall fun _ => rfl)⟩


end Graviterra.Capped.Peel

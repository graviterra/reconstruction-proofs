module
public import TetraStereo.AsymptoticPrice
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I] {c : ℝ}

/-- The scaled minimum converges, with both one-sided rates. The coefficient
is the common exact optimum for all sufficiently large enumeration cutoffs. -/
def Leading (P N : J → Set I) (r : ℝ) (n : ℕ) (c : ℝ) :=
  0 < c ∧ c ∈ ℚ⟮r⟯ ∧
  Tendsto (scaled P N r n) (𝓝[>] (0:ℝ)) (𝓝 c) ∧
  (∀ M a, Program P N r M n Set.univ (0,fun _ => a) → c ≤ a) ∧
  (∀ᶠ M : ℕ in atTop, Program P N r M n Set.univ (0,fun _ => c)) ∧
  (∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
    possibleAt P N (r-δ) (price P N (r-δ)) ∧
    c - D*δ ≤ scaled P N r n δ ∧ scaled P N r n δ ≤ c + E*δ^exponent r)

theorem Run.leading (hr : 0 < r) (ha : IsAlgebraic ℚ r)
    (H : Run P N r Set.univ n) (hn : 0 < n) :
    ∃ c : ℝ, Leading P N r n c := by
  have est := H.sandwich hr ha hn
  obtain ⟨_,c,D,E,mem,dp,ep,_,bound,lim⟩ := est.exists
  refine ⟨c,?_,mem,lim,?_,?_,D,E,dp,ep,bound⟩
  · obtain ⟨a,_,ap,_,low⟩ := H.integral hr hn
    apply ap.trans_le
    refine ge_of_tendsto lim ?_
    filter_upwards [small_delta hr,bound] with δ hd h
    have e : r - (r-δ) = δ := by ring
    have l := low (r-δ) (sub_nonneg.mpr hd.2.1) (sub_lt_self _ hd.1)
      (by rw [e];exact hd.2.2)
    simpa [e,scaled] using l.1 _ h.1
  · intro M a pr
    obtain ⟨F,_,up⟩ := pr.upper hr ha
    have t : Tendsto (fun δ : ℝ => a+F*δ^exponent r) (𝓝[>] (0:ℝ)) (𝓝 a) := by
      simpa using (tendsto_const_nhds (x:=a)).add ((root_limit ha).const_mul F)
    refine le_of_tendsto_of_tendsto lim t ?_
    filter_upwards [small_delta hr] with δ hd
    exact (up _ hd.1 hd.2.2).2
  · filter_upwards [est] with M h
    obtain ⟨a,_,_,_,_,_,pr,_,t⟩ := h
    rwa [tendsto_nhds_unique lim t]

/-- ONE §5 and THREE-LIMIT §§1–3 for arbitrary disjoint binary support data.
The coefficient and the program are intrinsic to those data. -/
theorem finite_threshold [Nonempty I] [Nonempty J] (hr : 0 < r)
    (dis : ∀ j, Disjoint (P j) (N j))
    (below : ∀ t, 0 ≤ t → t < r → Positive P N t)
    (no : ¬ Positive P N r) :
    IsAlgebraic ℚ r ∧ ∃ (h : ℕ) (c : ℝ), Run P N r Set.univ h ∧ 1 ≤ h ∧
      h * max (1 + max r (1/r)) ((minpoly ℚ r).natDegree : ℝ) ≤ (Fintype.card I : ℝ) ∧
      (∀ M, Poly.Test (Poly.plane ℚ⟮r⟯) (Program P N r M h Set.univ)) ∧ Leading P N r h c := by
  have ha := (critical_degree dis below hr no).1
  obtain ⟨h,run,hn,hb⟩ := terminate_joint hr dis below no
  obtain ⟨a,lead⟩ := run.leading hr ha hn
  exact ⟨ha,h,a,run,hn,hb,fun M => program_test P N ha M h _,lead⟩


end Graviterra.Capped.Peel

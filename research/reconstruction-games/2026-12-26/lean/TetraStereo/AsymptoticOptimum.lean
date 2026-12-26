module
public import TetraStereo.AsymptoticApprox
public import TetraStereo.AsymptoticLine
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
def Program (P N : J → Set I) (r : ℝ) (M n : ℕ) (S : Set I) (z : ℝ × (Unit → ℝ)) :=
  ∃ y : J → ℝ, (∀ j, 0 ≤ y j) ∧ Profile P N r M z.1 n S y ∧ (∑ j, y j) ≤ z.2 ()

variable [Fintype I]

theorem program_test (P N : J → Set I) (h : IsAlgebraic ℚ r) (M n : ℕ) (S : Set I) :
    Test (plane ℚ⟮r⟯) (Program P N r M n S) := by
  let F := plane ℚ⟮r⟯
  let f : (ℝ × (Unit → ℝ)) × (J → ℝ) → J → ℝ := Prod.snd
  have g : F.Is (fun z => z.1) := Forms.keep line_id
  have ht := test_profile P N h M n S (f:=f) F.coord (Forms.keep g)
  exact (ht.conj (Test.le (Forms.total (f:=f) F.coord)
    (Forms.keep ((line ℚ⟮r⟯).coord ())))).elim

def possibleAt (P N : J → Set I) (t : ℝ) (k : ℕ) :=
  Feasible Set.univ (rowGap P N t) (fun _ => 1) k

omit [Fintype I] in
theorem small_delta (hr : 0 < r) : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ r ∧ δ ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hr : {δ : ℝ | δ < r} ∈ 𝓝 (0:ℝ))
    |>.filter_mono nhdsWithin_le_nhds, (gt_mem_nhds zero_lt_one :
    {δ : ℝ | δ < 1} ∈ 𝓝 (0:ℝ)) |>.filter_mono nhdsWithin_le_nhds] with δ hd hr h1
  exact ⟨hd,le_of_lt hr,le_of_lt h1⟩

theorem Run.optimum (hr : 0 < r) (ha : IsAlgebraic ℚ r)
    (H : Run P N r Set.univ n) (hn : 0 < n) :
    ∀ᶠ M : ℕ in atTop, ∃ c D : ℝ, c ∈ ℚ⟮r⟯ ∧ 0 ≤ c ∧ 0 ≤ D ∧
      Program P N r M n Set.univ (0,fun _ => c) ∧
      ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ k, possibleAt P N (r-δ) k → c ≤ δ^n*k + D*δ := by
  obtain ⟨_,T,_,ht,bound⟩ := H.integral hr hn
  filter_upwards [H.approx hr T ht.le] with M ap
  let p := Program P N r M n Set.univ
  have ex : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      (∀ k, possibleAt P N (r-δ) k → δ^n*k ≤ T → p ((M:ℝ)*δ,fun _ => δ^n*k)) ∧
      ∃ k, possibleAt P N (r-δ) k ∧ δ^n*k ≤ T := by
    filter_upwards [small_delta hr] with δ hd
    have lt : r-δ < r := sub_lt_self _ hd.1
    have e : r-(r-δ) = δ := by ring
    refine ⟨?_,by simpa only [e,possibleAt] using
      (bound _ (sub_nonneg.mpr hd.2.1) lt (e.symm ▸ hd.2.2)).2⟩
    rintro k ⟨x,hx,hw⟩ cost
    let u j : ℝ := x j
    have nn (j) : 0 ≤ u j := Nat.cast_nonneg _
    have le : δ^n*(∑ j, u j) ≤ δ^n*k :=
      mul_le_mul_of_nonneg_left (by unfold u;exact_mod_cast hx) (pow_nonneg hd.1.le _)
    have pf := ap _ _ lt (le_of_eq (congrArg (fun t => (M:ℝ)*t) e))
      u (fun j => ⟨x j,rfl⟩) ⟨nn,hw⟩ (by rw [e];exact le.trans cost)
    rw [e] at pf
    exact ⟨_,fun j => mul_nonneg (pow_nonneg hd.1.le _) (nn j),pf,by rw [←mul_sum];exact le⟩
  have tend : Tendsto (fun δ : ℝ => (M:ℝ)*δ) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa using ((show Continuous (fun d : ℝ => (M:ℝ)*d) by fun_prop).continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)).tendsto
  rcases (program_test P N ha M n Set.univ).lower with no|⟨c,D,hc,cp,dp,pr,lo⟩
  · obtain ⟨δ,⟨w,k,hk,le⟩,⟨hd,_⟩,bad⟩ :=
      (ex.and ((small_delta hr).and (tend.eventually no))).exists
    exact (bad _ (mul_nonneg (Nat.cast_nonneg _) hd.le) (by positivity) (w k hk le)).elim
  refine ⟨c,D*M,hc,cp,mul_nonneg dp (Nat.cast_nonneg _),pr,?_⟩
  filter_upwards [ex,small_delta hr,tend.eventually lo] with δ e hδ l
  intro k hk
  have hd := hδ.1
  rw [mul_assoc D]
  have l' (k : ℕ) (h : possibleAt P N (r-δ) k) (a : δ^n*k ≤ T) :=
    l _ (mul_nonneg (Nat.cast_nonneg _) hd.le) (by positivity) (e.1 _ h a)
  rcases le_or_gt (δ^n*k) T with le|gt
  · exact l' k hk le
  obtain ⟨z,hz,hT⟩ := e.2
  exact (l' z hz hT).trans (add_le_add_left (hT.trans gt.le) _)


end Graviterra.Capped.Peel

module
public import TetraStereo.AsymptoticSearch
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I] {A : I → J → ℝ} {b : I → ℝ}

def Domain (n : ℕ) (z : J → ℝ) :=
  (∀ j, 0 ≤ z j) ∧ (n = 0 → IntegralCounts z)

def Down (A : I → J → ℝ) (n : ℕ) :=
  {b : I → ℝ | ∃ z, Domain n z ∧ ∀ i, b i ≤ evalR A z i}

theorem integer_subset (h : Inert A) (ha : IsAlgebraic ℚ r)
    (a : ∀ i j, A i j ∈ ℚ⟮r⟯) (cl : b ∈ closure (Down A 0)) : ∃ M, Fit A M b := by
  let B := (∑ i, |b i|) + 1
  have pos : 0 ≤ B := add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
  obtain ⟨M,fit⟩ := bounded_fit A h B pos
  refine ⟨M,?_⟩
  let f (t : ℝ) (i : I) := b i - t
  have closed : IsClosed {t | Fit A M (f t)} := by
    let F : Poly.Forms ℚ⟮r⟯ ℝ := {
      Is := Continuous
      const := fun _ => continuous_const
      add := fun p q => p.add q
      mul := fun _ p => continuous_const.mul p }
    have ct : Poly.Test F (fun t => Fit A M (f t)) :=
      Poly.Test.fit ha a M (b:=f) (fun _ => continuous_const.sub continuous_id)
    generalize eq : (fun t => Fit A M (f t)) = q at ct
    change IsClosed {t | q t}
    clear eq
    induction ct with
    | bot => simp
    | alt _ _ l r => exact l.union r
    | @block X _ g hg =>
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (hg i) continuous_const
  suffices Fit A M (f 0) by simpa [f] using this
  refine closed.mem_of_tendsto (tendsto_id.mono_left (nhdsWithin_le_nhds
    (s:=Set.Ioi (0:ℝ)) (a:=(0:ℝ)))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε he
  obtain ⟨v,⟨z,hz,win⟩,dist⟩ := Metric.mem_closure_iff.mp cl _ he.1
  choose k hk using hz.2 rfl
  refine fit k _ (fun i => ?_) (fun i => ?_)
  · have t : |b i| ≤ ∑ j, |b j| := single_le_sum (f:=fun j => |b j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    change -B ≤ b i - ε
    unfold B;linarith [he.2,neg_le_abs (b i)]
  · have d := (dist_pi_lt_iff he.1).mp dist i
    rw [Real.dist_eq] at d
    change b i-ε ≤ _
    rw [← funext hk]
    linarith [(abs_lt.mp d).2,win i]

theorem correction_of_closure (h : Inert A) (ha : IsAlgebraic ℚ r)
    (a : ∀ i j, A i j ∈ ℚ⟮r⟯) (cl : b ∈ closure (Down A n)) :
    ∃ M, Correct A M n b := by
  by_cases hn : n = 0
  · subst n;simpa [Correct] using integer_subset h ha a cl
  refine ⟨0,?_⟩
  rw [Correct,ite_eq_right hn]
  have e : Down A n = {u | Eliminate.possible (fun j i => A i j) u} := by
    ext z;simp [Down,Domain,hn,Eliminate.possible,eval_flip]
  rw [e,(Eliminate.closed_possible _).closure_eq] at cl
  simp only [eval_flip];exact cl


end Graviterra.Capped.Peel

module
public import TetraStereo.Blocks
import Mathlib.Tactic.Linarith

/-!
# Graviterra · All cuts of a minimal counterexample
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]


theorem Law.average {G : Graph I} {r : I → ℕ} {t : I → ℝ} (nonneg : ∀ i, 0 ≤ t i)
    (B : J → I → ℝ) (laws : ∀ j, Law G r (B j)) (p : J → ℝ)
    (np : ∀ j, 0 ≤ p j) (one : (∑ j, p j) = 1)
    (fit : ∀ i, (∑ j, p j * B j i) ≤ t i) : Law G r t := by
  by_contra fail
  obtain ⟨c,sep⟩ := separator nonneg fail
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! hn
    exact not_le_of_gt zero_lt_one (one ▸ sum_nonpos (s:=univ) (fun i _ => hn i) : (1:ℝ) ≤ 0)
  have lt (k) : (∑ i, (c i:ℝ) * t i) < (∑ i, (c i:ℝ) * B k i) := by
    obtain ⟨f,inj,le⟩ := cheaper (laws k) c
    exact (sep f inj).trans_le le
  have gt : ∑ k, p k * (∑ i, (c i:ℝ) * t i) < ∑ k, p k * (∑ i, (c i:ℝ) * B k i) :=
    sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (lt k).le (np k))
      ⟨j,mem_univ _,mul_lt_mul_of_pos_left (lt j) hj⟩
  rw [←sum_mul,one,one_mul] at gt
  apply gt.not_ge
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  simpa only [mul_sum,mul_left_comm] using
    mul_le_mul_of_nonneg_left (fit i) (Nat.cast_nonneg (α:=ℝ) (c i))

theorem minimal_cuts {G : Graph I} {g : I → J → ℝ} {r t : I → ℕ}
    (leg : Legal G g) (win : ∀ i, (r i:ℝ) < ∑ j, g i j) (full : Budget g r univ t)
    (fail : ¬ Law G r (fun i => t i))
    (minimal : ∀ (V : Type u) [Fintype V] (K : Graph V),
      Fintype.card V < Fintype.card I → Assertion.{u,v} K) :
    ∃ c : I → ℕ,
      (∀ f : I → ℕ, Function.Injective f →
        (∑ i, (c i:ℝ) * t i) < ∑ i, (c i:ℝ) * loaded G r f i) ∧
      ∀ S : Finset I, S.Nonempty → Sᶜ.Nonempty →
      ∃ (H : I → ℕ) (j : I), j ∉ S ∧ Budget g r S H ∧
        let d := costs G r S (fun i => H i)
        let l := d j / H j
        (∀ k ∉ S, d k / H k ≤ l) ∧ 1 < l ∧
        (∑ i ∈ S, (c i:ℝ) * ((t i:ℝ) - H i)) < (l-1) * ∑ k ∈ Sᶜ, (c k:ℝ) * t k := by
  obtain ⟨c,sep⟩ := separator (fun _ => Nat.cast_nonneg _) fail
  obtain ⟨F,budget,base,_,_⟩ := budget_exists leg win
  refine ⟨c,sep,?_⟩
  intro S ne co
  let H i := F i S
  let d := costs G r S (fun i => H i)
  have pos (i) : 0 < (H i:ℝ) := Nat.cast_pos.mpr <| by
    unfold H
    have := base i S
    omega
  obtain ⟨j,hj,mx⟩ := exists_max_image Sᶜ (fun k => d k / H k) co
  refine ⟨H,j,mem_compl.mp hj,budget S,?_⟩
  let l := d j / H j
  have test (k) (hk : k ∉ S) : d k ≤ l * H k :=
    (div_le_iff₀ (pos k)).mp (mx k (mem_compl.mpr hk))
  have nl : 0 ≤ l := div_nonneg
    (add_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _))
      (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (pos j).le
  have left := minimal S (induced G S)
    (by simpa using card_lt_univ_of_notMem (mem_compl.mp hj))
  have right := minimal ↥(Sᶜ) (induced G Sᶜ)
    (by rw [Fintype.card_coe]; exact (card_compl_lt_iff_nonempty S).mpr ne)
  have law := cut_law leg (budget S) full left right l nl test
  refine ⟨fun k hk => mx k (mem_compl.mpr hk),?_,?_⟩
  · by_contra! le
    apply fail
    apply law.mono
    intro i
    unfold capAt
    split
    · exact Nat.cast_le.mpr ((budget S).mono full leg (subset_univ S) i)
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) le
  obtain ⟨f,inj,le⟩ := cheaper law c
  have strict := (sep f inj).trans_le le
  let B := capAt S (fun i => H i) (fun i => t i) l
  have a : (∑ i ∈ S, (c i:ℝ) * B i) = ∑ i ∈ S, (c i:ℝ) * H i :=
    sum_congr rfl fun i hi => by simp [B,capAt,hi]
  have b : (∑ i ∈ Sᶜ, (c i:ℝ) * B i) = l * ∑ i ∈ Sᶜ, (c i:ℝ) * t i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by simp [B,capAt,mem_compl.mp hi,mul_left_comm]
  change (∑ i, (c i:ℝ) * t i) < ∑ i, (c i:ℝ) * B i at strict
  rw [←sum_add_sum_compl S (fun i => (c i:ℝ) * t i),
      ←sum_add_sum_compl S (fun i => (c i:ℝ) * B i),a,b] at strict
  change (∑ i ∈ S, (c i:ℝ) * ((t i:ℝ) - H i)) < (l-1) * ∑ k ∈ Sᶜ, (c k:ℝ) * t k
  simp only [mul_sub,sum_sub_distrib]
  linarith

#print axioms Law.average
#print axioms minimal_cuts

end Graviterra.Delay.Prefix

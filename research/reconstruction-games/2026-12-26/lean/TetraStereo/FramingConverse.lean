module
public import TetraStereo.FramingCouple
/-! # Graviterra · Synthesis from a positive coefficient on every pair

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Prefixes
variable {d k l : ℕ}

variable {α : Type*} [Fintype α] {p : α → ℤ} {μ f : α → ℝ}

def pile (μ : α → ℝ) (p : α → ℤ) (c : α → ℝ) (t : ℤ) :=
  ∑ i ∈ side p, if p i ≤ t then c i * (mass μ p i)⁻¹ else 0

theorem at_zero (μ : α → ℝ) (p : α → ℤ) (c : α → ℝ) : pile μ p c 0 = 0 :=
  sum_eq_zero fun _ hi => ite_eq_right ((onside _).mp hi).not_ge

theorem upward (hu : ∀ a, 0 < μ a) {c : α → ℝ} (hc : ∀ i ∈ side p, 0 < c i)
    {a b : ℤ} (e : a < b) :
    pile μ p c a ≤ pile μ p c b ∧
      ((∃ i, p i = b) → 0 < b → pile μ p c a < pile μ p c b) := by
  have le (i) (hi : i ∈ side p) :
      (if p i ≤ a then c i * (mass μ p i)⁻¹ else 0) ≤
       if p i ≤ b then c i * (mass μ p i)⁻¹ else 0 := by
    have h := mul_pos (hc i hi) (inv_pos.mpr (mass_pos hu p i))
    split_ifs <;> linarith
  refine ⟨sum_le_sum le,?_⟩
  rintro ⟨i,rfl⟩ hi
  have h := (onside i).mpr hi
  exact sum_lt_sum le ⟨i,h,by
    rw [ite_eq_right e.not_ge, ite_eq_left le_rfl]
    exact mul_pos (hc i h) (inv_pos.mpr (mass_pos hu p i))⟩

theorem representation (μ : α → ℝ) (p : α → ℤ) (c : α → α → ℝ) (a : Option α) :
    a.elim 0 (combine μ p c) =
    pile μ p (fun i => ∑ j ∈ side (-p), c i j) (a.elim 0 p) -
    pile μ (-p) (fun j => ∑ i ∈ side p, c i j) (-(a.elim 0 p)) := by
  cases a with
  | none => simp [at_zero]
  | some a =>
    simp only [Option.elim_some,combine,vector,mul_sub,sum_sub_distrib]
    congr 1
    · apply sum_congr rfl;intro i _
      rw [←sum_mul,cut];split <;> simp
    · rw [sum_comm]
      apply sum_congr rfl;intro j _
      rw [←sum_mul,cut];simp only [Pi.neg_apply];split <;> simp

theorem reconstruct (hu : ∀ a, 0 < μ a) (hp : (side p).Nonempty) (hn : (side (-p)).Nonempty)
    {c : α → α → ℝ} (hc : ∀ i ∈ side p, ∀ j ∈ side (-p), 0 < c i j) :
    rank p (combine μ p c) ∧ ∑ a, μ a * combine μ p c a = 0 := by
  constructor
  · intro a b e
    rw [representation,representation]
    obtain ⟨h₁,h₂⟩ := upward hu (fun i hi => sum_pos (hc i hi) hn) e
    obtain ⟨h₃,h₄⟩ := upward (p:=-p) hu
      (fun j hj => sum_pos (fun i hi => hc i hi j hj) hp) (neg_lt_neg e)
    by_cases hb : 0 < b.elim 0 p
    · suffices w : ∃ i, p i = b.elim 0 p by linarith [h₂ w hb]
      cases b with
      | none => exact (lt_irrefl _ hb).elim
      | some i => exact ⟨i,rfl⟩
    · have ha := e.trans_le (not_lt.mp hb)
      suffices w : ∃ i, (-p) i = -(a.elim 0 p) by linarith [h₄ w (neg_pos.mpr ha)]
      cases a with
      | none => exact (lt_irrefl _ ha).elim
      | some i => exact ⟨i,rfl⟩
  · simp only [combine,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    calc
      _ = c i j * ∑ a, μ a * vector μ p i j a := by
        rw [mul_sum];apply sum_congr rfl;intros;ring
      _ = 0 := by simp only [vector,mul_sub,sum_sub_distrib,cut_mass hu,sub_self,mul_zero]

end Graviterra.Isolation.Prefixes

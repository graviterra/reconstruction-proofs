module
public import TetraStereo.FramingConverse
/-! # Graviterra · A linear feasibility test for fixed left weights

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Prefixes
variable {d k l : ℕ}

variable {α : Type*} [Fintype α] {p : α → ℤ} {μ f : α → ℝ}

omit [Fintype α] in
theorem rank_scale (h : rank p f) {t : ℝ} (ht : 0 < t) :
    rank p (fun i => f i*t) := by
  intro a b e
  have eq (a : Option α) : a.elim 0 (fun i => f i*t) = a.elim 0 f * t := by
    cases a <;> simp
  rw [eq,eq]
  exact mul_lt_mul_of_pos_right (h a b e) ht

def col (g : Gaps d k) (i : Idx d) (a : Idx k) := g a i

theorem ext_col (g : Gaps d k) (i : Idx d) (a : Option (Idx k)) :
    ext g i a = a.elim 0 (col g i) := by cases a <;> rfl

def fixed (g : Gaps d k) (x : Word d) (u : Idx k → ℝ) :=
  ∃ A : Idx d → Idx k → ℝ,
    (∀ i, ∑ a, u a * A i a = 0) ∧ (∀ a, ∑ i, A i a * x i = 0) ∧
    ∀ i, rank (col g i) (A i)

def rows (g : Gaps d k) (u : Idx k → ℝ) :=
  ∃ A : Idx d → Idx k → ℝ,
    (∀ i, ∑ a, u a * A i a = 0) ∧ (∀ a, ∑ i, A i a = 0) ∧ ∀ i, rank (col g i) (A i)

def feasible (g : Gaps d k) (u : Idx k → ℝ) :=
  (∀ i, (side (col g i)).Nonempty ∧ (side (-col g i)).Nonempty) ∧
    ∃ c : Idx d → Idx k → Idx k → ℝ,
      (∀ i, ∀ a ∈ side (col g i), ∀ b ∈ side (-col g i), 1 ≤ c i a b) ∧
      ∀ a, ∑ i, combine u (col g i) (c i) a = 0

variable {g : Gaps d k} {x : Word d} {u : Idx k → ℝ}

theorem equilibrium : EqTest g x ↔ ∃ u, (∀ a, 0 < u a) ∧ fixed g x u := by
  constructor
  · rintro ⟨A,u,hu,h,r,o⟩
    refine ⟨u,hu,fun i a => A a i,h,r,fun i a b e => o i a b ?_⟩
    rwa [ext_col,ext_col]
  · rintro ⟨u,hu,A,h,r,o⟩
    refine ⟨of (fun a i => A i a),u,hu,h,r,fun i a b e => o i a b ?_⟩
    rwa [ext_col,ext_col] at e

theorem invariant (hx : ∀ i, 0 < x i) : fixed g x u ↔ rows g u := by
  have h (i) : 0 < (x i:ℝ) := by exact_mod_cast hx i
  constructor
  · rintro ⟨A,c,r,o⟩
    refine ⟨fun i a => A i a*x i,?_,r,fun i => rank_scale (o i) (h i)⟩
    intro i;simp only [←mul_assoc,←sum_mul,c,zero_mul]
  · rintro ⟨A,c,r,o⟩
    refine ⟨fun i a => A i a*(x i:ℝ)⁻¹,?_,?_,fun i => rank_scale (o i) (inv_pos.mpr (h i))⟩
    · intro i;simp only [←mul_assoc,←sum_mul,c,zero_mul]
    · intro a;simp only [mul_assoc,inv_mul_cancel₀ (h _).ne',mul_one,r]

theorem test (hs : ∀ i, Function.Injective (ext g i)) (hu : ∀ a, 0 < u a)
    (hx : ∀ i, 0 < x i) : fixed g x u ↔ feasible g u := by
  rw [invariant hx]
  constructor
  · rintro ⟨A,c,r,o⟩
    have h (i) := couple (o i) (fun a e =>
      Option.some_ne_none a (hs i (show ext g i (some a) = ext g i none from e)))
      (fun a b e => Option.some.inj (hs i (show ext g i (some a) = ext g i (some b) from e)))
      hu (c i)
    choose z hz he using fun i => (h i).2.2
    obtain ⟨T,hT⟩ := (Set.finite_range (fun t : Idx d × Idx k × Idx k =>
      (z t.1 t.2.1 t.2.2)⁻¹)).bddAbove
    refine ⟨fun i => ⟨(h i).1,(h i).2.1⟩,fun i a b => T * z i a b,?_,fun a => ?_⟩
    · intro i a ha b hb
      rw [←div_le_iff₀ (hz i a ha b hb),one_div]
      exact hT ⟨(i,a,b),rfl⟩
    · have e (i) : combine u (col g i) (fun j l => T*z i j l) a = T*A i a := by
        rw [←he i]; simp only [combine,mul_assoc,mul_sum]
      simp only [e,←mul_sum,r,mul_zero]
  · rintro ⟨h,z,hz,he⟩
    have hh (i) := reconstruct hu (h i).1 (h i).2 (c:=z i)
      (fun a ha b hb => zero_lt_one.trans_le (hz i a ha b hb))
    exact ⟨_,fun i => (hh i).2,he,fun i => (hh i).1⟩

end Graviterra.Isolation.Prefixes

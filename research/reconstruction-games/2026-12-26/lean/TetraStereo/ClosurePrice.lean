module
public import TetraStereo.ClosureJoint

@[expose] public section
/-!
# Graviterra • Optimal integer score span for a joint schedule

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The lower bound quantifies over competing alphabets and weak orders,
requiring only that every strict comparison has at least a unit gap.
-/

noncomputable section
namespace Graviterra.Cycles
open Graviterra.Capped Finset
open scoped Classical
variable {P D V : Type} {K : Set (Set P)} {t : P → ℕ}

def UnitGaps (s : V → D → ℝ) :=
  ∀ a b d, s a d < s b d → s a d + 1 ≤ s b d

def IntegerSpan (s : V → D → ℝ) (B : ℕ) :=
  (∀ a d, ∃ z : ℤ, s a d = z) ∧ ∀ a b d, s a d - s b d ≤ B

theorem unit {s : V → D → ℝ} {B : ℕ} (h : IntegerSpan s B) : UnitGaps s := by
  intro a b d lt
  obtain ⟨x,eq⟩ := h.1 a d
  obtain ⟨y,eq'⟩ := h.1 b d
  rw [eq,eq'] at lt ⊢
  exact_mod_cast (show x + 1 ≤ y from (show x < y by exact_mod_cast lt))

variable [Fintype P] {s : Label K → D → ℝ}

theorem gap_nonneg (model : Models (C K) s) (v : Inc K) : 0 ≤ gap model v :=
  sub_nonneg.mpr ((has_peak s (chosen model v) v).choose_spec _)

theorem gap_bound {B : ℕ} (model : Models (C K) s) (small : IntegerSpan s B)
    (v : Inc K) : 1 + gap model v ≤ B := by
  have out : v ∉ (solo (step v)).val := fun eq => step_diff v (congrArg own (Eq.symm eq))
  have le := unit small _ _ _ (chosen_gt model v out)
  have span := small.2 (peak model v) (.inr (solo (step v))) (chosen model v)
  unfold gap
  linarith

variable [Fintype D]

theorem recurse (model : Models (C K) s) (unit : UnitGaps s)
    (first : First s (fun i => t i + 2)) (v : Inc K) :
    penalty t v * (1 + gap model (step v)) ≤ gap model v := by
  cases eq : own v with
  | none => simpa [penalty,eq] using gap_nonneg model v
  | some i =>
    have ownEq : penalty t v = t i := by simp [penalty,eq]
    rw [ownEq]
    by_contra! low
    have impossible : ¬ Win s (.inl i) (rivals K) (1+t i) :=
      fun h => (show ¬ t i + 2 ≤ 1 + t i by omega) ((first _ _).mp h)
    apply impossible
    refine word (chosen model v) (chosen model (step v)) le_rfl ?_
    rintro _ ⟨I,rfl⟩
    have id : lead v = .inl i := by simp [lead,eq]
    by_cases hit : v ∈ I.val
    · have gain := unit _ _ _ (chosen_gt model (step v) (apart v hit))
      have high := top model eq (peak model (step v))
      have min : 1 + gap model (step v) ≤
          s (.inl i) (chosen model (step v)) - s (.inr I) (chosen model (step v)) := by
        unfold gap
        linarith
      have all := mul_le_mul_of_nonneg_left min (Nat.cast_nonneg (α := ℝ) (t i))
      have worst : s (.inr I) (chosen model v) ≤ s (peak model v) (chosen model v) :=
        (has_peak s (chosen model v) v).choose_spec _
      unfold gap at low all
      rw [id] at low
      linarith
    · have strict := chosen_gt model v hit
      rw [id] at strict
      exact add_pos_of_pos_of_nonneg (sub_pos.mpr strict)
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (top model eq _)))

theorem height_le (model : Models (C K) s) (unit : UnitGaps s)
    (first : First s (fun i => t i + 2)) (h : allowed K t) (v : Inc K) :
    (height 1 h v : ℝ) ≤ 1 + gap model v := by
  have aux (n : ℕ) (w : Inc K) : (compute 1 t n w : ℝ) ≤ 1 + gap model w := by
    induction n generalizing w with
    | zero => simpa [compute] using gap_nonneg model w
    | succ n ih =>
      rw [compute]
      split
      · simpa using gap_nonneg model w
      · push_cast
        exact add_le_add_right ((mul_le_mul_of_nonneg_left (ih (step w)) (Nat.cast_nonneg _)).trans
          (recurse model unit first w)) _
  exact aux _ _

/-- THREE Theorem 2, in the equivalent pointwise form of the cap test. -/
theorem exact_price (h : allowed K t) (B : ℕ) :
    (∃ (D : Type) (_ : Fintype D) (s : Label K → D → ℝ),
      Models (C K) s ∧ First s (fun i => t i + 2) ∧ IntegerSpan s B) ↔
      ∀ v, height 1 h v ≤ B := by
  constructor
  · rintro ⟨D,_,s,model,first,small⟩ v
    exact_mod_cast (height_le model (unit small) first h v).trans (gap_bound model small v)
  · intro bound
    obtain ⟨s,model,first,int⟩ := binary_attainment h
    refine ⟨_,inferInstance,s,model,first,?_,?_⟩
    · intro a d
      obtain ⟨z,eq,_⟩ := int a d
      exact ⟨z,by simpa using eq⟩
    · intro a b d
      obtain ⟨x,ex,hx⟩ := int a d
      obtain ⟨y,ey,_⟩ := int b d
      rw [ex,ey]
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast hx.trans (bound d.1))

end Graviterra.Cycles

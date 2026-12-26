module
public import TetraStereo.ClosureSchedule

@[expose] public section
/-!
# Graviterra • Exact joint spectrum and common visible questions

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Cycles
open Graviterra.Capped Finset
open scoped Classical
variable {P D : Type} [Fintype P] {K : Set (Set P)} {t : P → ℕ}

def rescale (m z a : ℝ) : ℝ := if a = 2 then m else if a = 1 then z else 0

theorem level (a : Label K) (v : Inc K) :
    base K a v = 0 ∨ base K a v = 1 ∨ base K a v = 2 := by
  cases a <;> simp [base,table] <;> split_ifs <;> simp_all

theorem transform (M : Inc K → ℕ) (f : D → Inc K) (u : D → ℝ) (a : Label K) (d : D) :
    scores M f u a d = rescale (M (f d)) (u d) (base K a (f d)) := by
  cases a <;> simp [base,table,scores] <;> split_ifs <;> norm_num [rescale]

theorem weak (M : Inc K → ℕ) (m : ∀ v, 1 ≤ M v) (f : D → Inc K) (u : D → ℝ)
    (hu : ∀ d, u d = 0 ∨ u d = 1) (a b : Label K) (d : D)
    (le : base K a (f d) ≤ base K b (f d)) : scores M f u a d ≤ scores M f u b d := by
  have high : (1 : ℝ) ≤ M (f d) := by exact_mod_cast m _
  rw [transform,transform]
  rcases level a (f d) with e|e|e <;> rcases level b (f d) with k|k|k <;>
    simp only [e,k] at le ⊢ <;> norm_num [rescale] at le <;> norm_num [rescale] <;> rcases hu d with h|h <;> linarith

theorem same_orders (M : Inc K → ℕ) (m : ∀ v, 2 ≤ M v) (a b : Label K) (v : Inc K) :
    base K a v ≤ base K b v ↔ scores M id (fun _ => 1) a v ≤ scores M id (fun _ => 1) b v := by
  have high := m v
  rw [transform,transform,id_eq]
  rcases level a v with e|e|e <;> rcases level b v with k|k|k <;>
    rw [e,k] <;> norm_num [rescale] <;> omega

theorem preserve (M : Inc K → ℕ) (m : ∀ v, 2 ≤ M v) :
    Models (C K) (scores M id (fun _ => 1)) := by
  intro X a
  simp only [C,summary,Set.mem_ofPred,same_orders M m]

def mid (M : Inc K → ℕ) (d : Inc K × Bool) : ℝ :=
  if M d.1 = 1 ∧ d.2 then 0 else 1

omit [Fintype P] in
theorem middle (M : Inc K → ℕ) (d : Inc K × Bool) : mid M d = 0 ∨ mid M d = 1 := by
  unfold mid
  split <;> simp

theorem split_preserves (M : Inc K → ℕ) (m : ∀ v, 1 ≤ M v) :
    Models (C K) (scores M Prod.fst (mid M)) := by
  intro X a
  constructor
  · intro h d
    obtain ⟨b,hb,le⟩ := h d.1
    exact ⟨b,hb,weak M m _ _ (middle M) a b d le⟩
  · intro h v
    have high := m v
    obtain ⟨b,hb,le⟩ := h (v,decide (base K a v = 2))
    refine ⟨b,hb,?_⟩
    rw [transform,transform] at le
    simp only [mid] at le
    rcases level a v with e|e|e <;> rcases level b v with k|k|k <;>
      simp only [e,k] at le ⊢ <;> norm_num [rescale] at le <;> norm_num [rescale] <;> (try split_ifs at le) <;> first | omega | (norm_cast at le; omega)

theorem integer_scores (M : Inc K → ℕ) (m : ∀ v, 1 ≤ M v)
    (f : D → Inc K) (u : D → ℝ) (hu : ∀ d, u d = 0 ∨ u d = 1)
    (a : Label K) (d : D) :
    ∃ z : ℕ, scores M f u a d = z ∧ z ≤ M (f d) := by
  have h := m (f d)
  rw [transform]
  rcases level a (f d) with e|e|e <;> rw [e] <;> norm_num [rescale]
  · exact ⟨0,by simp⟩
  · rcases hu d with z|z
    · exact ⟨0,by simp [z]⟩
    · exact ⟨1,by simp [h,z]⟩

def Achieves (K : Set (Set P)) (t : P → ℕ) :=
  ∃ (D : Type) (_ : Fintype D) (s : Label K → D → ℝ),
    Models (C K) s ∧ First s (fun i => t i + 2)

omit [Fintype P] in
theorem late_iff [Fintype D] {s : Label K → D → ℝ}
    (first : First s (fun i => t i + 2)) : Late s = {i | 0 < t i} := by
  ext i
  simp only [Late,Set.mem_ofPred,first i 2]
  omega

/-- THREE Theorem 1, fixed weak orders, with integral scores. -/
theorem fixed_orders (h : allowed K t) :
    ∃ s : Label K → Inc K → ℝ, Models (C K) s ∧ First s (fun i => t i + 2) ∧
      (∀ a b v, base K a v ≤ base K b v ↔ s a v ≤ s b v) ∧
      ∀ a d, ∃ z : ℕ, s a d = z ∧ z ≤ height 2 h d :=
  ⟨scores (height 2 h) id (fun _ => 1),preserve _ (lower _ _),
    programmed (fun v => ⟨v,rfl,rfl⟩) (fun _ => Or.inr rfl) (by decide) h,
    same_orders _ (lower _ _),integer_scores _ (fun v => le_trans (by decide : 1 ≤ 2) (lower _ _ v))
      _ _ (fun _ => Or.inr rfl)⟩

theorem joint_spectrum (cx : Complex K) :
    Achieves K t ↔ allowed K t := by
  constructor
  · rintro ⟨D,_,s,model,first⟩
    have result := necessary cx model
    rwa [late_iff first] at result
  · intro h
    obtain ⟨s,model,first,_⟩ := fixed_orders h
    exact ⟨Inc K,inferInstance,s,model,first⟩

/-- THREE Theorem 2, upper bound with binary split. -/
theorem binary_attainment (h : allowed K t) :
    ∃ s : Label K → Inc K × Bool → ℝ, Models (C K) s ∧ First s (fun i => t i + 2) ∧
      ∀ a d, ∃ z : ℕ, s a d = z ∧ z ≤ height 1 h d.1 :=
  ⟨scores (height 1 h) Prod.fst (mid _),split_preserves _ (lower _ _),
    programmed (fun v => ⟨(v,false),rfl,by simp [mid]⟩) (middle _) (by decide) h,
    integer_scores _ (lower _ _) _ _ (middle _)⟩

end Graviterra.Cycles

module
public import TetraStereo.ClosurePrice

@[expose] public section
/-!
# Graviterra • Sharp score cap under fixed weak orders

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Only the dummy column may be binary. For immediate wins its height is two.
For delayed wins the same column can be lowered to one.
-/

noncomputable section
namespace Graviterra.Cycles
open Graviterra.Capped Finset
open scoped Classical
variable {P : Type} {K : Set (Set P)} {t : P → ℕ} [Fintype P]

def Same (s : Label K → Inc K → ℝ) :=
  ∀ a b v, base K a v ≤ base K b v ↔ s a v ≤ s b v

def fixedHeight (h : allowed K t) (v : Inc K) :=
  if none ∈ (grp v).val then
    if own v = none then if penalty t (step v) = 0 then 2 else 1 else max 2 (1 + penalty t v)
  else height 2 h v

theorem star {v : Inc K} (hv : none ∈ (grp v).val) :
    step (step v) = v ∧ (own v ≠ none → own (step v) = none) := by
  obtain ⟨i,eq⟩ : ∃ i, (grp v).val = {none,some i} := by
    rcases (grp v).property.2.2 with ⟨X,_,eq⟩|⟨i,_,eq⟩
    · simp [eq] at hv
    · exact ⟨i,eq⟩
  have a : own v ∈ (grp v).val := v.property
  have b : own (step v) ∈ (grp v).val := (step v).property
  have c : own (step (step v)) ∈ (grp v).val := (step (step v)).property
  have ne := step_diff v
  have ne' := step_diff (step v)
  simp only [eq,Set.mem_insert_iff,Set.mem_singleton_iff] at a b c
  exact ⟨inc_eq rfl (by grind),by grind⟩

theorem fixedPos (h : allowed K t) (v : Inc K) : 1 ≤ fixedHeight h v := by
  have := lower 2 h v
  unfold fixedHeight
  split_ifs <;> omega

theorem fixedWin (h : allowed K t) : Window (fixedHeight h) t := by
  intro v i hv
  by_cases hs : none ∈ (grp v).val
  · obtain ⟨eq,s⟩ := star hs
    have s' := s (by simp [hv])
    simp only [fixedHeight,step_group,hs,ite_true,s',eq,penalty,hv,Option.elim_some]
    split_ifs <;> simp_all; omega
  · simpa [fixedHeight,hs] using window (by decide : 0 < 2) h hv

theorem fixedSame (h : allowed K t) : Same (scores (fixedHeight h) id (fun _ => 1)) := by
  intro a b v
  rw [transform,transform,id_eq]
  by_cases bin : own v = none
  · have binary (x : Label K) : base K x v = 0 ∨ base K x v = 2 := by
      cases x <;> simp [base,table,bin] <;> tauto
    have := fixedPos h v
    rcases binary a with e|e <;> rcases binary b with k|k <;>
      rw [e,k] <;> norm_num [rescale]; omega
  · have high : 2 ≤ fixedHeight h v := by
      have := lower 2 h v
      unfold fixedHeight
      split_ifs <;> omega
    rcases level a v with e|e|e <;> rcases level b v with k|k|k <;>
      rw [e,k] <;> norm_num [rescale] <;> omega

variable {s : Label K → Inc K → ℝ}

theorem sameModel (same : Same s) : Models (C K) s := by
  intro X a
  simp only [C,summary,Set.mem_ofPred,same _ _ _]

theorem forced (model : Models (C K) s) (same : Same s) (v : Inc K) :
    chosen model v = v := by
  let w := chosen model v
  by_contra ne
  have out : v ∉ (solo w).val := Ne.symm ne
  have ub : base K (lead v) w ≤ base K (.inr (solo w)) w := by
    simpa [base,table,solo] using base_bound (lead v) w
  exact (chosen_gt model v out).not_ge ((same _ _ w).mp ub)

theorem gap_one (model : Models (C K) s) (same : Same s) (unit : UnitGaps s)
    (v : Inc K) (real : own v ≠ none) : 1 ≤ gap model v := by
  obtain ⟨i,hv⟩ := Option.ne_none_iff_exists'.mp real
  have strict : s (lead v) v < s (.inr (solo v)) v := by
    apply lt_of_not_ge
    rw [← same]
    simp [base,table,solo,lead,hv,disjoint hv]
  unfold gap
  have h := (has_peak s (chosen model v) v).choose_spec (.inr (solo v))
  change s _ _ ≤ s (peak model v) _ at h
  rw [forced model same v] at h ⊢
  linarith [unit _ _ _ strict]


theorem plain_bound (model : Models (C K) s) (same : Same s) (unit : UnitGaps s)
    (first : First s (fun i => t i + 2)) (h : allowed K t) (v : Inc K)
    (plain : none ∉ (grp v).val) : (height 2 h v : ℝ) ≤ 1 + gap model v := by
  have aux (n : ℕ) (w : Inc K) (hw : none ∉ (grp w).val) :
      (compute 2 t n w : ℝ) ≤ 1 + gap model w := by
    induction n generalizing w with
    | zero =>
      have real : own w ≠ none := fun eq => hw (eq ▸ (show own w ∈ (grp w).val from w.property))
      simp only [compute,Nat.cast_ofNat]
      linarith [gap_one model same unit w real]
    | succ n ih =>
      rw [compute]
      split
      · have real : own w ≠ none := fun eq => hw (eq ▸ (show own w ∈ (grp w).val from w.property))
        push_cast
        linarith [gap_one model same unit w real]
      · push_cast
        exact add_le_add_right
          ((mul_le_mul_of_nonneg_left (ih (step w) hw) (Nat.cast_nonneg _)).trans
            (recurse model unit first w)) _
  exact aux _ _ plain

theorem fixed_bound {B : ℕ} (model : Models (C K) s) (same : Same s) (small : IntegerSpan s B)
    (first : First s (fun i => t i + 2)) (h : allowed K t) (v : Inc K) :
    fixedHeight h v ≤ B := by
  have two (w : Inc K) (hw : own w ≠ none) : 2 ≤ B := by
    have : (2 : ℝ) ≤ B := by
      linarith [gap_bound model small w,gap_one model same (unit small) w hw]
    exact_mod_cast this
  unfold fixedHeight
  split
  · split
    · rename_i dummy
      have ht := two (step v) (fun hs => step_diff v (hs.trans dummy.symm))
      split <;> omega
    · rename_i real
      apply max_le (two v real)
      have init := gap_nonneg model (step v)
      have bound : (1 : ℝ) + penalty t v ≤ B := by
        linarith [gap_bound model small v,recurse model (unit small) first v,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) (penalty t v)) init]
      exact_mod_cast bound
  · rename_i plain
    exact_mod_cast (plain_bound model same (unit small) first h v plain).trans
      (gap_bound model small v)

/-- Equality of all feasible caps under fixed orders. The star cap is
max(2,1+excess), attained with a binary companion of height one if delayed. -/
theorem fixed_price (h : allowed K t) (B : ℕ) :
    (∃ s : Label K → Inc K → ℝ,
      Same s ∧ First s (fun i => t i + 2) ∧ IntegerSpan s B) ↔
      ∀ v, fixedHeight h v ≤ B := by
  constructor
  · rintro ⟨s,same,first,small⟩
    exact fixed_bound (sameModel same) same small first h
  · intro bound
    let M := fixedHeight h
    have int := integer_scores M (fixedPos h) id (fun _ => 1) (fun _ => Or.inr rfl)
    refine ⟨scores M id (fun _ => 1),fixedSame h,?_,?_,?_⟩
    · intro i n
      exact ⟨length_general (fun _ => Or.inr rfl) (fixedPos h) (fixedWin h),
        attain_general (fun v => ⟨v,rfl,rfl⟩) (fixedWin h)⟩
    · intro a d
      obtain ⟨z,eq,_⟩ := int a d
      exact ⟨z,by simpa using eq⟩
    · intro a b d
      obtain ⟨x,ex,hx⟩ := int a d
      obtain ⟨y,ey,_⟩ := int b d
      rw [ex,ey]
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast hx.trans (bound d))

end Graviterra.Cycles

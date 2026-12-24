module
public import TetraStereo.TieRank
public import Mathlib.Analysis.Convex.Extreme

/-!
# Graviterra · Sparse dual representations on active word rows
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity Filter
open scoped Classical
variable {D : Type} [Fintype D]

def U (Q : Finset (D → ℕ)) : (↥Q → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun y := ∑ w : Q, y w • vector w.val
  map_add' y z := by simp [add_smul,sum_add_distrib]
  map_smul' r y := by simp [mul_smul,smul_sum]

lemma eval_U (Q : Finset (D → ℕ)) (y : Q → ℝ) (x : D → ℝ) :
    ∑ j, U Q y j * x j = ∑ w : Q, y w * eval x w.val := by
  simp only [U,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,vector,eval,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem sparse_rank (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (x c : D → ℝ)
    (hx : ∀ u : D → ℝ, (∀ w ∈ Q, w ≠ 0 → eval x w = G w → eval u w = 0) → u = 0) :
    ∃ y : ↥Q → ℝ, U Q y = c ∧ (Finset.univ.filter (fun w => y w ≠ 0)).card ≤ Fintype.card D ∧
      ∀ w, y w ≠ 0 → w.val ≠ 0 ∧ eval x w.val = G w.val := by
  let T : Set (D → ℕ) := {w | w ∈ Q ∧ w ≠ 0 ∧ eval x w = G w}
  obtain ⟨S,inc,cap,basis⟩ := basis_words T
  have sub : S ⊆ Q := fun _ h => (inc h).1
  have bot : vanish (S : Set (D → ℕ)) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    apply hx z
    intro w hw nz eq
    exact basis z hz w ⟨hw,nz,eq⟩
  have full : Submodule.span ℝ (vector '' (S : Set (D → ℕ))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := dimension (S : Set (D → ℕ))
    rw [bot,finrank_bot,add_zero] at h
    rw [finrank_pi]
    exact h
  have mem : c ∈ Submodule.span ℝ (vector '' (S : Set (D → ℕ))) := by rw [full]; trivial
  obtain ⟨a,eq⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp mem
  let b w := if w ∈ S then a w else 0
  let y (w : Q) := b w.val
  have support (w : Q) (ne : y w ≠ 0) : w.val ∈ S := by
    by_contra h
    exact ne (ite_eq_right h)
  refine ⟨y,?_,?_,fun w ne => (inc (support w ne)).2⟩
  · change (∑ w : Q, b w.val • vector w.val) = c
    calc
      _ = ∑ w ∈ Q, b w • vector w := Q.sum_coe_sort (fun w => b w • vector w)
      _ = ∑ w ∈ S, b w • vector w := (sum_subset sub (by
        intro w _ h; simp [b,h])).symm
      _ = _ := (sum_congr rfl (fun w hw => by simp [b,hw])).trans eq
  refine le_trans ?_ (cap.trans (dim_bound T))
  exact card_le_card_of_injOn Subtype.val (fun w hw => support w (mem_filter.mp hw).2)
    (fun _ _ _ _ h => Subtype.ext h)

private lemma eventually_strict {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * a + b := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-b / a)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h := (div_lt_iff₀ ha).mp (hm.trans_le (Nat.cast_le.mpr hn))
  linarith

/-- A midpoint perturbation gives full active rank without requiring
every candidate height to be attained at a listed point. -/
theorem sparse (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (x c : D → ℝ)
    (hx : x ∈ ({y : D → ℝ | ∀ w ∈ Q, eval y w ≤ G w} : Set _).extremePoints ℝ) :
    ∃ y : ↥Q → ℝ, U Q y = c ∧ (Finset.univ.filter (fun w => y w ≠ 0)).card ≤ Fintype.card D ∧
      ∀ w, y w ≠ 0 → eval x w.val = G w.val := by
  suffices full : ∀ u : D → ℝ,
      (∀ w ∈ Q, w ≠ 0 → eval x w = G w → eval u w = 0) → u = 0 by
    obtain ⟨y,eq,cap,sup⟩ := sparse_rank G Q x c full
    exact ⟨y,eq,cap,fun w h => (sup w h).2⟩
  intro u hu
  let T : Set (D → ℕ) := {w | w ∈ Q ∧ eval x w = G w}
  have ker : u ∈ vanish T := by
    rintro w ⟨hw,e⟩
    by_cases z : w = 0
    · simp [z,eval]
    exact hu w hw z e
  let y (z : D → ℝ) (n : ℕ) := fun j => x j + (n:ℝ)⁻¹ * z j
  have good (z : D → ℝ) (hz : z ∈ vanish T) :
      ∀ᶠ n : ℕ in atTop, ∀ p ∈ Q, eval (y z n) p ≤ G p := by
    apply Q.eventually_all.mpr
    intro p hp
    have eq (n : ℕ) : eval (y z n) p = eval x p + (n:ℝ)⁻¹ * eval z p := by
      simp only [eval,y,mul_add,sum_add_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rcases (hx.1 p hp).eq_or_lt with h|h
    · exact Eventually.of_forall fun n => by rw [eq,h,hz p ⟨hp,h⟩];simp
    filter_upwards [eventually_ge_atTop 1,eventually_strict (sub_pos.mpr h) (-eval z p)] with n hn l
    have np : (0:ℝ) < n := by exact_mod_cast hn
    rw [eq]
    field_simp
    linarith
  obtain ⟨n,⟨left,right⟩,n1⟩ :=
    (((good u ker).and (good (-u) ((vanish _).neg_mem ker))).and (eventually_ge_atTop 1)).exists
  have np : (0:ℝ) < n := by exact_mod_cast n1
  have e : y u n = x := by
    apply hx.2 (x₁ := y u n) left (x₂ := y (-u) n) right
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext j
    simp only [y,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
    ring
  ext j
  have ee := congrFun e j
  simp only [y,add_eq_left,mul_eq_zero,inv_eq_zero,np.ne',false_or] at ee
  exact ee

#print axioms eval_U
#print axioms sparse_rank
#print axioms sparse
end Graviterra.Ties
end

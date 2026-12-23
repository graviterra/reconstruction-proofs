module
public import TetraStereo.Triangle
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
/-!
# Graviterra · An empty lattice quadrilateral is a parallelogram
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Frontier
open Finset
open Replication.FiniteBudget Graviterra.Criterion
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
set_option maxHeartbeats 900000

theorem reflected (d : Fintype.card D = 3) (v : Fin 4 → D → ℝ)
    (h : (D → ℝ) →ₗ[ℝ] ℝ) (ht : ∀ i, h (v i) = 1) :
    ∃ (i : Fin 4) (t : Fin 4 → ℝ), t i = 0 ∧ (∀ j, 0 ≤ t j) ∧ (∑ j, t j) = 1 ∧
      (2:ℕ) • (∑ j, t j • v j) + (2:ℕ) • v i = ∑ j, v j := by
  have dep : ¬ LinearIndependent ℝ v := by
    intro ind
    have := ind.fintype_card_le_finrank
    simp [d] at this
  obtain ⟨a,eq,j,ne⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨i,_,maxi⟩ := exists_max_image univ (fun k => |a k|) univ_nonempty
  have ni := (abs_pos.mpr ne).trans_le (maxi j (mem_univ j))
  have nz := abs_pos.mp ni
  have s := congrArg h eq
  simp only [map_sum,map_zero,map_smul,smul_eq_mul,ht,mul_one] at s
  let t := fun k => (1 + a k / a i)/2 - if k = i then 1 else 0
  refine ⟨i,t,by simp [t,nz],?_,?_,?_⟩
  · intro k
    by_cases e : k = i
    · subst k; simp [t,nz]
    have le : |a k / a i| ≤ 1 := by
      rw [abs_div,div_le_one ni]
      exact maxi k (mem_univ _)
    have b := (abs_le.mp le).1
    simp only [t,ite_eq_right e,sub_zero]
    linarith
  · simp only [t,sum_sub_distrib,←sum_div,sum_add_distrib,s,sum_const,card_univ,
      Fintype.card_fin,sum_ite_eq',mem_univ,ite_true]
    norm_num
  funext k
  have e := congrFun eq k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,Pi.zero_apply] at e
  have step (r) : t r * v r k =
      (v r k + (a r * v r k)/a i)/2 - (if r = i then v r k else 0) := by
    unfold t
    split <;> ring
  simp only [two_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,smul_eq_mul,step,
    sum_sub_distrib,←sum_div,sum_add_distrib,e,sum_ite_eq',mem_univ,ite_true]
  ring

omit [Fintype D] in
theorem integral_mid (v : Fin 4 → D → ℕ) (even : ∀ j, (∑ i, v i j) % 2 = 0)
    {y : D → ℝ} {i : Fin 4} (pos : ∀ j, 0 ≤ y j)
    (eq : (2:ℕ) • y + (2:ℕ) • counts (v i) = ∑ k, counts (v k)) : ∃ x, counts x = y := by
  refine ⟨fun j => (∑ k, v k j) / 2 - v i j,?_⟩
  funext j
  have u := congrFun eq j
  simp only [two_smul,Pi.add_apply, Finset.sum_apply, counts] at u
  have h : ((∑ k, v k j : ℕ) : ℝ) = 2*((((∑ k, v k j)/2:ℕ)):ℝ) := by
    exact_mod_cast (show (∑ k, v k j) = 2*((∑ k, v k j)/2) by have := even j; omega)
  rw [Nat.cast_sum] at h
  have t : (v i j:ℝ) ≤ ((((∑ k, v k j)/2:ℕ)):ℝ) := by linarith [pos j]
  simp only [counts,Nat.cast_sub (show v i j ≤ (∑ k, v k j)/2 by exact_mod_cast t)]
  linarith

omit [Fintype D] in
theorem apply_weights (t : Fin 4 → ℝ) (one : (∑ i, t i) = 1) (p : ∀ i, 0 ≤ t i)
    (v : Fin 4 → D → ℝ) (f : (D → ℝ) →ₗ[ℝ] ℝ) (b : ℝ)
    (le : ∀ i, b ≤ f (v i)) :
    b ≤ f (∑ i, t i • v i) := by
  simp only [map_sum,map_smul,smul_eq_mul]
  have e : (∑ i, t i*b) = b := by rw [←Finset.sum_mul,one,one_mul]
  exact e.ge.trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le i) (p i)))

omit [Fintype I] in
theorem opposite (d : Fintype.card D = 3) {g : I → D → ℝ}
    (cfg : Config N w q) (zero : ∀ i, total (g i) (w i) = 0)
    (cross : ∀ i j, i ≠ j → 0 < total (g i) (w j))
    (a : Fin 4 → I)
    (h : (D → ℝ) →ₗ[ℝ] ℝ) (ht : ∀ i, h (counts (w (a i))) = 1)
    (even : ∀ j, (∑ i, w (a i) j) % 2 = 0) :
    ∃ i l, i ≠ l ∧ (2:ℕ) • counts (w (a l)) + (2:ℕ) • counts (w (a i)) =
      ∑ k, counts (w (a k)) := by
  let v := fun i => counts (w (a i))
  obtain ⟨i,t,ti,p,one,eq⟩ := reflected d v h ht
  have pos (j) : 0 ≤ (∑ k, t k • v k) j := by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_nonneg (fun k _ => mul_nonneg (p _) (Nat.cast_nonneg _))
  obtain ⟨x,ex⟩ := integral_mid (fun k => w (a k)) even pos eq
  have hx : Hull (Graviterra.Criterion.D w q) x := by
    intro f b le
    rw [←eval_counts,ex]
    exact apply_weights t one p v _ b (fun k => le _ (Or.inr (Or.inr ⟨a k,rfl⟩)))
  have c : cost x ≤ N := by
    have b : -(N:ℝ) ≤ evalF (fun _ => -1) (counts x) := by
      rw [ex]
      apply apply_weights t one p v
      intro k
      unfold v
      rw [eval_counts,total_neg_one,neg_le_neg_iff]
      exact_mod_cast (cfg.1 (a k)).2
    rw [eval_counts,total_neg_one,neg_le_neg_iff] at b
    exact_mod_cast b
  have no0 : x ≠ 0 := by
    have t1 : 1 ≤ h (counts x) := by
      rw [ex]
      exact apply_weights t one p v h 1 (fun k => (ht k).ge)
    rintro rfl
    have z : counts (0 : D → ℕ) = 0 := by ext; simp [counts]
    rw [z,map_zero] at t1
    norm_num at t1
  obtain ⟨s,es⟩ := ((Or.resolve_left (cfg.2.2.2.1 x hx) no0).resolve_left
    (fun e => cfg.2.1.not_ge (e ▸ c)))
  have e := zero s
  rw [←eval_counts,← es,ex,map_sum] at e
  have nn (k : Fin 4) (_ : k ∈ univ) : 0 ≤ evalF (g s) (t k • v k) := by
    rw [map_smul,smul_eq_mul]
    apply mul_nonneg (p _)
    unfold v
    rw [eval_counts]
    by_cases same : s = a k
    · subst s; exact (zero _).ge
    exact (cross _ _ same).le
  obtain ⟨l,lt⟩ : ∃ l, t l ≠ 0 := by
    by_contra! z; simp [z] at one
  have z := (sum_eq_zero_iff_of_nonneg nn).mp e l (mem_univ _)
  rw [map_smul,smul_eq_mul] at z
  have se : s = a l := by
    by_contra ne
    exact (cross s _ ne).ne' ((mul_eq_zero.mp z).resolve_left lt)
  refine ⟨i,l,fun e => lt (e ▸ ti),?_⟩
  subst s
  rw [←ex,es] at eq
  exact eq
end Graviterra.Frontier


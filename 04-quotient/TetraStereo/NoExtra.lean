module
public import TetraStereo.NormFaces

@[expose] public section
/-!
# Graviterra · Minimal contacts and the unique top of the hull
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Criterion
open Finset
open Replication.FiniteBudget
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {N : ℕ} {w : I → J → ℕ} {q : J → ℕ}
set_option maxHeartbeats 900000

theorem no_extra {g : I → J → ℝ}
    (legal : ∀ i, 0 < cost (w i) ∧ cost (w i) ≤ N) (top : N < cost q)
    (zero : ∀ i, total (g i) (w i) = 0)
    (cross : ∀ i j, i ≠ j → 0 < total (g i) (w j)) (wins : ∀ i, 0 < total (g i) q)
    (priv : ∀ i x, 0 < cost x → cost x ≤ N → total (g i) x = 0 →
      (∀ j, j ≠ i → 0 < total (g j) x) → cost (w i) ≤ cost x)
    (cheap : ∀ x, 0 < cost x → (∀ i, 0 < total (g i) x) → cost q ≤ cost x) :
    ∀ x, Hull (D w q) x → x ∈ D w q := by
  intro x hx
  by_cases h0 : x = 0
  · exact Or.inl h0
  have pos : 0 < cost x := by
    by_contra! h
    apply h0
    exact le_same (z:=x) (x:=0) (fun _ => Nat.zero_le _) (h.trans (Nat.zero_le _)) |>.symm
  by_cases eq : ∃ i, total (g i) x = 0
  · obtain ⟨i,zi⟩ := eq
    obtain ⟨le,gx⟩ := on_ray hx pos (fun i => (legal i).1) zero cross wins i zi
    have bound : cost x ≤ N := (sum_le_sum (fun j _ => le j)).trans (legal i).2
    exact Or.inr (Or.inr ⟨i,le_same le (priv i x pos bound zi gx)⟩)
  have good : ∀ i, 0 < total (g i) x := by
    intro i
    refine lt_of_le_of_ne ?_ (fun e => eq ⟨i,e.symm⟩)
    apply hx _ 0
    rintro y (rfl|rfl|⟨k,rfl⟩)
    · simp [total]
    · exact (wins i).le
    by_cases e : i = k
    · subst k; exact (zero i).ge
    exact (cross i k e).le
  have big := cheap x pos good
  have t (y) (hy : y ∈ D w q) : cost y ≤ cost q ∧ (cost y = cost q → y = q) := by
    rcases hy with rfl|rfl|⟨i,rfl⟩
    · have : cost (0 : J → ℕ) = 0 := by simp [cost]
      omega
    · exact ⟨le_rfl,fun _ => rfl⟩
    have := legal i
    omega
  have b : ∀ y ∈ D w q, -(cost q:ℝ) ≤ total (fun _ => -1) y := by
    intro y hy
    rw [total_neg_one,neg_le_neg_iff]
    exact_mod_cast (t y hy).1
  have same : total (fun _ => -1) x = -(cost q:ℝ) := by
    refine le_antisymm ?_ (hx _ _ b)
    rw [total_neg_one,neg_le_neg_iff]
    exact_mod_cast big
  have hh := lowerFace (finD w q) hx _ _ b same
  refine Or.inr (Or.inl (le_same (each_le hh ?_) big))
  rintro y ⟨h,e⟩
  rw [total_neg_one,neg_inj] at e
  exact Or.inr ((t _ h).2 (by exact_mod_cast e))

theorem cheapest {g : I → J → ℝ} {M : ℕ}
    (win : ∃ x, 0 < cost x ∧ cost x ≤ M ∧ ∀ i, 0 < total (g i) x) :
    ∃ y, 0 < cost y ∧ cost y ≤ M ∧ (∀ i, 0 < total (g i) y) ∧
      ∀ x, 0 < cost x → (∀ i, 0 < total (g i) x) → cost y ≤ cost x := by
  obtain ⟨z,hz,bz,wz⟩ := win
  let S := univ.filter fun x : Word J M => ∀ i, 0 < total (g i) x.val
  obtain ⟨y,hy,hm⟩ := exists_min_image S (fun a => cost a.val)
    ⟨⟨z,hz,bz⟩,mem_filter.mpr ⟨mem_univ _,wz⟩⟩
  refine ⟨y.val,y.property.1,y.property.2,(mem_filter.mp hy).2,?_⟩
  intro x hp hw
  by_cases b : cost x ≤ M
  · exact hm ⟨x,hp,b⟩ (mem_filter.mpr ⟨mem_univ _,hw⟩)
  exact y.property.2.trans (lt_of_not_ge b).le

end Graviterra.Criterion


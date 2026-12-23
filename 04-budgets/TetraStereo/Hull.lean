module
public import TetraStereo.Facets
public import TetraStereo.Natural
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
/-!
# Graviterra · The actual downward hull and its vertices
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Facets
open Graviterra.Capacity
open Finset
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ}

lemma sub_hull (data : covers H Set.univ A) :
    convexHull ℝ (A : Set (D → ℝ)) ⊆ P H := by
  refine convexHull_min (fun a ha w => data.1 a ha w trivial) ?_
  intro x hx y hy a b ha hb eq w
  change eval (fun i => a * x i + b * y i) w ≤ H w
  have e : b = 1-a := by linarith
  rw [e,mix]
  nlinarith [mul_le_mul_of_nonneg_left (hx w) ha,
    mul_le_mul_of_nonneg_left (hy w) (show 0 ≤ 1-a by linarith)]

theorem downward (data : covers H Set.univ A) :
    P H = {x | ∃ y ∈ convexHull ℝ (A : Set (D → ℝ)), x ≤ y} := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,_⟩ := data.2 0 trivial
    let _ : Nonempty A := ⟨⟨a,ha⟩⟩
    obtain ⟨t,ht,sum,le⟩ := (Graviterra.Scores.domination x (fun i : A => i.val)).mp
      (fun w _ => by
        obtain ⟨b,hb,eb⟩ := data.2 w trivial
        exact ⟨⟨b,hb⟩,(hx w).trans_eq eb.symm⟩)
    refine ⟨∑ i : A, t i • i.val, mem_convexHull_of_exists_fintype t
      (fun i : A => i.val) ht sum (fun i => i.property) rfl,?_⟩
    intro j
    change x j ≤ (∑ i : A, t i • i.val) j
    rw [Finset.sum_apply]
    exact le j
  rintro ⟨y,hy,le⟩ w
  exact (ev_mono le w).trans (sub_hull data hy w)

theorem vertices_subset (data : covers H Set.univ A) :
    (P H).extremePoints ℝ ⊆ (A : Set (D → ℝ)) := by
  intro x hx
  have h := hx.1
  rw [downward data] at h
  obtain ⟨y,hy,xy⟩ := h
  have ez : y = x := by
    apply hx.2 (sub_hull data hy) (x₂ := x + x - y)
    · intro w
      refine (ev_mono (fun j => ?_) w).trans (hx.1 w)
      change x j + x j - y j ≤ x j
      linarith [xy j]
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext j
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  apply extremePoints_convexHull_subset (𝕜 := ℝ)
  exact ⟨ez ▸ hy,fun _ hu _ hv => hx.2 (sub_hull data hu) (sub_hull data hv)⟩

theorem vertices (data : covers H Set.univ A)
    (wins : ∀ a ∈ A, ∃ p, strictAt A a p ∧ ∀ j, 0 < p j) :
    (P H).extremePoints ℝ = (A : Set (D → ℝ)) := by
  refine Set.Subset.antisymm (vertices_subset data) ?_
  intro a ha
  obtain ⟨p,win,pos⟩ := wins a ha
  refine ⟨fun w => data.1 a ha w trivial,?_⟩
  rintro x hx y hy ⟨r,s,hr,hs,eq,h⟩
  have ty : eval y p ≤ eval a p := (hy p).trans_eq (top data ha win).symm
  have e : eval x p = eval a p := by
    apply le_antisymm ((hx p).trans_eq (top data ha win).symm)
    have ea : eval a p = r * eval x p + (1-r) * eval y p := by
      conv => lhs; rw [← h]
      change eval (fun j => r*x j+s*y j) p = _
      rw [show s = 1-r by linarith,mix]
    nlinarith [mul_le_mul_of_nonneg_left ty hs.le]
  have le := dominated data hx win e
  ext j
  exact (le j).eq_or_lt.resolve_right (fun hlt => (ev_strict le hlt (pos j)).ne e)

#print axioms downward
#print axioms vertices
end Graviterra.Facets


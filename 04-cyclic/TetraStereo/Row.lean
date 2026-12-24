module
public import TetraStereo.Attainment

/-!
# Graviterra · Tight rows and extreme points of count-word regions
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Rows may be repeated with different costs. The feasible region is
unchanged on replacing each group by its least cost.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Sweep
open Finset Filter Module Graviterra.Capacity
open scoped Classical
variable {I : Type} [Fintype I] {n : ℕ}

def region (n : ℕ) (r : ℕ → I → ℕ) (g : ℕ → ℝ) : Set (I → ℝ) :=
  {x | ∀ i ∈ range n, eval x (r i) ≤ g i}

def tight (n : ℕ) (r : ℕ → I → ℕ) (g : ℕ → ℝ) (x : I → ℝ) :=
  (range n).filter (fun i => eval x (r i) = g i)

variable {r : ℕ → I → ℕ} {g : ℕ → ℝ} {x : I → ℝ}

lemma rigid (hx : x ∈ (region n r g).extremePoints ℝ)
    (u : I → ℝ) (ker : ∀ i ∈ tight n r g x, eval u (r i) = 0) : u = 0 := by
  let y (z : I → ℝ) (m : ℕ) (j : I) := x j + (m:ℝ)⁻¹ * z j
  have good (z : I → ℝ) (hz : ∀ i ∈ tight n r g x, eval z (r i) = 0) :
      ∀ᶠ m : ℕ in atTop, ∀ i ∈ range n, eval (y z m) (r i) ≤ g i := by
    apply (range n).eventually_all.mpr
    intro i hi
    have eq (m : ℕ) : eval (y z m) (r i) = eval x (r i) + (m:ℝ)⁻¹ * eval z (r i) := by
      simp only [eval,y,mul_add,sum_add_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rcases (hx.1 i hi).eq_or_lt with h|h
    · exact Eventually.of_forall fun m => by
        rw [eq,h,hz i (mem_filter.mpr ⟨hi,h⟩)]
        simp
    filter_upwards [eventually_ge_atTop 1,Facets.Polar.large (sub_pos.mpr h) (-eval z (r i))] with m hm l
    have mp : (0:ℝ) < m := by exact_mod_cast hm
    rw [eq]
    field_simp
    linarith
  have neg (i) (hi : i ∈ tight n r g x) : eval (-u) (r i) = 0 := by
    rw [show eval (-u) (r i) = - eval u (r i) by simp [eval,sum_neg_distrib],ker _ hi,neg_zero]
  obtain ⟨m,⟨left,right⟩,m1⟩ :=
    (((good u ker).and (good (-u) neg)).and (eventually_ge_atTop 1)).exists
  have mp : (0:ℝ) < m := by exact_mod_cast m1
  have e : y u m = x := by
    apply hx.2 (x₁ := y u m) left (x₂ := y (-u) m) right
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext j
    simp only [y,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
    ring
  ext j
  have ee := congrFun e j
  simp only [y,add_eq_left,mul_eq_zero,inv_eq_zero,mp.ne',false_or] at ee
  exact ee

lemma many (hx : x ∈ (region n r g).extremePoints ℝ) :
    Fintype.card I ≤ (tight n r g x).card := by
  let L : (I → ℝ) →ₗ[ℝ] (↥(tight n r g x) → ℝ) :=
    { toFun := fun v i => eval v (r i.val)
      map_add' := by intros;ext;simp [eval,mul_add,sum_add_distrib]
      map_smul' := by
        intro c v
        ext i
        simp only [eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  have inj : Function.Injective L := by
    intro y z eq
    apply sub_eq_zero.mp
    apply rigid hx
    intro i hi
    exact congrFun (show L (y-z) = 0 by rw [map_sub,eq,sub_self]) ⟨i,hi⟩
  simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj

lemma unique_vertex (hx : x ∈ region n r g)
    (uniq : ∀ y, y ∈ region n r g → tight n r g x ⊆ tight n r g y → y = x) :
    x ∈ (region n r g).extremePoints ℝ := by
  refine ⟨hx,?_⟩
  rintro y hy v hv ⟨a,b,pa,pb,ab,e⟩
  apply uniq y hy
  intro i hi
  obtain ⟨m,t⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨m,?_⟩
  have combo : a * eval y (r i) + b * eval v (r i) = g i := by
    rw [← t,← e]
    simp only [eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> exact sum_congr rfl (fun _ _ => by ring)
  refine (hy i m).eq_of_not_lt ?_
  intro l
  have l' := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left l pa)
    (mul_le_mul_of_nonneg_left (hv i m) pb.le)
  rw [← add_mul,ab,one_mul,combo] at l'
  exact lt_irrefl _ l'

theorem region_words (n : ℕ) (r : ℕ → I → ℕ) (g : ℕ → ℝ) :
    ∃ G : (I → ℕ) → ℝ, region n r g =
      {x : I → ℝ | ∀ w ∈ (range n).image r, eval x w ≤ G w} := by
  let B (w : I → ℕ) := (range n).filter fun i => r i = w
  have pick (w : I → ℕ) : ∃ j : ℕ, w ∈ (range n).image r →
      j ∈ B w ∧ ∀ i ∈ B w, g j ≤ g i := by
    by_cases m : w ∈ (range n).image r
    · obtain ⟨i,hi,eq⟩ := mem_image.mp m
      obtain ⟨j,hj,h⟩ := exists_min_image (B w) g ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩
      exact ⟨j,fun _ => ⟨hj,h⟩⟩
    exact ⟨0,fun e => (m e).elim⟩
  choose j best using pick
  refine ⟨fun w => g (j w),?_⟩
  ext x
  constructor
  · intro hx w hw
    obtain ⟨hi,eq⟩ := mem_filter.mp (best w hw).1
    have h := hx (j w) hi
    rw [eq] at h
    exact h
  intro hx i hi
  have m := mem_image_of_mem r hi
  exact (hx _ m).trans ((best _ m).2 i (mem_filter.mpr ⟨hi,rfl⟩))

end Graviterra.Sweep
end

module
public import TetraStereo.SmallDouble

@[expose] public section
/-!
# Graviterra · A rational pair of directed triangles

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Write a quadratic target as a rational affine image of t with
t² = D > 0 rational, t > 0. Use the multiplier u = 2 + bt.
The forward gaps are u times the reverse gaps at two vertices.
The last pair has reciprocal multiplier u⁻².
-/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Game

def cycle (p q z d : ℚ) : Game (Fin 3) (Fin 3) where
  loop i j := i = j
  reward i j := ![![0,p,q],![q,0,p],![z,d,0]] i j

theorem cycle_equal {p q z d : ℚ} {t u : ℝ} (hu : 0 < u) (hq : (q:ℝ) < t)
    (hz : t < z) (hp : p - t = u * (t-q)) (hd : t-d = u^2 * (z-t)) :
    (cycle p q z d).Equalizers t := by
  refine ⟨![u * (z-t),z-t,t-q],![u^2,1,u],?_,?_⟩
  · refine ⟨fun i => ?_,fun j => exists_ne j,fun j => ?_⟩
    · fin_cases i <;> simp <;> first | positivity | assumption
    · fin_cases j <;> simp [Fin.sum_univ_succ,gap,cycle,hp,
        show d-t = -(u^2 * (z-t)) by linarith] <;> ring
  · refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
    · fin_cases i <;> simp <;> positivity
    · obtain ⟨j,hj⟩ := exists_ne i
      exact ⟨j,hj.symm⟩
    · fin_cases i <;> simp [Fin.sum_univ_succ,gap,cycle,hp,
        show d-t = -(u^2 * (z-t)) by linarith] <;> ring

def slope (D : ℚ) := 4 * (D+1) / D
def lo (D : ℚ) := 3 / slope D
def hi (D : ℚ) := slope D * D - 2 * lo D
def offset (D : ℚ) := 4 + (slope D)^2 * D
def endHi (D : ℚ) := (offset D + 1) / (4 * slope D)
def endLo (D : ℚ) := 4 * slope D * D - offset D * endHi D

theorem radical (D : ℚ) (t : ℝ) (ht : 0 < t) (h : t ^ 2 = D) :
    (cycle (hi D) (lo D) (endHi D) (endLo D)).Equalizers t := by
  have hD : (0:ℝ) < D := h ▸ pow_pos ht _
  have hb : (slope D : ℝ) = 4 * (D+1 : ℝ) / D := by simp [slope]
  have hb' : (0:ℝ) < slope D := by rw [hb]; positivity
  have h1 : (lo D : ℝ) * slope D = 3 := by
    rw [lo,Rat.cast_div,Rat.cast_ofNat,div_mul_cancel₀ _ hb'.ne']
  have h2 : (endHi D : ℝ) * (4 * slope D) = offset D + (1:ℝ) := by
    simp only [endHi,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one]
    exact div_mul_cancel₀ _ (by positivity)
  have h3 : (offset D : ℝ) = 4 + (slope D:ℝ)^2 * D := by simp [offset]
  refine cycle_equal (u := 2 + slope D*t) (by positivity) ?_ ?_ ?_ ?_
  · apply (mul_lt_mul_iff_left₀ hb').mp
    rw [h1,hb,← mul_div_assoc,lt_div_iff₀ hD,← h]
    have h4 : 3*t < 4*(t^2+1) := by nlinarith [sq_nonneg (t-1/2)]
    nlinarith [mul_lt_mul_of_pos_left h4 ht]
  · apply (mul_lt_mul_iff_left₀ (show (0:ℝ) < 4*slope D by positivity)).mp
    rw [h2,h3,← h]
    nlinarith [sq_nonneg (2 - slope D*t)]
  · simp only [hi,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,← h]
    linear_combination t*h1
  · simp only [endLo,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
    rw [h3,← h] at h2 ⊢
    linear_combination -t*h2

def affine {I : Type} (G : Game I I) (a b : ℚ) : Game I I where
  loop := G.loop
  reward i j := a + b * G.reward i j

theorem affine_equal {I : Type} [Fintype I] (G : Game I I) {t : ℝ}
    (h : G.Equalizers t) (a b : ℚ) :
    (affine G a b).Equalizers ((a:ℝ) + b*t) := by
  have hg (i j : I) :
      (affine G a b).gap ((a:ℝ) + b*t) i j = (b:ℝ) * G.gap t i j := by
    by_cases h' : G.loop i j <;> simp [gap,affine,h']; ring
  obtain ⟨x,y,hx,hy⟩ := h
  refine ⟨x,y,⟨hx.1,hx.2.1,?_⟩,⟨hy.1,hy.2.1,?_⟩⟩
  · intro j
    simp only [hg,mul_left_comm (x _) (b:ℝ),← mul_sum,hx.2.2,mul_zero]
  · intro i
    simp only [hg,mul_left_comm (y _) (b:ℝ),← mul_sum,hy.2.2,mul_zero]

theorem quadratic {α : ℝ} (ha : Irrational α) (h : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = 2) :
    ∃ G : Game (Fin 3) (Fin 3), G.loop = Eq ∧ G.Equalizers α := by
  obtain ⟨s,b,e,hk⟩ := quadratic_data ha h hd
  let D : ℚ := s^2 - 4*b
  have he : (2*α+(s:ℝ))^2 = D := by
    dsimp [D];push_cast;linear_combination 4*e
  let G := cycle (hi D) (lo D) (endHi D) (endLo D)
  rcases hk.lt_or_gt with h1|h1
  · have h2 := radical D (-(2*α+s)) (neg_pos.mpr h1) (by rw [neg_sq,he])
    refine ⟨affine G (-s/2) (-1/2),rfl,?_⟩
    convert affine_equal G h2 (-s/2) (-1/2) using 1
    push_cast
    ring
  · refine ⟨affine G (-s/2) (1/2),rfl,?_⟩
    convert affine_equal G (radical D _ h1 he) (-s/2) (1/2) using 1
    push_cast
    ring

end Graviterra.Absorption.Small

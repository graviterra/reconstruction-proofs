module
public import TetraStereo.Extremal
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
/-!
# Graviterra · Three exposed rays and a parallelogram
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

theorem triangle (d : Fintype.card D = 3) (v : Fin 3 → D → ℝ)
    (f : Fin 3 → (D → ℝ) →ₗ[ℝ] ℝ) (z : ∀ i, f i (v i) = 0)
    (p : ∀ i j, i ≠ j → 0 < f i (v j)) (x : D → ℝ) :
    ∃ a b c : ℝ, a • v 0 + b • v 1 + c • v 2 = x := by
  have indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g e
    have a := congrArg (f 0) e
    have b := congrArg (f 1) e
    have c := congrArg (f 2) e
    simp [Fin.sum_univ_succ,map_smul,z] at a b c
    have p01 := p 0 1 (by decide)
    have p02 := p 0 2 (by decide)
    have p10 := p 1 0 (by decide)
    have p12 := p 1 2 (by decide)
    have p20 := p 2 0 (by decide)
    have p21 := p 2 1 (by decide)
    have sign {u v x y : ℝ} (e : u*x + v*y = 0) (px : 0 < x) (py : 0 < y) :
        (u < 0 ∧ 0 < v) ∨ (0 < u ∧ v < 0) ∨ (u = 0 ∧ v = 0) := by
      rcases lt_trichotomy u 0 with hu|hu|hu
      · left
        exact ⟨hu,pos_of_mul_pos_left (by linarith [mul_neg_of_neg_of_pos hu px] : 0 < v*y) py.le⟩
      · subst u
        simp [py.ne'] at e
        exact Or.inr (Or.inr ⟨rfl,e⟩)
      right; left
      exact ⟨hu,lt_of_not_ge fun hn => by
        linarith only [e,mul_pos hu px,mul_nonneg hn py.le]⟩
    have u := sign a p01 p02
    have v := sign b p10 p12
    have w := sign c p20 p21
    intro i
    clear * - u v w i
    fin_cases i <;> simp <;> grind
  have sp := indep.span_eq_top_of_card_eq_finrank' (by simp [d])
  have mem : x ∈ Submodule.span ℝ (Set.range v) := by rw [sp]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at mem
  obtain ⟨g,e⟩ := mem
  exact ⟨g 0,g 1,g 2,by simpa [Fin.sum_univ_succ,add_assoc] using e⟩

theorem no_parallel (d : Fintype.card D = 3) (v : Fin 4 → D → ℝ)
    (f : Fin 4 → (D → ℝ) →ₗ[ℝ] ℝ) (z : ∀ i, f i (v i) = 0)
    (p : ∀ i j, i ≠ j → 0 < f i (v j))
    (x : D → ℝ) (px : ∀ i, 0 < f i x) (h : (D → ℝ) →ₗ[ℝ] ℝ)
    (ht : ∀ i, h (v i) = 1) (hx : h x = 0)
    (i j k l : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (_kl : k ≠ l) :
    v i + v j ≠ v k + v l := by
  intro eq
  let t : Fin 3 → Fin 4 := ![i,j,k]
  have inj : Function.Injective t := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp [t] at eq ⊢ <;> grind
  obtain ⟨a,b,c,e⟩ := triangle d (v ∘ t) (f ∘ t) (fun a => z _)
    (fun _ _ ne => p _ _ (fun x => ne (inj x))) x
  change a • v i + b • v j + c • v k = x at e
  have s := congrArg h e
  simp only [map_add,map_smul,smul_eq_mul,ht,hx,mul_one] at s
  have alt : (-b) • v i + (-a) • v j + (-c) • v l = x := by
    have u : v l = v i + v j - v k := by rw [eq]; abel
    have r : c = -(a+b) := by linarith
    rw [←e,u,r]
    module
  have sign (u r t : ℝ) (a b c : Fin 4) (ab : a ≠ b) (ac : a ≠ c)
      (y : D → ℝ) (ey : y = u • v a + r • v b + t • v c) (py : 0 < f a y) :
      0 < r ∨ 0 < t := by
    rw [ey] at py
    simp only [map_add,map_smul,smul_eq_mul,z,mul_zero,zero_add] at py
    by_contra! bad
    linarith only [py,mul_nonpos_of_nonpos_of_nonneg bad.1 (p a b ab).le,
      mul_nonpos_of_nonpos_of_nonneg bad.2 (p a c ac).le]
  have s1 := sign a b c i j k ij ik x e.symm (px i)
  have s2 := sign b a c j i k ij.symm jk x (by rw [←e,add_comm (b • v j)]) (px j)
  have s3 := sign c a b k i j ik.symm jk.symm x (by rw [←e];abel) (px k)
  have t1 := sign (-b) (-a) (-c) i j l ij il x alt.symm (px i)
  have t2 := sign (-a) (-b) (-c) j i l ij.symm jl x (by rw [←alt];abel) (px j)
  have t3 := sign (-c) (-b) (-a) l i j il.symm jl.symm x (by rw [←alt];abel) (px l)
  by_cases hc : 0 < c
  · have p1 := t1.resolve_right (by linarith only [hc])
    have p2 := t2.resolve_right (by linarith only [hc])
    rcases s3 with h|h <;> linarith only [p1,p2,h]
  have p1 := s1.resolve_right hc
  have p2 := s2.resolve_right hc
  rcases t3 with h|h <;> linarith only [p1,p2,h]
end Graviterra.Frontier


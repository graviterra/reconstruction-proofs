module
public import TetraStereo.Projection

@[expose] public section
/-!
# Graviterra · Lattice emptiness of all signed cube configurations
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ceiling
open Finset
variable {J : Type}
set_option maxHeartbeats 900000

theorem strict_height {i k : Label} (ne : i ≠ k) {y : Pt J} (ey : y.1 = p k)
    (hy : good k y.2) (z : hd (face i) y = 0) (j : J)
    (a : ℤ) (ha : 0 < a) (ha' : a ≤ dot (height i) (p i) + 1) :
    a * τ i j y ≤ hd (height i) y ∧
      (a ≤ dot (height i) (p i) → a * τ i j y < hd (height i) y) := by
  rw [hd_app,ey] at z
  rw [hd_app,ey,τ_app]
  obtain ⟨pos,big⟩ := ((faces i k hy.1).2 z).2.2.1 ne
  by_cases zero : y.2 j = 0
  · rw [zero,mul_zero,mul_zero]; exact ⟨pos.le,fun _ => pos⟩
  have nf : ¬frozen k := fun fk => zero (hy.2.2.1 fk j)
  rw [(hy.2.1 j).resolve_left zero]
  by_cases ss : sign i = sign k
  · have := big nf ss
    have u : sign i * sign k = 1 := by
      rw [ss]; rcases (unary k).1 with e|e <;> rw [e] <;> decide
    rw [u,mul_one]
    omega
  have u : sign i * sign k = -1 := by
    rcases (unary i).1 with e|e <;> rcases (unary k).1 with f|f <;>
      rw [e,f] at ss ⊢ <;> first | contradiction | decide
  rw [u,mul_neg_one]
  omega

theorem at_top (fin : (D J).Finite) {x : Pt J} (hx : Hull (D J) x) (ex : x.1 = p 30) :
    good 30 x.2 := by
  have hz : (-hd H) x = -30 := by
    rw [LinearMap.neg_apply,hd_app,ex]; decide
  have hu : ∀ y ∈ D J, -30 ≤ (-hd H) y := by
    rintro y (rfl|⟨k,e,h⟩)
    · rw [map_zero]; decide
    rw [LinearMap.neg_apply,hd_app,e]
    have := bounds k h.1
    omega
  let A : Set (Pt J) := {y | y ∈ D J ∧ (-hd H) y = -30}
  have ha : Hull A x := hx.restrictTo fin _ _ hu hz
  have traceA : ∀ y ∈ A, ∃ k, y.1 = p k ∧ good k y.2 ∧ 0 ≤ p k 4 - p k 3 ∧
      (p k 4 = p k 3 → k = 30) := by
    rintro y ⟨(rfl|⟨k,e,h⟩),u⟩
    · rw [map_zero] at u; omega
    rw [LinearMap.neg_apply,hd_app,e] at u
    refine ⟨k,e,h,?_⟩
    exact (bounds k h.1).2.2.2.2.2.2.2.2.2.2.2.2 (by omega)
  have hl : ∀ y ∈ A, 0 ≤ (coord 4 - coord 3 : Form J) y := by
    intro y hy
    obtain ⟨k,e,_,g,_⟩ := traceA y hy
    rw [LinearMap.sub_apply,coord_app,coord_app,e]; exact g
  have he : (coord 4 - coord 3 : Form J) x = 0 := by
    rw [LinearMap.sub_apply,coord_app,coord_app,ex]; decide
  have hb := ha.restrictTo (fin.subset (fun _ h => h.1)) _ _ hl he
  refine ⟨by decide, transfer hb ?_,fun fr => False.elim (by revert fr; decide),fun h => by omega⟩
  rintro y ⟨hy,z⟩
  obtain ⟨k,e,h,_,r⟩ := traceA y hy
  rw [LinearMap.sub_apply,coord_app,coord_app,e] at z
  rw [← r (by omega)]
  exact h.2.1

variable [Fintype J]
theorem lattice_empty (fin : (D J).Finite) : ∀ x, Hull (D J) x → x ∈ D J := by
  intro x hx
  by_cases h0 : x = 0
  · exact Or.inl h0
  obtain ⟨i,e⟩ := projection fin hx h0
  refine Or.inr ⟨i,e,?_⟩
  by_cases hi : i = 30
  · subst i; exact at_top fin hx e
  have hh : Hull (active J i) x := hx.restrictTo fin _ _ (lower_face i) (on_face e)
  have d := transfer (i := i) hh (fun _ hy => (digit_face hi hy).1)
  have large : 31 ≤ i.val → ∃ j, x.2 j ≠ 0 := by
    intro h31
    by_contra! z
    have hs := hh.restrictTo (fin.subset (fun _ h => h.1)) (sumτ i) 0
      (fun y hy => (sum_bits i y (digit_face hi hy).1).1) ((sum_bits i x d).2.mpr z)
    have m : x.1 4 ≤ 0 := by
      apply hs.upper (coord 4) 0
      rintro y ⟨hy,u⟩
      have yz := (sum_bits i y (digit_face hi hy).1).2.mp u
      rcases hy with ⟨rfl|⟨k,ek,hk⟩,w⟩
      · exact le_rfl
      rw [hd_app,ek] at w
      have kl : 30 ≥ k.val := by
        by_contra! kk
        obtain ⟨j,nj⟩ := hk.2.2.2 kk
        exact nj (yz j)
      have ke := (((faces i k hk.1).2 w).2.2.2.2 h31 kl).2
      rw [coord_app,ek,ke]
      decide
    have vi : ∀ l : Label, 31 ≤ l.val → 0 < p l 4 := by decide
    rw [e] at m
    exact (vi i h31).not_ge m
  have small : i.val < 34 := by
    by_contra! h34
    obtain ⟨j,hj⟩ := large (by omega)
    let a := dot (height i) (p i) + 1
    have hp := (unary i).2.2.1
    have u : 0 ≤ (hd (height i) - a • τ i j : Form J) x := by
      apply hh _ 0
      rintro y ⟨(rfl|⟨k,ek,hk⟩),w⟩
      · rw [map_zero]
      rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_nonneg]
      exact (strict_height (i := i) (by intro eq; subst k; have := hk.1; omega)
        ek hk w j a (by unfold a; omega) le_rfl).1
    have val1 : τ i j x = 1 := (bit i (d j)).2.2.2.mpr ((d j).resolve_left hj)
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,val1,mul_one,hd_app,e] at u
    unfold a at u
    omega
  refine ⟨small,d,?_,large⟩
  intro fr j
  exact le_antisymm
    (hh.upper (tail j) 0 (fun y hy => ((digit_face hi hy).2 fr j).le))
    (hh (tail j) 0 (fun y hy => ((digit_face hi hy).2 fr j).ge))

#print axioms lattice_empty

end Graviterra.Ceiling

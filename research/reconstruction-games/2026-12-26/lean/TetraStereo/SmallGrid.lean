module
public import TetraStereo.SmallLaw

@[expose] public section
/-! Graviterra · Common rational denominators. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix
variable {m k l d r : ℕ} {x y : ℚ}

def Den (d : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (d:ℚ)*x = z

namespace Den
theorem zero (d : ℕ) : Den d 0 := ⟨0,by simp⟩
theorem one (d : ℕ) : Den d 1 := ⟨d,by simp⟩
theorem neg (hx : Den d x) : Den d (-x) := by
  obtain ⟨z,hz⟩ := hx
  exact ⟨-z,by rw [mul_neg,hz,Int.cast_neg]⟩
theorem add (hx : Den d x) (hy : Den d y) : Den d (x+y) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  exact ⟨z+w,by rw [mul_add,hz,hw,Int.cast_add]⟩
theorem sub (hx : Den d x) (hy : Den d y) : Den d (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
theorem mul (hx : Den d x) (hy : Den r y) : Den (d*r) (x*y) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  exact ⟨z*w,by rw [Nat.cast_mul,mul_mul_mul_comm,hz,hw,Int.cast_mul]⟩
theorem lift (hx : Den d x) (h : d ∣ r) : Den r x := by
  obtain ⟨u,rfl⟩ := h
  simpa using hx.mul (one u)
theorem sum {I : Type} [Fintype I] {f : I → ℚ} (h : ∀ i, Den d (f i)) :
    Den d (∑ i, f i) := by
  choose z hz using h
  exact ⟨∑ i, z i,by rw [mul_sum,Int.cast_sum];simp only [hz]⟩
theorem product {I : Type} [Fintype I] {f : I → ℚ} (h : ∀ i, Den d (f i)) :
    Den (d^Fintype.card I) (∏ i, f i) := by
  choose z hz using h
  refine ⟨∏ i,z i,?_⟩
  rw [Int.cast_prod]
  simp only [← hz,prod_mul_distrib,prod_const,card_univ,Nat.cast_pow]

theorem determinant {A : Sq m ℚ} (h : ∀ i j, Den d (A i j)) : Den (d^m) A.det := by
  rw [det_apply]
  apply sum
  intro σ
  rw [Units.smul_def,zsmul_eq_mul]
  have hs : Den 1 ((Equiv.Perm.sign σ : ℤ) : ℚ) := ⟨_,by rw [Nat.cast_one,one_mul]⟩
  simpa only [Fintype.card_fin,one_mul] using hs.mul (product fun i => h (σ i) i)

theorem adj {A : Sq m ℚ} (h : ∀ i j, Den d (A i j)) (i j : Fin m) :
    Den (d^m) (A.adjugate i j) := by
  rw [adjugate_apply]
  apply determinant
  intro a b
  by_cases e : a = j
  · subst a
    rw [updateRow_self,Pi.single_apply]
    split
    · exact one _
    · exact zero _
  · rw [updateRow_ne e]
    exact h _ _

theorem powers {A : Sq m ℚ} (h : ∀ i j, Den d (A i j)) (t : ℕ) (i j : Fin m) :
    Den (d^t) ((A^t) i j) := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply]
    split
    · exact one _
    · exact zero _
  | succ t ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply]
    exact sum (fun a => (h i a).mul (ih a j))

theorem clear {z : ℤ} (h : (d:ℚ)*x = z) :
    (d:ℝ) * |(x:ℝ)| = z.natAbs := by
  have he : (d:ℝ)*(x:ℝ) = z := by exact_mod_cast h
  rw [← abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)),← abs_mul,he]
  simp
theorem lower (hd : 0 < d) (h : Den d x) (hx : x ≠ 0) :
    1 ≤ (d:ℝ) * |(x:ℝ)| := by
  obtain ⟨z,hz⟩ := h
  rw [clear hz]
  have h1 : z ≠ 0 := fun e => by
    rw [e,Int.cast_zero] at hz
    exact hx ((mul_eq_zero.mp hz).resolve_left (by positivity))
  exact_mod_cast Int.natAbs_pos.mpr h1
end Den

def Grid (B : Scale m) (k : ℕ) (A : Sq m ℚ) : Prop :=
  (∀ i j, |(A i j : ℝ)| ≤ B.w k) ∧
  ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ B.w k ∧ ∀ i j, Den d (A i j)

namespace Grid
variable {B : Scale m} {A D : Sq m ℚ}
theorem bump (h : Grid B k A) (hl : k ≤ l) : Grid B l A := by
  obtain ⟨ha,d,hp,hd,hq⟩ := h
  exact ⟨fun i j => (ha i j).trans (B.mono hl),d,hp,hd.trans (B.mono hl),hq⟩

theorem fit (h : Grid B k A) : Close 0 B k (liftQ A) (liftQ A) :=
  Close.fixed le_rfl h.1

theorem mul (h : Grid B k A) (g : Grid B k D) : Grid B (k+2) (A*D) := by
  refine ⟨fun i j => ?_,?_⟩
  · change |liftQ (A*D) i j| ≤ _
    rw [map_mul,Matrix.mul_apply]
    exact (Track.aggregate (fun t => (h.fit i t).times (g.fit t j) le_rfl) le_rfl).a
  · obtain ⟨d,hp,hd,hq⟩ := h.2
    obtain ⟨r,hr,hr',hq'⟩ := g.2
    refine ⟨d*r,by positivity,?_,fun i j =>
      by rw [Matrix.mul_apply];exact Den.sum (fun t => (hq i t).mul (hq' t j))⟩
    rw [Nat.cast_mul]
    apply le_trans _ ((B.power (k := 2) k (by omega)).trans (B.mono (by omega)))
    rw [sq]
    exact mul_le_mul hd hr' (by positivity) (B.pos _).le
end Grid
end Graviterra.Absorption.Small

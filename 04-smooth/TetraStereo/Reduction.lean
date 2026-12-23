module
public import TetraStereo.Descent

@[expose] public section
/-! Graviterra · The mixed-ray criterion is independent of determinant calculations. -/
namespace Graviterra.Smooth
open Finset

def mix (a b c d : ℕ) (x y z u : Q) :=
  plus (plus (times a x) (times b y)) (plus (times c z) (times d u))

structure Safe (q : Q) (U : Finset Q) : Prop where
  size : U.card = 14
  axes : ∀ x ∈ anchors q, x ∈ U
  pos : ∀ x ∈ U, Pos x
  bound : ∀ x ∈ U, Below x q
  covers : ∀ i, 0 < i → i < 16 → i ≠ code q → ∃ x ∈ U, code x = i
  prim : ∀ x ∈ U, divisor x ≤ 1
  top : divisor q ≤ 1
  clean : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ u ∈ U, x ≠ y →
    ∀ a b c d, 0 < a → 0 < b →
    let t := mix a b c d x y z u
    Below (times (divisor t) q) t

variable {w q : Q} {N : ℕ} {U : Finset Q} {g : Q → Q → ℝ}

theorem partner (h : Frame N w q U) (x : Q) (p : ℕ) (hp : 0 < p) (maxp : p < 16)
    (top : p ≠ code q) (ne : p ≠ code x) :
    ∃ y ∈ U, y ≠ x ∧ code y = p := by
  obtain ⟨y,hy,eq⟩ := h.parity p maxp
  simp only [mem_insert] at hy
  rcases hy with rfl|rfl|hy
  · simp [code,zero] at eq; omega
  · exact (top eq.symm).elim
  exact ⟨y,hy,fun a => ne (a ▸ eq.symm),eq⟩

theorem two (h : Frame N w q U) (e : Expose q U g) (x y : Q)
    (hx : x ∈ U) (hy : y ∈ U) (ne : y ≠ x) : Below q (plus x y) := by
  apply dominates h e
  intro v hv
  rw [(e v hv).1]
  by_cases nv : x = v
  · subst v
    rw [(e x hx).2.1,zero_add]
    exact (e x hx).2.2.2 y hy ne
  exact add_pos_of_pos_of_nonneg ((e v hv).2.2.2 x hx nv) (nn e hv (by simp [hy]))

set_option maxHeartbeats 3000000
theorem positive (h : Frame N w q U) (e : Expose q U g) {x : Q} (hx : x ∈ U) :
    Pos x := by
  have aux (p : ℕ) (hp : 0 < p) (hp' : p < 16) (ne : p ≠ code q) (ne' : p ≠ code x) :
      ∃ y, code y = p ∧ Below y q ∧ Below q (plus x y) := by
    obtain ⟨y,hy,yx,eq⟩ := partner h x p hp hp' ne ne'
    exact ⟨y,eq,h.box y hy,two h e x y hx hy yx⟩
  have pair (i j : ℕ) (ai : 0 < i) (aj : 0 < j) (bi : i < 16) (bj : j < 16)
      (ni : i ≠ code q) (nj : j ≠ code q) (ij : i ≠ j) :
      ∃ y, (code y = i ∨ code y = j) ∧ Below y q ∧ Below q (plus x y) := by
    by_cases t : i = code x
    · obtain ⟨y,a,b⟩ := aux j aj bj nj (by omega)
      exact ⟨y,.inr a,b⟩
    obtain ⟨y,a,b⟩ := aux i ai bi ni t
    exact ⟨y,.inl a,b⟩
  unfold Pos
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨y,eq,b,c⟩ := pair (2+1*(1-q.a%2)) (4+1*(1-q.a%2))
      (by omega) (by omega) (by omega) (by omega) (by unfold code; omega)
      (by unfold code; omega) (by omega)
    simp only [Below,plus] at b c
    unfold code at eq
    omega
  · obtain ⟨y,eq,b,c⟩ := pair (4+2*(1-q.b%2)) (8+2*(1-q.b%2))
      (by omega) (by omega) (by omega) (by omega) (by unfold code; omega)
      (by unfold code; omega) (by omega)
    simp only [Below,plus] at b c
    unfold code at eq
    omega
  · obtain ⟨y,eq,b,c⟩ := pair (8+4*(1-q.c%2)) (1+4*(1-q.c%2))
      (by omega) (by omega) (by omega) (by omega) (by unfold code; omega)
      (by unfold code; omega) (by omega)
    simp only [Below,plus] at b c
    unfold code at eq
    omega
  · obtain ⟨y,eq,b,c⟩ := pair (1+8*(1-q.d%2)) (2+8*(1-q.d%2))
      (by omega) (by omega) (by omega) (by omega) (by unfold code; omega)
      (by unfold code; omega) (by omega)
    simp only [Below,plus] at b c
    unfold code at eq
    omega

theorem reduce (h : Frame N w q U) : Safe q U := by
  obtain ⟨g,e⟩ := h.exposed
  refine ⟨h.size,h.axes,fun _ hx => positive h e hx,h.box,?_,
    fun _ hx => primitive h e hx,?_,?_⟩
  · intro i hi lt ne
    obtain ⟨x,hx,eq⟩ := h.parity i lt
    simp only [mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · simp [zero,code] at eq; omega
    · exact (ne eq.symm).elim
    exact ⟨x,hx,eq⟩
  · have a := (win_ge h e (x:=q) (fun v hv => (e v hv).2.2.1)).1
    change divisor q * q.a ≤ q.a at a
    exact Nat.le_of_mul_le_mul_right (by simpa using a : divisor q*q.a ≤ 1*q.a) h.positive.1
  intro x hx y hy z hz u hu xy a b c d pa pb
  apply win_ge h e
  intro v hv
  have add := (e v hv).1
  have nx := nn e hv (p:=x) (by simp [hx])
  have ny := nn e hv (p:=y) (by simp [hy])
  have nz := nn e hv (p:=z) (by simp [hz])
  have nu := nn e hv (p:=u) (by simp [hu])
  rw [mix,add,add,add,lin_nat add,lin_nat add,lin_nat add,lin_nat add]
  refine add_pos_of_pos_of_nonneg ?_ (add_nonneg (mul_nonneg (Nat.cast_nonneg _) nz)
    (mul_nonneg (Nat.cast_nonneg _) nu))
  by_cases same : x = v
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) nx)
      (mul_pos (by positivity) ((e v hv).2.2.2 y hy (by subst v; exact xy.symm)))
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) ((e v hv).2.2.2 x hx same))
    (mul_nonneg (Nat.cast_nonneg _) ny)

theorem cap (h : Frame N w q U) : 2 ≤ q.a ∧ wt q ≤ N+1 := by
  let r : Q := ⟨q.a-1,q.b,q.c,q.d⟩
  have hr : r ∈ U := h.axes r (by simp [anchors,r])
  have small := (h.light r hr).2
  have pos := ((reduce h).pos r hr).1
  obtain ⟨a,b,c,d⟩ := h.prices
  have le (x y : ℕ) (p : 0 < x) : y ≤ x*y := by
    simpa using Nat.mul_le_mul_right y p
  simp only [cost,r] at small
  simp only [r] at pos
  unfold wt
  have := le _ (q.a-1) a
  have := le _ q.b b
  have := le _ q.c c
  have := le _ q.d d
  omega

theorem price (h : Frame N w q U) (tight : wt q = N+1) : w = ⟨1,1,1,1⟩ := by
  let r : Q := ⟨q.a-1,q.b,q.c,q.d⟩
  have hr : r ∈ U := h.axes r (by simp [anchors,r])
  have small := (h.light r hr).2
  obtain ⟨p₁,p₂,p₃,p₄⟩ := (reduce h).pos r hr
  obtain ⟨a,b,c,d⟩ := h.prices
  have eq : wt r = N := by have := (cap h).1; simp only [wt,r] at tight ⊢;omega
  have le (x y : ℕ) (p : 0 < x) (s : 0 < y) : x + y ≤ x*y + 1 := by
    nlinarith
  have := le _ _ a p₁
  have := le _ _ b p₂
  have := le _ _ c p₃
  have := le _ _ d p₄
  unfold wt at eq
  unfold cost at small
  rw [← show Q.mk w.a w.b w.c w.d = w from rfl]
  congr 1 <;> omega
end Graviterra.Smooth

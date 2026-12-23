module
public import TetraStereo.Core

@[expose] public section
/-! Graviterra · Coordinatewise descent and the mixed-ray obstruction. -/
namespace Graviterra.Smooth
open Finset
variable {N : ℕ} {w q : Q} {U : Finset Q}

def Wins (U : Finset Q) (g : Q → Q → ℝ) (x : Q) := ∀ v ∈ U, 0 < g v x

def Expose (q : Q) (U : Finset Q) (g : Q → Q → ℝ) :=
  ∀ v ∈ U, Linear (g v) ∧ g v v = 0 ∧
    0 < g v q ∧ ∀ u ∈ U, u ≠ v → 0 < g v u

variable {g : Q → Q → ℝ}
theorem nn (e : Expose q U g) {v : Q} (hv : v ∈ U) {p : Q}
    (hp : p ∈ insert zero (insert q U)) : 0 ≤ g v p := by
  obtain ⟨add,eq,pos,other⟩ := e v hv
  simp only [mem_insert] at hp
  rcases hp with rfl|rfl|hp
  · rw [lin_zero add]
  · exact pos.le
  by_cases same : p = v
  · rw [same,eq]
  exact (other _ hp same).le

set_option maxHeartbeats 1600000
theorem dominates (h : Frame N w q U) (e : Expose q U g)
    {x : Q} (win : Wins U g x) : Below q x := by
  classical
  by_contra outside
  let D := insert zero (insert q U)
  let M := max (wt x) (wt q)
  let bad := fun z => Wins U g z ∧ ¬Below q z ∧ wt z ≤ M
  let S := (box M).toFinset.filter bad
  have ne : S.Nonempty := ⟨x,mem_filter.mpr
    ⟨List.mem_toFinset.mpr (in_box (le_max_left _ _)),win,outside,le_max_left _ _⟩⟩
  have step : ∀ a ∈ S, ∃ p ∈ D, ∃ y ∈ S, plus y y = plus a p := by
    intro a ha
    obtain ⟨wa,ba,ma⟩ := (mem_filter.mp ha).2
    obtain ⟨p,hp,ep⟩ := h.parity (code a) (by unfold code; omega)
    obtain ⟨y,eq⟩ := average ep.symm
    have bp : Below p q := by
      simp only [mem_insert] at hp
      rcases hp with rfl|rfl|hp
      · simp [Below,zero]
      · simp [Below]
      exact h.box _ hp
    have le : wt q ≤ M := le_max_right _ _
    have coord := eq
    simp only [plus,Q.mk.injEq] at coord
    have my : wt y ≤ M := by
      unfold Below at bp
      unfold wt at ma le ⊢
      omega
    refine ⟨p,hp,y,mem_filter.mpr ⟨List.mem_toFinset.mpr (in_box my),?_,?_,my⟩,eq⟩
    · intro v hv
      have eq' := congrArg (g v) eq
      rw [(e v hv).1,(e v hv).1] at eq'
      linarith [wa v hv,nn e hv hp]
    · unfold Below at ba bp ⊢
      omega
  obtain ⟨z,hz,hull⟩ := invariantHull D S ne step
  obtain ⟨winz,bz,_⟩ := (mem_filter.mp hz).2
  have hzD := h.empty z hull
  simp only [mem_insert] at hzD
  rcases hzD with rfl|rfl|hzD
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by rw [h.size]; decide)
    exact (winz u hu).ne (lin_zero (e u hu).1).symm
  · exact bz (by simp [Below])
  exact (winz _ hzD).ne (e _ hzD).2.1.symm


theorem divides (x : Q) : ∃ y, x = times (divisor x) y := by
  let g := divisor x
  have ha : g ∣ x.a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hb : g ∣ x.b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hc : g ∣ x.c := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hd : g ∣ x.d := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  exact ⟨⟨x.a/g,x.b/g,x.c/g,x.d/g⟩, by
    simp [times,show divisor x = g from rfl,Nat.mul_div_cancel' ha,Nat.mul_div_cancel' hb,
      Nat.mul_div_cancel' hc,Nat.mul_div_cancel' hd]⟩

theorem win_ge (h : Frame N w q U) (e : Expose q U g) {x : Q}
    (win : Wins U g x) : Below (times (divisor x) q) x := by
  obtain ⟨y,eq⟩ := divides x
  have wy : Wins U g y := by
    intro v hv
    have t := win v hv
    rw [eq,lin_nat (e v hv).1] at t
    exact pos_of_mul_pos_right t (Nat.cast_nonneg _)
  obtain ⟨a,b,c,d⟩ := dominates h e wy
  conv_rhs => rw [eq]
  exact (show Below (times (divisor x) q) (times (divisor x) y) from
    ⟨Nat.mul_le_mul_left _ a,Nat.mul_le_mul_left _ b,
    Nat.mul_le_mul_left _ c,Nat.mul_le_mul_left _ d⟩)

theorem primitive (h : Frame N w q U) (e : Expose q U g) {x : Q}
    (hx : x ∈ U) : divisor x ≤ 1 := by
  by_contra! big
  obtain ⟨y,eq⟩ := divides x
  have high : (1:ℝ) < divisor x := by exact_mod_cast big
  have hy := h.empty y (by
    intro f add b lo
    have bot := lo zero (by simp)
    rw [lin_zero add] at bot
    have a := lo x (by simp [hx])
    rw [eq,lin_nat add] at a
    by_contra! neg
    nlinarith)
  have neq : x ≠ zero := by
    intro he
    have := (h.light _ hx).1
    simp [he,cost,zero] at this
  have a := congrArg (g x) eq
  rw [(e x hx).2.1,lin_nat (e x hx).1] at a
  have t : g x y = 0 := (mul_eq_zero.mp a.symm).resolve_left (by linarith)
  simp only [mem_insert] at hy
  rcases hy with rfl|rfl|hy
  · exact neq (by rw [eq]; simp [times,zero])
  · exact (e x hx).2.2.1.ne t.symm
  by_cases same : y = x
  · rw [same] at eq
    have := (h.light _ hx).1
    have b := congrArg (cost w) eq
    have u : cost w (times (divisor x) x) = divisor x * cost w x := by
      simp only [cost,times]; ring
    rw [u] at b
    exact (Nat.mul_lt_mul_of_pos_right big this).ne (by simpa using b)
  exact (e x hx).2.2.2 y hy same |>.ne t.symm

end Graviterra.Smooth

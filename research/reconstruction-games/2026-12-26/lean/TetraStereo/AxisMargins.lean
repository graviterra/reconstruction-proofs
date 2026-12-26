module
public import TetraStereo.AxisDeletion
/-! Graviterra · Spectral packing for the price of isolation. -/
@[expose] public noncomputable section
open Matrix Finset
open scoped Classical
namespace Graviterra.Isolation.Axis
variable {d k R H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}
variable {A D : Mat k d} {U : Mat k k}


theorem margin (h : isolates g x B) (hr : 0 < R)
    (hb : (R:ℤ)*(size x + d) ≤ B) (hg : bounded g H) (hp : 0 < H)
    (e : Equiv.Perm (Idx k)) (i : Fin k) :
    ((R:ℝ)+1)^d * score (g (e (some i))) x ≤
    (2*k*(d:ℝ) + size x) * (2*k*(d:ℝ)+1)^(k-1) * (H:ℝ)^k := by
  let A := deleted g x e
  let a := e (some i)
  let δ : ℝ := score (g a) x
  have pos : 0 < δ := by unfold δ;exact_mod_cast (show 0 < score (g a) x from h.center _)
  have bound : δ ≤ H*(size x:ℝ) := by
    have ht : score (g a) x ≤ H*size x := by
      rw [score,size,mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hg _ _)) (h.pos _).le
    unfold δ
    exact_mod_cast ht
  have ub (l) : width A l ≤ (d:ℝ)*H := by
    simpa [width,A] using sum_le_sum (s:=univ) fun j _ => (scaled h hg e l j).2
  have uti : width A i * δ ≤ (d:ℝ)*H := by
    rw [width,sum_mul]
    simpa using sum_le_sum (s:=univ) fun j _ => (le_div_iff₀ pos).mp (scaled h hg e i j).1
  let f (j : Fin k) := 2*((k:ℝ)*width A j)+1
  let c : ℝ := 2*k*(d:ℝ)+1
  have ht : ∀ j, f j ≤ c*H := by
    intro j
    unfold f c
    linarith [show (1:ℝ) ≤ H by exact_mod_cast hp,
      mul_le_mul_of_nonneg_left (ub j) (Nat.cast_nonneg (α:=ℝ) k)]
  have aux : f i * δ ≤ (2*k*(d:ℝ)+size x)*H := by
    unfold f
    linarith [mul_le_mul_of_nonneg_left uti (Nat.cast_nonneg (α:=ℝ) k)]
  have pack := (delete_any h hr hb e).rotated hr
    (show A = (1 : Mat k k) * A by simp) (by simp)
  have one : ∀ j, 0 ≤ f j := by intro;unfold f width; positivity
  have poweq : (H:ℝ)^(k-1)*H = (H:ℝ)^k := by
    have := i.isLt
    rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  calc
    _ ≤ (f i * (c*H)^(k-1))*δ :=
      mul_le_mul_of_nonneg_right (pack.trans (except f one ht i)) pos.le
    _ = f i * δ * (c*H)^(k-1) := by ring
    _ ≤ (2*k*(d:ℝ)+size x)*H * (c*H)^(k-1) :=
      mul_le_mul_of_nonneg_right aux (by unfold c;positivity)
    _ = _ := by rw [mul_pow,←poweq]; unfold c; ring

theorem optimal_margins (h : isolates g x B) (hr : 0 < R)
    (hb : (R:ℤ)*(size x + d) ≤ B) (hg : bounded g H) (hp : 0 < H)
    (hk : 0 < k) {C : ℝ} (he : (H:ℝ)^k ≤ C*((R:ℝ)+1)^d)
    (a : Idx k) :
    (score (g a) x:ℝ) ≤ (2*k*(d:ℝ) + size x) * (2*k*(d:ℝ)+1)^(k-1) * C := by
  let i : Fin k := ⟨0,hk⟩
  have b := margin h hr hb hg hp (Equiv.swap (some i) a) i
  rw [Equiv.swap_apply_left,mul_comm] at b
  have hs : 0 < size x := sum_pos (fun j _ => h.pos j) univ_nonempty
  apply le_of_mul_le_mul_right _ (show 0 < ((R:ℝ)+1)^d by positivity)
  rw [mul_assoc _ C]
  exact b.trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem optimal_axes (h : isolates g x B) (hr : 0 < R)
    (hb : (R:ℤ)*(size x + d) ≤ B) (hg : bounded g H) (hp : 0 < H)
    (hd : 0 < d) {C : ℝ} (hc : 0 < C) (he : (H:ℝ)^k ≤ C*((R:ℝ)+1)^d)
    (e : Equiv.Perm (Idx k)) (i : Fin k) :
    let L := C * (2*(k:ℝ)*d+1)^k * ((d:ℝ)*k+1)^(k-1)
    (H:ℝ) ≤ L * (1+singular (deleted g x e) i) ∧
    (2*L ≤ H → (H:ℝ) ≤ 2*L*singular (deleted g x e) i) := by
  intro L
  obtain ⟨a,b⟩ := spectral_packing h hr hb hg hp hd e i
  have hmul := mul_le_mul_of_nonneg_left b (show 0 ≤ (2*(k:ℝ)*d+1)^k by positivity)
  have aux : (H:ℝ) ≤ L * (1+singular (deleted g x e) i) := by
    apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ)^(k-1) by positivity)
    have := i.isLt
    rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    refine (he.trans (mul_le_mul_of_nonneg_left (a.trans hmul) hc.le)).trans_eq ?_
    unfold L
    rw [mul_pow _ (H:ℝ)]
    ring
  exact ⟨aux,fun p => by linarith⟩

end Graviterra.Isolation.Axis

module
public import TetraStereo.Residual
import Mathlib.Tactic.Ring
@[expose] public section
/-! Graviterra · Direct passage from integer combinations to the two-slot checker. -/
namespace Graviterra.Simple

/-- d y = n v + ∑ sᵢ(q-p eᵢ), with all coefficients nonnegative. -/
def Span (p : ℕ) (q v y : V) (n d : ℕ) (s : V) :=
   add (mul d y) (mul p s) = add (mul n v) (mul (wt s) q)

def Spread (s : V) :=
  s.a < wt s ∧ s.b < wt s ∧ s.c < wt s ∧ s.d < wt s

/-- Extremality against the four anchors and the first descent step on mixtures. -/
structure Contacts (p : ℕ) (a q : V) (f : ℕ → V) : Prop where
  index : 0 < p
  large : p < wt q
  fixed : Known f (seeds p a q)
  bounded : ∀ k, free p a q k → slot p k a q (f k)
  extreme : ∀ k, free p a q k → ∀ d, 0 < d → ∀ s,
    ¬ Span p q (diff q (f k)) (diff q (f k)) 0 d s
  descent : ∀ k, free p a q k → ∀ y, on p a y → ∀ n d, 0 < d → ∀ s,
    Span p q (diff q (f k)) y n d s → (Spread s ∨ (0 < n ∧ 0 < wt s)) →
    below q y ∧ below (f (code p a (diff y q))) (diff y q)

private theorem component (p m s u v y q A B n d : ℕ)
    (e : s + (d*m*y+B*q) = n*m*v + A*q)
    (w : u + p*B = p*A) :
    p*m*d*y+p*s = p*m*n*v+u*q := by
  apply Nat.add_right_cancel (m := p*B*q)
  calc
    _ = p*(s + (d*m*y+B*q)) := by ring
    _ = p*(n*m*v+A*q) := by rw [e]
    _ = p*m*n*v + (p*A)*q := by ring
    _ = _ := by rw [←w]; ring

set_option maxHeartbeats 1000000
theorem expansion {p : ℕ} {q v y : V} {n d : ℕ}
    (hp : p < wt q)
    (ok : below (add (mul (d*(wt q-p)) y) (mul (n*wt v) q))
      (add (mul (n*(wt q-p)) v) (mul (d*wt y) q))) :
    Span p q v y (p*(wt q-p)*n) (p*(wt q-p)*d)
      (diff (add (mul (n*(wt q-p)) v) (mul (d*wt y) q))
      (add (mul (d*(wt q-p)) y) (mul (n*wt v) q))) := by
  let m := wt q-p
  let L := add (mul (d*m) y) (mul (n*wt v) q)
  let R := add (mul (n*m) v) (mul (d*wt y) q)
  let s := diff R L
  have t : add s L = R := by
    change below L R at ok
    change add (diff R L) L = R
    simp only [below,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [add,diff,Nat.sub_add_cancel ok.1.1.1,Nat.sub_add_cancel ok.1.1.2,
      Nat.sub_add_cancel ok.1.2,Nat.sub_add_cancel ok.2]
  have w : wt s + p*(n*wt v) = p*(d*wt y) := by
    have w := congrArg wt t
    have weight (a b : V) : wt (add a b) = wt a + wt b := by simp [wt,add];ring
    have scale (a : ℕ) (b : V) : wt (mul a b) = a * wt b := by simp [wt,mul];ring
    rw [weight] at w
    have eq : wt q = m+p := by unfold m;omega
    dsimp only [L,R] at w
    rw [weight,scale,scale,weight,scale,scale,eq] at w
    have aux : wt s + p*(n*wt v) + (n*wt v*m + d*wt y*m)
        = p*(d*wt y) + (n*wt v*m + d*wt y*m) := by
      calc
        _ = wt s + (d*m*wt y + n*wt v*(m+p)) := by ring
        _ = _ := by rw [w];ring
    exact Nat.add_right_cancel aux
  change add (mul (p*m*d) y) (mul p s) = add (mul (p*m*n) v) (mul (wt s) q)
  simp only [add,mul,V.mk.injEq]
  exact ⟨component _ _ _ _ _ _ _ _ _ _ _ (congrArg V.a t) w,
    component _ _ _ _ _ _ _ _ _ _ _ (congrArg V.b t) w,
    component _ _ _ _ _ _ _ _ _ _ _ (congrArg V.c t) w,
    component _ _ _ _ _ _ _ _ _ _ _ (congrArg V.d t) w⟩

private theorem positive_diff {L R : V} (h : below L R) (ne : (!(L == R)) = true) :
    0 < wt (diff R L) := by
  have e : L ≠ R := by simpa using ne
  cases L; cases R
  simp [below] at h
  simp [V.mk.injEq] at e
  simp only [wt,diff]
  omega

theorem valid {p : ℕ} {a q : V} {f : ℕ → V} (h : Contacts p a q f) :
    Frame p a q f := by
  have pos := Nat.mul_pos h.index (Nat.sub_pos_of_lt h.large)
  refine ⟨h.index,h.fixed,h.bounded,?_,?_⟩
  · intro k hk
    unfold outside
    by_contra no
    simp at no
    have ex := @expansion p q (diff q (f k)) (diff q (f k)) 0 1 h.large
    simp only [Nat.zero_mul,Nat.one_mul,Nat.mul_zero,Nat.mul_one] at ex
    apply h.extreme k hk _ pos
    apply ex
    simpa [add,mul] using no
  intro k hk y hy n d ok
  unfold mixed at ok
  dsimp only at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hd,ineq⟩,nontrivial⟩ := ok
  refine h.descent k hk _ hy _ _ (Nat.mul_pos pos hd) _ (expansion h.large ineq) ?_
  split at nontrivial
  · left
    simp only [Bool.and_eq_true,decide_eq_true_eq] at nontrivial
    exact ⟨nontrivial.1.1.1,nontrivial.1.1.2,nontrivial.1.2,nontrivial.2⟩
  · rename_i hn
    exact Or.inr ⟨Nat.mul_pos pos (Nat.pos_of_ne_zero hn),positive_diff ineq nontrivial⟩

theorem contacts_exclusion : ∀ i ∈ residual, ∀ f,
    ¬ Contacts (i/1000000000000000000000000) (atIndex (i/1000000000000)) (atIndex i) f :=
  fun i hi f h => residual_exclusion i hi f (valid h)

end Graviterra.Simple

module
public import TetraStereo.Coins
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Graviterra · Retaining both fixed points in the mixed-edge argument
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I]


variable {G : Graph I} {L w : I → I → ℝ} {d x : I → ℝ} {i j : I}

/- The original Graph reduction selected a cheap branch.  Here we retain
both fixed points and their exact probabilities for every coordinate. -/
private theorem ration_one {a b c d l k x y u v p r Q : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (hdet : a*d = b*c+1)
    (hl : l*a = b) (hk : k*d = c) (hu : 1 ≤ u*a) (hv : 1 ≤ v*d)
    (hx : u+l*y ≤ x) (hy : v+k*x ≤ y) (hp : p = b+d-1) (hr : 0 ≤ r)
    (hq : Q ≤ p+r) :
    1+y-v-k*x ≤ x ∧ p*Q*(1+y-v-k*x) ≤ (p+r)*(x-(1+x-u-l*y)) := by
  have inv : x = a*d*(x-l*y) + b*d*(y-k*x) := by
    linear_combination -x*hdet + (b*x)*hk + (d*y)*hl
  have hp' : 1 ≤ p := by linarith
  have hp0 := zero_le_one.trans hp'
  have had : 1 ≤ a*d := one_le_mul_of_one_le_of_one_le ha hd
  have hbd : p ≤ b*d := by
    linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]
  have ud := mul_le_mul_of_nonneg_right hu (zero_le_one.trans hd)
  have vb := mul_le_mul_of_nonneg_right hv (zero_le_one.trans hb)
  have ex := mul_le_mul_of_nonneg_right had (show 0 ≤ x-l*y-u by linarith)
  have ey := mul_le_mul_of_nonneg_right hbd (show 0 ≤ y-k*x-v by linarith)
  have lower : (1+x-u-l*y) + p*(1+y-v-k*x) ≤ x := by linarith
  have fy : 0 ≤ 1+y-v-k*x := by linarith
  constructor
  · linarith [le_mul_of_one_le_left fy hp']
  · calc
      _ = Q * (p*(1+y-v-k*x)) := by ring
      _ ≤ (p+r) * (p*(1+y-v-k*x)) :=
        mul_le_mul_of_nonneg_right hq (mul_nonneg hp0 fy)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hp0 hr)

private theorem prices {a : ℕ} {l k x y u v A B : ℝ} (h : PairCoin a l k u v A B)
    (hl : 0 < l) (hk : 0 < k) (hx : u+l*y ≤ x) (hy : v+k*x ≤ y) :
    ∃ p r : ℝ, 0 < a ∧ 0 < p ∧ 0 < r ∧ A = p/(p+r) ∧ B = r/(p+r) ∧
      (1+y-v-k*x ≤ x ∧ p*a*(1+y-v-k*x) ≤ (p+r)*(x-(1+x-u-l*y))) ∧
      (1+x-u-l*y ≤ y ∧ r*a*(1+x-u-l*y) ≤ (r+p)*(y-(1+y-v-k*x))) := by
  obtain ⟨s,el,ek,hu,hv,wa,wb⟩ := h
  have ha : 1 ≤ (s.a:ℝ) := by exact_mod_cast (show 1 ≤ s.a from s.ha)
  have hd : 1 ≤ (s.d:ℝ) := by exact_mod_cast (show 1 ≤ s.d from s.hd)
  have hb : 1 ≤ (s.b:ℝ) := by
    have pos : 0 < (s.b:ℝ) := by rw [← el]; exact mul_pos hl (zero_lt_one.trans_le ha)
    have hn : 0 < s.b := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ s.b from hn)
  have hc : 1 ≤ (s.c:ℝ) := by
    have pos : 0 < (s.c:ℝ) := by rw [← ek]; exact mul_pos hk (zero_lt_one.trans_le hd)
    have hn : 0 < s.c := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ s.c from hn)
  let p : ℝ := (s.b:ℝ)+s.d-1
  let r : ℝ := (s.c:ℝ)+s.a-1
  have hp : 0 < p := by unfold p; linarith
  have hr : 0 < r := by unfold r; linarith
  have det : (s.a:ℝ)*s.d = (s.b:ℝ)*s.c+1 := by exact_mod_cast s.det
  have hq : (a:ℝ) ≤ p+r := by
    have out := s.outside
    simp only [budget, one_mul] at out
    have z : (a:ℝ)+2 ≤ s.a+(s.b:ℝ)+(s.c+(s.d:ℝ)) := by
      exact_mod_cast (show a+2 ≤ s.a+s.b+(s.c+s.d) by omega)
    unfold p r
    linarith
  have aq : 0 < a := by
    have e := s.left
    simp only [budget,one_mul] at e
    have b : 1 ≤ s.b := by exact_mod_cast hb
    have := s.ha
    omega
  refine ⟨p,r,aq,hp,hr,wa,wb,?_,?_⟩
  · exact ration_one ha hb hd det el ek hu hv hx hy rfl hr.le hq
  · exact ration_one hd hc ha (by linarith) ek el hv hu hy hx rfl hp.le (by linarith)

theorem both (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (cw : Coins G L d w) (hm : Mixed L i j) (hs : ∀ u v, Mixed L u v → x i ≤ x u) :
    ∃ y z, 0 < G.q i j ∧ 0 ≤ y ∧ 0 ≤ z ∧
      supply (reset d i j) (turn L i j (G.q i j)) y = y ∧
      supply (reset d j i) (turn L j i (G.q j i)) z = z ∧
      0 ≤ w i j ∧ 0 ≤ w j i ∧ w i j + w j i = 1 ∧
      ∀ k, w i j * y k + w j i * z k ≤ x k := by
  have e : i ≠ j := by
    intro eq
    subst j
    exact hm.1.ne' (h.form.1 i)
  have rev : Mixed L j i := ⟨hm.2,hm.1⟩
  have small := hs _ _ rev
  obtain ⟨p,r,qpos,hp,hr,wa,wb,⟨bj,cp⟩,⟨bi,cr⟩⟩ :=
    prices ((cw i j).1 hm) hm.1 hm.2 (h.row hx he i j) (h.row hx he j i)
  rw [← ext_eq he j i] at bj cp cr
  rw [← ext_eq he i j] at bi cr cp
  rw [G.symm i j] at cr
  let P := fun y z : I → ℝ => (∀ k, x k < x i → y k ≤ x k ∧ z k ≤ x k) ∧
    y j ≤ ext L x j i ∧ z i ≤ ext L x i j
  have cl : IsClosed {w : (I → ℝ) × (I → ℝ) | P w.1 w.2} := by
    unfold P
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun k => isClosed_iInter fun _ => ?_) ?_
    · exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
    · exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
  have start : P 0 0 := by
    have nn (u v : I) : 0 ≤ ext L x u v := add_nonneg zero_le_one
      (sum_nonneg fun k _ => mul_nonneg (h.form.2 u k).cell.nn (hx k))
    exact ⟨fun k _ => ⟨hx k,hx k⟩,nn _ _,nn _ _⟩
  suffices (∃ y z, 0 ≤ y ∧ 0 ≤ z ∧
      supply (reset d i j) (turn L i j (G.q i j)) y = y ∧
      supply (reset d j i) (turn L j i (G.q j i)) z = z ∧ P y z ∧
      ∀ k, p * y k + r * z k ≤ (p+r) * x k) by
    obtain ⟨y,z,ny,nz,ey,ez,_,bound⟩ := this
    have pos := add_pos hp hr
    rw [wa,wb]
    refine ⟨y,z,qpos,ny,nz,ey,ez,(div_pos hp pos).le,(div_pos hr pos).le,?_,?_⟩
    · rw [←add_div,div_self pos.ne']
    intro k
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_le_iff₀' pos]
    exact bound k
  apply supply_fixed (fun u v => ((turned h.form e).2 u v).cell)
    (fun u v => ((turned h.form e.symm).2 u v).cell)
    (reset_pos h i j) (reset_pos h j i) hp hr hx P cl start
  intro y z _ _ hP hb
  have sy (k) (hk : x k < x i) := (hP.1 k hk).1
  have sz (k) (hk : x k < x i) := (hP.1 k hk).2
  have ay := ext_turn (L := L) (d := d) e (G.q i j) y
  have az := ext_turn (L := L) (d := d) e.symm (G.q j i) z
  have ey := early_ext h hx he rev bj (min_eq_right small).symm sy
  have ez := early_ext h hx he hm bi (min_eq_left small).symm sz
  constructor
  · refine ⟨?_,ay.2.trans_le ey,az.2.trans_le ez⟩
    intro k hk
    have ki : k ≠ i := fun t => hk.ne (congrArg x t)
    have kj : k ≠ j := fun t => (hk.trans_le small).ne (congrArg x t)
    rw [untouched k ki kj, untouched k kj ki]
    exact ⟨early_step h hx he hs sy k hk,early_step h hx he hs sz k hk⟩
  · intro k
    by_cases ki : k = i
    · subst k
      rw [ay.1,az.2]
      have yi := early_ext h hx he hm bi (min_eq_left small).symm sy
      have w := mul_le_mul_of_nonneg_left hP.2.1 (mul_nonneg hp.le (Nat.cast_nonneg (G.q i j)))
      linarith [mul_le_mul_of_nonneg_left yi hp.le, mul_le_mul_of_nonneg_left ez hr.le]
    by_cases kj : k = j
    · subst k
      rw [ay.2,az.1]
      have zj := early_ext h hx he rev bj (min_eq_right small).symm sz
      have w := mul_le_mul_of_nonneg_left hP.2.2 (mul_nonneg hr.le (Nat.cast_nonneg (G.q j i)))
      linarith [mul_le_mul_of_nonneg_left ey hp.le, mul_le_mul_of_nonneg_left zj hr.le]
    rw [untouched k ki kj, untouched k kj ki]
    exact average h he hb k


#print axioms both

end Graviterra.Delay.Prefix

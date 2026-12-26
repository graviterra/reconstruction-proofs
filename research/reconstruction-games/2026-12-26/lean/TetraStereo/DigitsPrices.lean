module
public import TetraStereo.DigitsRay
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]

open Depth

variable {I J : Type} [Fintype I] [Fintype J] {t n : ℕ}
variable {P N : J → Set I} {p : List ℕ}

omit [Fintype I] in
theorem admits (hn : 0 < n) {T : ℕ} (h : Budget P N n T) (ht : T < n^t) :
    ∃ z : Pack J t, z.1 = n ∧ succeeds P N z ∧ cost z ≤ T := by
  obtain ⟨x,hx,win⟩ := h
  have e (j : J) := encode hn (x j) ((single_le_sum (f:=x) (fun _ _ => Nat.zero_le _)
    (mem_univ j)).trans_lt (hx.trans_lt ht))
  choose d hd hu using e
  let z : Pack J t := (n,d)
  have hz : value z = x := funext hu
  refine ⟨z,rfl,⟨⟨hn,hd⟩,?_⟩,?_⟩
  · rw [hz];exact fun i => win i trivial
  · rw [cost,hz];exact hx

omit [Fintype I] in
theorem feasible {z : Pack J t} (h : succeeds P N z) : Budget P N z.1 (cost z) :=
  ⟨value z,le_rfl,fun i _ => h.2 i⟩

omit [Fintype I] in
theorem best_iff (hn : 0 < n) (hb : ∃ T, Budget P N n T ∧ T < n^t) :
    (∃ z : Pack J t, z.1=n ∧ best P N z) ∧
      ∀ z : Pack J t, z.1=n → best P N z → ∀ T, Budget P N n T ↔ cost z ≤ T := by
  obtain ⟨L,h,hL⟩ := hb
  have h0 : ∃ T, Budget P N n T := ⟨L,h⟩
  obtain ⟨z,hz,win,le⟩ := admits hn (Nat.find_spec h0) ((Nat.find_min' h0 h).trans_lt hL)
  constructor
  · refine ⟨z,hz,win,?_⟩
    rintro ⟨y,⟨_,_,e⟩,hlt,hy⟩
    have hm := feasible hy
    rw [←e,hz] at hm
    exact hlt.not_ge (le.trans (Nat.find_min' h0 hm))
  intro w ew hw T
  constructor
  · intro hT
    by_contra! f
    exact hw.2 ⟨z,⟨hw.1.1,win.1,ew.trans hz.symm⟩,le.trans_lt
      ((Nat.find_min' h0 hT).trans_lt f),win⟩
  intro he
  rw [←ew]
  exact ⟨value w,he,fun i _ => hw.1.2 i⟩

theorem window [Nonempty I] (h : Profile P N univ p) (dis : ∀ j, Disjoint (P j) (N j)) :
    ∀ᶠ n in (atTop : Filter ℕ), ∃ T, Budget P N n T ∧ T < n^(p.length-1+1) := by
  let c := (Fintype.card I+1)^p.length
  let d := p.length-1
  filter_upwards [eventually_gt_atTop (c*2^d),eventually_gt_atTop 0] with n hn hp
  refine ⟨_,(exponent h dis n).2,?_⟩
  calc
    _ ≤ c*(2*n)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ = c*2^d*n^d := by rw [mul_pow,mul_assoc]
    _ < n*n^d := Nat.mul_lt_mul_of_pos_right hn (by positivity)
    _ = _ := (pow_succ' n d).symm

end Graviterra.Capped.Digits

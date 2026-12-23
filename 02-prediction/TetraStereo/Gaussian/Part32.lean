module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Order.Monotone
public import TetraStereo.Gaussian.Part01
public import TetraStereo.Gaussian.Part04
public import TetraStereo.Gaussian.Part05
public import TetraStereo.Gaussian.Part06
public import TetraStereo.Gaussian.Part19
public import TetraStereo.Gaussian.Part31

@[expose] public section

section RealDegreeSharp

/-!
# Graviterra — sharp interpolation and the identifiability criterion

Two profiles attain the upper and lower envelopes simultaneously on
any chosen unit cell. Integer observations identify the whole real
profile exactly when no two adjacent finite degrees both have mass.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration

variable (p : DegreeLaw) (k : ℕ)

theorem merge_width {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    chord p k t - merged p k (knot k+t) = width p k t := by
  have a : hinge (knot k+t) (knot k) = t := by
    rw [hinge,add_sub_cancel_left,max_eq_left ht.1]
  have b : hinge (knot k+t) (knot k+1) = 0 :=
    max_eq_right (sub_nonpos.mpr (add_le_add le_rfl ht.2))
  rw [merge_formula,polygon_chord p k ht,a,b,add_sub_cancel_left,width]
  rcases le_total (t*p.mass k) ((1-t)*p.mass (k+1)) with le|le
  · have z : (p.mass k+p.mass (k+1))*t - p.mass (k+1) ≤ 0 := by linarith only [le]
    rw [min_eq_left le,max_eq_right z]
    ring
  have z : 0 ≤ (p.mass k+p.mass (k+1))*t - p.mass (k+1) := by linarith only [le]
  rw [min_eq_right le,max_eq_left z]
  ring

theorem sharp :
    ∃ lo hi : ℝ → ℝ, Fits p lo ∧ Fits p hi ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        hi (knot k+t) = chord p k t ∧
        lo (knot k+t) = chord p k t - width p k t ∧
        ∀ f, Fits p f → f (knot k+t) ∈ Icc (lo (knot k+t)) (hi (knot k+t)) := by
  refine ⟨merged p k,polygon p,merged_fits p k,polygon_fits p,?_⟩
  intro t ht
  have a := polygon_chord p k ht
  have b := merge_width p k ht
  refine ⟨a,by linarith only [b],?_⟩
  intro f h
  have c := h.lower (k := k) ht
  exact ⟨by linarith only [b,c],(h.upper ht).trans_eq a.symm⟩

theorem cell {x : ℝ} (hx : 1 ≤ x) : ∃ (i : ℕ) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧ x = knot i+t := by
  let i := ⌊x-1⌋₊
  have a : (i:ℝ) ≤ x-1 := Nat.floor_le (sub_nonneg.mpr hx)
  have b : x-1 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨i,x-knot i,?_,(add_sub_cancel _ _).symm⟩
  unfold knot
  exact ⟨by linarith only [a],by linarith only [b]⟩

theorem identifies :
    (∃! f, Fits p f) ↔ ∀ k, p.mass k = 0 ∨ p.mass (k+1) = 0 := by
  constructor
  · intro unique i
    by_cases a : p.mass i = 0
    · exact Or.inl a
    right
    by_contra b
    have e := unique.unique (merged_fits p i) (polygon_fits p)
    have ht : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    have q := merge_width p i ht
    rw [e,polygon_chord p i ht,sub_self] at q
    have pos : 0 < width p i (1/2) := lt_min
      (mul_pos (by norm_num) ((p.finite_nonneg i).lt_of_ne (Ne.symm a)))
      (mul_pos (by norm_num) ((p.finite_nonneg (i+1)).lt_of_ne (Ne.symm b)))
    exact pos.ne q
  intro isolated
  refine ⟨polygon p,polygon_fits p,?_⟩
  intro f h
  funext x
  rcases le_total x 1 with a|a
  · exact (h.profile.vanish _ a).trans ((polygon_fits p).profile.vanish _ a).symm
  obtain ⟨i,t,ht,rfl⟩ := cell a
  have b := h.lower (k := i) ht
  have w : width p i t ≤ 0 := by
    rcases isolated i with z|z
    · exact (min_le_left _ _).trans_eq (by rw [z,mul_zero])
    exact (min_le_right _ _).trans_eq (by rw [z,mul_zero])
  rw [polygon_chord p i ht]
  exact le_antisymm (h.upper ht) (sub_nonpos.mp (b.trans w))

#print axioms merge_width
#print axioms sharp
#print axioms identifies

end Graviterra.RealDegree
end

end RealDegreeSharp

section RealDegreeInitial

/-!
# Graviterra — exact limits on the initial zero interval

If degree m = k+1 is the first atom of the sampled law, write a for
its mass and b for the next mass. Every compatible profile has a last
zero between m and m + b/(a+b). Both endpoints occur.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration

structure First (p : DegreeLaw) (k : ℕ) : Prop where
  prior : ∀ i < k, p.mass i = 0
  positive : 0 < p.mass k

variable {p : DegreeLaw} {k : ℕ} {f : ℝ → ℝ} (w : First p k)
include w

theorem First.zero : p.transform k = 0 := by
  unfold DegreeLaw.transform
  apply Finset.sum_eq_zero
  intro i hi
  rw [w.prior i (Finset.mem_range.mp hi),mul_zero]

theorem First.cdf : p.cdf k = p.mass k := by
  rw [DegreeLaw.cdf,Finset.sum_range_succ,
    Finset.sum_eq_zero (fun i hi => w.prior i (Finset.mem_range.mp hi)),zero_add]

theorem First.at_next (h : Fits p f) : f (knot (k+1)) = p.mass k := by
  have e := DegreeLaw.step p k
  rw [w.zero,sub_zero,w.cdf] at e
  exact (h.sample _).trans e

theorem First.limit (h : Fits p f) {x : ℝ} (z : f x = 0) :
    x ≤ knot k + share p k := by
  have le : x ≤ knot (k+1) := by
    by_contra! lt
    have e := h.profile.mono lt.le
    rw [z,w.at_next h] at e
    exact w.positive.not_ge e
  have e := h.profile.after (knot (k+1)) x le
  rw [h.following,w.cdf,w.at_next h,z,knot_succ] at e
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg w.positive (p.finite_nonneg (k+1)))
  linarith only [e,share_mass p k]

theorem First.range (h : Fits p f) :
    ∃ x ∈ Icc (knot k) (knot k + share p k), IsGreatest {u | f u = 0} x := by
  have z : f (knot k) = 0 := (h.sample _).trans w.zero
  have cl : IsClosed {u | f u = 0} := isClosed_eq h.profile.continuous continuous_const
  have m := cl.isGreatest_csSup ⟨_,z⟩ ⟨knot k + share p k,fun _ hz => w.limit h hz⟩
  exact ⟨_,⟨m.2 z,w.limit h m.1⟩,m⟩

theorem First.earliest : IsGreatest {u | polygon p u = 0} (knot k) := by
  refine ⟨((polygon_fits p).sample k).trans w.zero,?_⟩
  intro x z
  change polygon p x = 0 at z
  by_contra! lt
  let t := min 1 (x-knot k)
  have pos : 0 < t := lt_min zero_lt_one (sub_pos.mpr lt)
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨pos.le,min_le_left _ _⟩
  have le : knot k + t ≤ x := by
    rw [add_comm]
    exact le_sub_iff_add_le.mp (min_le_right _ _)
  have e := (polygon_fits p).profile.mono le
  rw [z,polygon_chord p k ht,chord,w.zero,w.cdf,zero_add] at e
  exact (mul_pos pos w.positive).not_ge e

theorem First.latest :
    IsGreatest {u | merged p k u = 0} (knot k + share p k) := by
  refine ⟨?_,fun _ z => w.limit (merged_fits p k) z⟩
  have a : hinge (knot k+share p k) (knot k) = share p k := by
    rw [hinge,add_sub_cancel_left,max_eq_left (share_unit p k).1]
  have b : hinge (knot k+share p k) (knot k+1) = 0 :=
    max_eq_right (sub_nonpos.mpr (add_le_add le_rfl (share_unit p k).2))
  change merged p k _ = 0
  rw [merge_formula,polygon_chord p k (share_unit p k),chord,w.zero,w.cdf,a,b,
    add_sub_cancel_left,share_mass,sub_self,max_self]
  ring

theorem First.endpoints :
    let Z := {x | ∃ f, Fits p f ∧ IsGreatest {u | f u = 0} x}
    IsLeast Z (knot k) ∧ IsGreatest Z (knot k + share p k) := by
  refine ⟨⟨⟨_,polygon_fits p,w.earliest⟩,?_⟩,⟨⟨_,merged_fits p k,w.latest⟩,?_⟩⟩
  · rintro x ⟨f,h,m⟩
    exact m.2 ((h.sample k).trans w.zero)
  rintro x ⟨f,h,m⟩
  exact w.limit h m.1

#print axioms First.limit
#print axioms First.range
#print axioms First.earliest
#print axioms First.latest
#print axioms First.endpoints

end Graviterra.RealDegree
end

end RealDegreeInitial

section RealDegreeOnset

/-!
# Graviterra — every intermediate onset is possible

Start with the profile delaying the first positive value as much as
possible. Take its maximum with a line through the next integer sample
and a chosen earlier zero. The slope is no larger than the following
unit secant, so the line never raises an integer sample.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration

variable {p : DegreeLaw} {k : ℕ} {f : ℝ → ℝ}

theorem Profile.nonnegative (h : Profile f) (x : ℝ) : 0 ≤ f x := by
  rcases le_total x 1 with e|e
  · exact (h.vanish _ e).ge
  exact (h.vanish _ le_rfl).symm.trans_le (h.mono e)

theorem Profile.extend (h : Profile f) {a x : ℝ} (le : a+1 ≤ x) :
    (f (a+1)-f a) * (x-a) ≤ f x - f a := by
  have u := h.before (a+1) x le
  rw [add_sub_cancel_right] at u
  linarith only [u]

theorem Profile.raise (h : Profile f) {c z : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hz : 1 ≤ z) :
    Profile (fun x => max (f x) (c*(x-z))) := by
  have lin : ConvexOn ℝ univ (fun x => c*(x-z)) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    linarith only [congrArg (fun t : ℝ => t * (c*z)) hab]
  refine ⟨h.convex.sup lin,?_,?_,?_⟩
  · intro x y e
    exact max_le_max (h.mono e) (mul_le_mul_of_nonneg_left (sub_le_sub_right e z) hc.1)
  · intro x y e
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith only [h.bound x y e,le_max_left (f x) (c*(x-z))]
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr e) hc.2,le_max_right (f x) (c*(x-z))]
  intro x e
  rw [h.vanish x e,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.1 (sub_nonpos.mpr (e.trans hz)))]

theorem pair_bound (p : DegreeLaw) (k : ℕ) : p.mass k + p.mass (k+1) ≤ 1 := by
  have h := p.total.summable.sum_le_tsum {k,k+1} (fun i _ => p.finite_nonneg i)
  rw [Finset.sum_pair (Nat.lt_succ_self k).ne,p.total.tsum_eq] at h
  exact h.trans (sub_le_self _ p.infinity_nonneg)

variable (w : First p k)
include w

theorem First.through {z : ℝ} (hz : z ∈ Icc (knot k) (knot k + share p k)) :
    ∃ f, Fits p f ∧ IsGreatest {x | f x = 0} z := by
  let g := merged p k
  have h : Fits p g := merged_fits p k
  have pos := add_pos_of_pos_of_nonneg w.positive (p.finite_nonneg (k+1))
  have a : p.mass k ≤ (p.mass k + p.mass (k+1)) * (knot (k+1)-z) := by
    rw [knot_succ]
    linarith only [mul_le_mul_of_nonneg_left hz.2 pos.le,share_mass p k]
  have den : 0 < knot (k+1)-z := by
    by_contra! le
    exact w.positive.not_ge
      (a.trans (mul_nonpos_of_nonneg_of_nonpos pos.le le))
  let c := p.mass k / (knot (k+1)-z)
  have cp : 0 < c := div_pos w.positive den
  have cs : c ≤ p.mass k + p.mass (k+1) := (div_le_iff₀ den).mpr a
  have cross : c*(knot (k+1)-z) = g (knot (k+1)) :=
    (div_mul_cancel₀ _ den.ne').trans (w.at_next h).symm
  have fit (i : ℕ) : c*(knot i-z) ≤ g (knot i) := by
    rcases le_or_gt i k with le|lt
    · exact (mul_nonpos_of_nonneg_of_nonpos cp.le
        (sub_nonpos.mpr ((knot_mono le).trans hz.1))).trans (h.profile.nonnegative _)
    rcases (show k+1 ≤ i from lt).eq_or_lt with e|e
    · rw [← e]
      exact cross.le
    have le : knot (k+1)+1 ≤ knot i := (knot_succ (k+1)).symm.trans_le (knot_mono e)
    have b := h.profile.extend le
    rw [h.following,w.cdf] at b
    linarith only [cross,b,mul_le_mul_of_nonneg_right cs (sub_nonneg.mpr (knot_mono lt))]
  have zg : g z = 0 :=
    le_antisymm ((h.profile.mono hz.2).trans_eq w.latest.1) (h.profile.nonnegative z)
  refine ⟨fun x => max (g x) (c*(x-z)),⟨h.profile.raise
    ⟨cp.le,cs.trans (pair_bound _ _)⟩ ((knot_one _).trans hz.1),?_⟩,?_,?_⟩
  · intro i
    exact (max_eq_left (fit i)).trans (h.sample _)
  · change max (g z) (c*(z-z)) = 0
    rw [zg,sub_self,mul_zero,max_self]
  intro x hx
  have b : c*(x-z) ≤ 0 := (le_max_right (g x) (c*(x-z))).trans_eq hx
  exact le_of_not_gt fun e => b.not_gt (mul_pos cp (sub_pos.mpr e))

theorem First.interval :
    {z | ∃ f, Fits p f ∧ IsGreatest {x | f x = 0} z} =
      Icc (knot k) (knot k + share p k) := by
  ext z
  refine ⟨?_,w.through⟩
  rintro ⟨f,h,m⟩
  exact ⟨m.2 ((h.sample k).trans w.zero),w.limit h m.1⟩

#print axioms Profile.raise
#print axioms First.through
#print axioms First.interval

end Graviterra.RealDegree
end

end RealDegreeOnset

section ScalarRealBracket

/-!
# Graviterra — the sharp bracket for the two adjacent masses 1/2 and 1/3

Just the samples at two, three and four suffice to control the onset.
The full integer data give simultaneous bounds at every real length.
-/

noncomputable section
namespace Graviterra.RealDegree.Bracket

def low (q : ℝ) := max (q*(5/6)-2) 0

def high (q : ℝ) := max (q*(1/2)-1) 0 + max (q*(1/3)-1) 0

def grid (n : ℕ) : ℝ := low ((n:ℝ)+1)

variable {f : ℝ → ℝ} {q a : ℝ}

theorem low_eq (h : 3 ≤ q) : low q = q*(5/6)-2 :=
  max_eq_left (by linarith only [h])

theorem high_eq (h : 3 ≤ q) : high q = q*(5/6)-2 := by
  rw [high,max_eq_left (by linarith only [h] : 0 ≤ q*(1/2)-1),
    max_eq_left (by linarith only [h] : 0 ≤ q*(1/3)-1)]
  ring

theorem three (p : Profile f) (two : f 2 = 0) (mid : f 3 = 1/2) (four : f 4 = 4/3)
    (le : q ≤ 3) : low q ≤ f q ∧ f q ≤ high q := by
  have h := p.after 3 q le
  rw [show (3:ℝ)+1=4 by norm_num,mid,four] at h
  refine ⟨max_le (by linarith only [h]) (p.nonnegative q),?_⟩
  rw [high]
  apply le_add_of_le_of_nonneg _ (le_max_right _ _)
  rcases le_total q 2 with b|b
  · exact (p.mono b).trans (two.trans_le (le_max_right _ _))
  have t := p.convex.2 (Set.mem_univ (2:ℝ)) (Set.mem_univ (3:ℝ)) (sub_nonneg.mpr le)
    (sub_nonneg.mpr b) (by ring)
  simp only [smul_eq_mul,two,mid,show (3-q)*2+(q-2)*3=q by ring] at t
  exact le_max_of_le_left (by linarith only [t])

theorem rate (p : Profile f) (two : f 2 = 0) (mid : f 3 = 1/2) (four : f 4 = 4/3)
    (cut : ∀ x, f x = 0 ↔ x*a ≤ 1) : a ∈ Set.Icc (5/12:ℝ) (1/2) := by
  refine ⟨?_,by linarith only [(cut 2).mp two]⟩
  by_contra! ha
  have pos : 0 < a := by
    by_contra! b
    have e := (cut 3).mpr (by linarith only [b])
    linarith only [mid,e]
  have lim : 1/a ≤ (3:ℝ) := by
    rw [div_le_iff₀ pos]
    by_contra! b
    have e := (cut 3).mpr b.le
    linarith only [mid,e]
  have t := (three p two mid four lim).1
  rw [(cut _).mpr (by rw [div_mul_cancel₀ _ pos.ne']),low] at t
  have c : 12/5 < (1:ℝ)/a := (lt_div_iff₀ pos).mpr (by linarith only [ha])
  linarith only [(le_max_left _ _).trans t,c]

theorem tail (p : Profile f) (sample : ∀ n : ℕ, f ((n:ℝ)+1) = grid n) (le : 3 ≤ q) :
    f q = q*(5/6)-2 := by
  let n := ⌊q-1⌋₊
  let m : ℝ := (n:ℝ)+1
  have l : m ≤ q := by
    have b : (n:ℝ) ≤ q-1 := Nat.floor_le (by linarith only [le])
    unfold m
    linarith only [b]
  have h : q ≤ m+1 := by
    have b : q-1 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    unfold m
    linarith only [b]
  have b : 3 ≤ m := by
    have a : (2:ℕ) ≤ n := Nat.le_floor (by push_cast; linarith only [le])
    have c : (2:ℝ) ≤ n := by exact_mod_cast a
    unfold m
    linarith only [c]
  have h₀ : f m = m*(5/6)-2 := (sample n).trans (low_eq b)
  have h₁ : f (m+1) = (m+1)*(5/6)-2 := by
    simpa only [Nat.cast_succ,m] using (sample (n+1)).trans (low_eq (by
      rw [Nat.cast_succ]; unfold m at b; linarith only [b]))
  have h₂ : f (m+1+1) = (m+1+1)*(5/6)-2 := by
    simpa only [Nat.cast_succ,m] using (sample (n+1+1)).trans (low_eq (by
      rw [Nat.cast_succ,Nat.cast_succ]; unfold m at b; linarith only [b]))
  have t := p.convex.2 (Set.mem_univ m) (Set.mem_univ (m+1))
    (sub_nonneg.mpr h) (sub_nonneg.mpr l) (by ring)
  simp only [smul_eq_mul,show (m+1-q)*m+(q-m)*(m+1)=q by ring,h₀,h₁] at t
  have r := p.after (m+1) q h
  rw [h₁,h₂] at r
  linarith only [r,t]

theorem forced (p : Profile f) (sample : ∀ n : ℕ, f ((n:ℝ)+1) = grid n)
    (cut : ∀ x, f x = 0 ↔ x*a ≤ 1) :
    a ∈ Set.Icc (5/12:ℝ) (1/2) ∧ ∀ x, low x ≤ f x ∧ f x ≤ high x := by
  have h₂ := sample 1
  have h₃ := sample 2
  have h₄ := sample 3
  norm_num [grid,low] at h₂ h₃ h₄
  refine ⟨rate p h₂ h₃ h₄ cut,fun x => ?_⟩
  rcases le_total x 3 with h|h
  · exact three p h₂ h₃ h₄ h
  rw [low_eq h,high_eq h,tail p sample h]
  exact ⟨le_rfl,le_rfl⟩

theorem widest (x : ℝ) :
    high x - low x ≤ 1/5 ∧ (high x - low x = 1/5 ↔ x = 12/5) := by
  rcases le_total 3 x with h|h
  · rw [high_eq h,low_eq h]
    constructor
    · linarith only
    constructor <;> intro e <;> linarith only [e,h]
  rw [high,max_eq_right (by linarith only [h] : x*(1/3)-1 ≤ 0),add_zero,low]
  rcases le_total x 2 with l|l
  · rw [max_eq_right (by linarith only [l] : x*(1/2)-1 ≤ 0),
      max_eq_right (by linarith only [l] : x*(5/6)-2 ≤ 0)]
    constructor
    · linarith only
    constructor <;> intro e <;> linarith only [e,l]
  rw [max_eq_left (by linarith only [l] : 0 ≤ x*(1/2)-1)]
  rcases le_total x (12/5) with b|b
  · rw [max_eq_right (by linarith only [b] : x*(5/6)-2 ≤ 0)]
    constructor
    · linarith only [b]
    constructor <;> intro e <;> linarith only [e]
  rw [max_eq_left (by linarith only [b] : 0 ≤ x*(5/6)-2)]
  constructor
  · linarith only [b]
  constructor <;> intro e <;> linarith only [e]

#print axioms forced
#print axioms widest
#print axioms low_eq
#print axioms high_eq
#print axioms three
#print axioms rate
#print axioms tail

end Graviterra.RealDegree.Bracket
end

end ScalarRealBracket

section ProbabilityMaskBand

/-!
# Graviterra — a single family fills the entire sharp observation band

The parameter is the larger visible share. Increasing it moves the first
degree to the left. Every integer sample stays fixed, while at every
real length all values between the pointwise extremes occur.
-/

noncomputable section
namespace Graviterra.RealDegree.Bracket
open Set
variable {a q y : ℝ}

def rangeA := Icc (5/12:ℝ) (1/2)

def family (a q : ℝ) := max (q*a-1) 0 + max (q*(5/6-a)-1) 0

theorem left : family (5/12) = low := by
  funext q
  rw [family,show (5:ℝ)/6-5/12=5/12 by norm_num,low]
  rcases le_total (q*(5/12)-1) 0 with h|h
  · rw [max_eq_right h,max_eq_right (by linarith only [h] : q*(5/6)-2 ≤ 0),add_zero]
  rw [max_eq_left h,max_eq_left (by linarith only [h] : 0 ≤ q*(5/6)-2)]
  ring

theorem right : family (1/2) = high := by
  funext q
  rw [family,show (5:ℝ)/6-1/2 = 1/3 by norm_num,high]

theorem early (h : a ∈ rangeA) (le : q ≤ 2) : family a q = 0 := by
  have x := mul_le_mul_of_nonneg_right le (show 0 ≤ a by linarith only [h.1])
  have y' := mul_le_mul_of_nonneg_right le (show 0 ≤ 5/6-a by linarith only [h.2])
  rw [family,max_eq_right (by linarith only [h.2,x] : q*a-1 ≤ 0),
    max_eq_right (by linarith only [h.1,y'] : q*(5/6-a)-1 ≤ 0),add_zero]

theorem late (h : a ∈ rangeA) (le : 3 ≤ q) : family a q = low q := by
  have x := mul_le_mul_of_nonneg_right le (show 0 ≤ a by linarith only [h.1])
  have y' := mul_le_mul_of_nonneg_right le (show 0 ≤ 5/6-a by linarith only [h.2])
  rw [family,max_eq_left (by linarith only [h.1,x] : 0 ≤ q*a-1),
    max_eq_left (by linarith only [h.2,y'] : 0 ≤ q*(5/6-a)-1),low_eq le]
  ring

theorem integer (h : a ∈ rangeA) (n : ℕ) : family a ((n:ℝ)+1) = grid n := by
  rcases le_or_gt n 1 with b|b
  · have e : (n:ℝ) ≤ 1 := by exact_mod_cast b
    have t : (n:ℝ)+1 ≤ 2 := by linarith only [e]
    rw [early h t,grid,← left,early (by norm_num [rangeA]) t]
  have e : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n from b)
  exact late h (by linarith only [e])

theorem through (lo : low q ≤ y) (hi : y ≤ high q) :
    ∃ a ∈ rangeA, family a q = y := by
  rcases le_or_gt q 2 with b|b
  · have l : low q = 0 := by rw [← left,early (by norm_num [rangeA]) b]
    have h : high q = 0 := by rw [← right,early (by norm_num [rangeA]) b]
    exact ⟨5/12,by norm_num [rangeA],by rw [left]; linarith only [l,h,lo,hi]⟩
  rcases le_or_gt 3 q with c|c
  · exact ⟨5/12,by norm_num [rangeA],by rw [left]; linarith only [low_eq c,high_eq c,lo,hi]⟩
  rw [high,max_eq_right (by linarith only [c] : q*(1/3)-1 ≤ 0),add_zero,
    max_eq_left (by linarith only [b] : 0 ≤ q*(1/2)-1)] at hi
  have p : 0 < q := by linarith only [b]
  have l := (le_max_left _ _).trans lo
  have z := (le_max_right _ _).trans lo
  refine ⟨(y+1)/q,⟨(le_div_iff₀ p).mpr (by linarith only [l,z]),
    (div_le_iff₀ p).mpr (by linarith only [hi])⟩,?_⟩
  rw [family,mul_sub,mul_div_cancel₀ _ p.ne',add_sub_cancel_right,max_eq_left z,
    max_eq_right (by linarith only [l] : q*(5/6)-(y+1)-1 ≤ 0),add_zero]

#print axioms left
#print axioms right
#print axioms early
#print axioms late
#print axioms integer
#print axioms through

end Graviterra.RealDegree.Bracket
end

end ProbabilityMaskBand

section ProbabilityMaskRank

/-!
# Graviterra — addition and comparison of restricted ranks

The comparison uses a left inverse on the selected image. The addition
law only needs stability under one of the two orthogonal projections.
-/

noncomputable section
namespace Graviterra.ProbabilityMask

open Set Function Hat ScalarTable ScalarTerms
variable {S : Hat.System} {J : Type} [Fintype J] {P : Set (J → Space S)}
  {X Y Z A B : AddMonoid.End (Space S)}

def cut (X : AddMonoid.End (Space S)) (P : Set (J → Space S)) : Set (J → Space S) :=
  ScalarTable.act X J '' P

omit [Fintype J] in
theorem unit (P : Set (J → Space S)) : cut 1 P = P := by
  change id '' P = P
  exact image_id _

theorem named (hp : (ambient S).alg.has P)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : (ambient S).alg.has (cut X P) :=
  image_has (act_has hx) hp

theorem bounds (hp : (ambient S).alg.has P)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : 0 ≤ rank (cut X P) ∧ rank (cut X P) ≤ rank P := by
  have h := nullity (ranks S) (act_has hx) hp
  exact ⟨nonneg (ranks S) (named hp hx),
    (le_add_of_nonneg_right (nonneg (ranks S) (part_has (act_has hx) hp))).trans_eq h.symm⟩

theorem compare (hp : (ambient S).alg.has P) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (ha : (ambient S).alg.has (ScalarTerms.graph A))
    (b : ∀ v ∈ P, B ∘ v ∈ P) (h : X = A * Y * B) : rank (cut X P) ≤ rank (cut Y P) := by
  apply le_trans _ (bounds (named hp hy) ha).2
  apply mono (ranks S) (named hp hx) (named (named hp hy) ha)
  rintro _ ⟨v,hv,rfl⟩
  rw [h]
  exact ⟨_,⟨_,b v hv,rfl⟩,rfl⟩

theorem sum (hp : (ambient S).alg.has P) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hz : (ambient S).alg.has (ScalarTerms.graph Z)) (s : ∀ v ∈ P, Y ∘ v ∈ P)
    (h : Z = X + Y) (e : X * Z = X) (f : Z * Y = Y) (g : X * Y = 0) :
    rank (cut Z P) = rank (cut X P) + rank (cut Y P) := by
  have a : cut X (cut Z P) = cut X P := by
    unfold cut
    rw [image_image]
    have eq : ScalarTable.act X J ∘ ScalarTable.act Z J = ScalarTable.act X J :=
      funext fun _ => funext fun _ => DFunLike.congr_fun e _
    exact congrArg (fun t => t '' P) eq
  have b : part (ScalarTable.act X J) (cut Z P) = cut Y P := by
    apply Subset.antisymm
    · rintro _ ⟨⟨v,hv,rfl⟩,k⟩
      refine ⟨v,hv,?_⟩
      funext j
      have z : X (v j) = 0 := (DFunLike.congr_fun e _).symm.trans (congrFun k j)
      change Y (v j) = Z (v j)
      erw [h,AddMonoidHom.add_apply,z,zero_add]
      rfl
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨_,s v hv,funext fun _ => DFunLike.congr_fun f _⟩,
      funext fun _ => DFunLike.congr_fun g _⟩
  rw [← a,← b]
  exact nullity (ranks S) (act_has hx) (named hp hz)

#print axioms unit
#print axioms named
#print axioms bounds
#print axioms compare
#print axioms sum

end Graviterra.ProbabilityMask
end

end ProbabilityMaskRank

section MatrixSlotsMask

/-!
# Graviterra — partial reindexings as additive operators

A row either copies one source row or is zero. Following one
partial row choice by another models multiplication in the order
used for endomorphisms. The laws are independent of the coefficient
group in a row.
-/

noncomputable section
namespace Graviterra.MatrixSlots

abbrev Bits (b : ℕ) := Fin b → Bool
abbrev Mask (P : Type) := P → Option P

namespace Mask
variable {P : Type} {V : Type} [AddCommGroup V]

def lookup (x : P → V) : Option P → V
  | none => 0
  | some i => x i

def action (V : Type) [AddCommGroup V] (f : Mask P) : AddMonoid.End (P → V) where
  toFun x i := lookup x (f i)
  map_zero' := by funext i; cases f i <;> rfl
  map_add' x y := by
    funext i
    change lookup (x+y) (f i) = lookup x (f i) + lookup y (f i)
    cases f i <;> simp [lookup]

lemma apply (f : Mask P) (x : P → V) (p : P) :
    action V f x p = lookup x (f p) := rfl

variable (V)

theorem mul (f g : Mask P) :
    action V f * action V g = action V (fun p => (f p).bind g) := by
  refine AddMonoidHom.ext fun x => funext fun p => ?_
  change lookup (action V g x) (f p) = lookup x ((f p).bind g)
  cases f p <;> rfl

theorem one : action V (some : Mask P) = 1 := rfl

theorem zero : action V (fun _ : P => none) = 0 := rfl

end Mask

#print axioms Mask.mul
#print axioms Mask.one
#print axioms Mask.zero

end Graviterra.MatrixSlots

end
end MatrixSlotsMask

section MatrixSlotsPrefix

/-!
# Graviterra — the multiplicity coordinates on the actual exterior alphabet

Retain the first bit of each of the first N tensor slots. Every
choice of those N bits has the same complementary coordinate set.
Reading the tensor module in this order gives a literal additive
equivalence, at every finite depth.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear
variable {N m : ℕ} (h : N ≤ m)

def headBits (w : Word m) : Bits N := fun i => (w (Fin.castLE h i)).1

def fill (b : Bits N) (w : Word m) : Word m :=
  fun i => if hi : i.val < N then (b ⟨i.val,hi⟩,(w i).2) else w i

@[simp] lemma head_fill (b : Bits N) (w : Word m) : headBits h (fill b w) = b := by
  funext i
  unfold headBits fill
  rw [dite_eq_left (show (Fin.castLE h i).val < N from i.isLt)]
  rfl

@[simp] lemma fill_twice (a b : Bits N) (w : Word m) :
    fill a (fill b w) = fill a w := by
  funext i
  unfold fill
  split <;> rfl

@[simp] lemma fill_head (w : Word m) : fill (headBits h w) w = w := by
  funext i
  unfold fill
  split <;> rfl

def Residual := {w : Word m // headBits h w = fun _ => false}

instance residualFinite : Finite (Residual h) :=
  inferInstanceAs (Finite {w : Word m // headBits h w = fun _ => false})

def residual (w : Word m) : Residual h := ⟨fill (fun _ : Fin N => false) w,head_fill h _ _⟩

@[simp] lemma residual_fill (b : Bits N) (w : Word m) :
    residual h (fill b w) = residual h w :=
  Subtype.ext (fill_twice (fun _ : Fin N => false) b w)

@[simp] lemma residual_val (w : Residual h) : residual h w.val = w := by
  apply Subtype.ext
  change fill (fun _ : Fin N => false) w.val = w.val
  exact (congrArg (fun b => fill b w.val) w.property.symm).trans (fill_head h _)

def split : Word m ≃ Bits N × Residual h where
  toFun w := (headBits h w,residual h w)
  invFun z := fill z.1 z.2.val
  left_inv w := (fill_twice ..).trans (fill_head h w)
  right_inv z := Prod.ext (head_fill h z.1 z.2.val)
    ((residual_fill h z.1 z.2.val).trans (residual_val h z.2))

abbrev Block (h : N ≤ m) := Residual h → R N

def group : Stage N m ≃+ (Bits N → Block h) where
  toFun x b w := read N m x (fill b w.val)
  invFun y := Function.surjInv (read_bijective N m).2
    (fun w => y (headBits h w) (residual h w))
  left_inv x := by
    apply read_injective
    rw [Function.rightInverse_surjInv (read_bijective N m).2]
    funext w
    exact congrArg (read N m x) ((fill_twice ..).trans (fill_head h w))
  right_inv y := by
    funext b w
    change read N m (Function.surjInv (read_bijective N m).2
      (fun z => y (headBits h z) (residual h z))) (fill b w.val) = y b w
    rw [Function.rightInverse_surjInv (read_bijective N m).2]
    simp only [head_fill,residual_fill,residual_val]
  map_add' x y := by funext b w; exact congrFun (map_add (read N m) x y) _

theorem group_apply (x : Stage N m) (b : Bits N) (w : Residual h) :
    group h x b w = read N m x (fill b w.val) := rfl

theorem group_read (x : Stage N m) (w : Word m) :
    group h x (headBits h w) (residual h w) = read N m x w :=
  congrArg (read N m x) ((fill_twice ..).trans (fill_head h w))

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

#print axioms head_fill
#print axioms fill_head
#print axioms split
#print axioms group
#print axioms group_read
#print axioms bits_card

end Graviterra.MatrixSlots

end
end MatrixSlotsPrefix

section MatrixSlotsStage

/-!
# Graviterra — finite operators on the multiplicity coordinates

Transport any partial row selection through the genuine exterior
coordinate equivalence. Its output at a word copies the same tail
and the same two secondary bits at every site.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear
variable {N m : ℕ} (h : N ≤ m)

def slotMap (f : Mask (Bits N)) : AddMonoid.End (Stage N m) :=
  (group h).symm.toAddMonoidHom.comp ((Mask.action (Block h) f).comp
    (group h).toAddMonoidHom)

theorem group_slotMap (f : Mask (Bits N)) (x : Stage N m) :
    group h (slotMap h f x) = Mask.action (Block h) f (group h x) :=
  (group h).apply_symm_apply _

theorem slotMap_mul (f g : Mask (Bits N)) :
    slotMap h f * slotMap h g = slotMap h (fun p => (f p).bind g) := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  change group h (slotMap h f (slotMap h g x)) = _
  erw [group_slotMap,group_slotMap,group_slotMap,← Mask.mul]
  rfl

theorem slotMap_zero : slotMap h (fun _ => none) = 0 := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  erw [group_slotMap,Mask.zero]
  exact (map_zero (group h)).symm

theorem slotMap_one : slotMap h some = 1 := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  erw [group_slotMap,Mask.one]
  rfl

lemma read_slotMap (f : Mask (Bits N)) (x : Stage N m) (w : Word m) :
    read N m (slotMap h f x) w = match f (headBits h w) with
      | none => 0
      | some b => read N m x (fill b w) := by
  rw [← group_read h,group_slotMap,Mask.apply]
  cases f (headBits h w) with
  | none => rfl
  | some b => exact congrArg (read N m x) (fill_twice b (fun _ : Fin N => false) w)

#print axioms group_slotMap
#print axioms slotMap_mul
#print axioms slotMap_zero
#print axioms slotMap_one
#print axioms read_slotMap

end Graviterra.MatrixSlots

end
end MatrixSlotsStage

section MatrixSlotsOperation

/-!
# Graviterra — prefix matrix operations on the function quotient

The same partial row selection acts separately on every frame.
Finite identities holding from some depth onward are literal
identities of additive endomorphisms on the given quotient.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear Hat Filter

abbrev Family := (n : ℕ) → Mask (Bits (depth n))

theorem available (n : ℕ) : depth n ≤ slots n := by
  have h := le_self_pow₀ (show (1:ℕ) ≤ n+1 from Nat.succ_pos n) (by decide : (4:ℕ) ≠ 0)
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide))

def single (f : Family) (n : ℕ) : AddMonoid.End (Core n) := slotMap (available n) (f n)

theorem lift_agree (S : Hat.System) {A B : Operators S}
    (h : ∀ᶠ n in atTop, A n = B n) : liftEnd S A = liftEnd S B := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := onto S y
  erw [liftEnd_apply,liftEnd_apply,realizes_eq]
  unfold Tiny
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [h.filter_mono S.cofinal] with n hn
  simp [cost,hn,size,operate,Pi.sub_apply]

lemma lifted_mul {S : Hat.System} (T U V : Operators S) (e : ∀ n, T n * U n = V n) :
    liftEnd S T * liftEnd S U = liftEnd S V := by
  rw [← map_mul,show T*U = V from funext e]

lemma lifted_add {S : Hat.System} (T U V : Operators S) (e : ∀ n, T n = U n + V n) :
    liftEnd S T = liftEnd S U + liftEnd S V := by
  rw [← map_add,show T = U+V from funext e]

lemma disjoint {N m : ℕ} (h : N ≤ m) (f g : Mask (Bits N))
    (e : ∀ p, f p = none ∨ g p = none) :
    slotMap h (fun p => (f p).orElse (fun _ => g p)) = slotMap h f + slotMap h g := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  erw [AddMonoidHom.add_apply,map_add,group_slotMap,group_slotMap,group_slotMap]
  funext p
  simp only [Pi.add_apply,Mask.apply]
  rcases e p with hf|hg
  · simp [hf,Mask.lookup]
  cases hf : f p <;> simp [hg,Mask.lookup]

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

def ops (f : Family) : Operators (gaussian I u hu) := fun n => repeatFrame I (single f n)

def operation (f : Family) : AddMonoid.End (Space (gaussian I u hu)) :=
  liftEnd (gaussian I u hu) (ops I u hu f)

theorem operation_mul (f g : Family) :
    operation I u hu f * operation I u hu g =
    operation I u hu (fun n p => (f n p).bind (g n)) := by
  apply lifted_mul
  intro n
  exact congrArg (repeatFrame I) (slotMap_mul (available n) (f n) (g n))

theorem operation_one : operation I u hu (fun _ => some) = 1 := by
  unfold operation
  rw [← map_one (liftEnd _)]
  apply congrArg (liftEnd _)
  funext n
  change repeatFrame I (slotMap (available n) some) = 1
  rw [slotMap_one,map_one]

theorem operation_zero : operation I u hu (fun _ _ => none) = 0 := by
  unfold operation
  rw [← map_zero (liftEnd _)]
  apply congrArg (liftEnd _)
  funext n
  change repeatFrame I (slotMap (available n) (fun _ => none)) = 0
  rw [slotMap_zero,map_zero]

theorem operation_eventually {f g : Family} (e : ∀ᶠ n in atTop, f n = g n) :
    operation I u hu f = operation I u hu g := by
  apply lift_agree
  filter_upwards [e] with n hn
  exact congrArg (fun m => repeatFrame I (slotMap (available n) m)) hn

theorem operation_disjoint_sum (f g : Family)
    (h : ∀ n p, f n p = none ∨ g n p = none) :
    operation I u hu (fun n p => (f n p).orElse (fun _ => g n p)) =
    operation I u hu f + operation I u hu g := by
  apply lifted_add
  intro n
  exact congrArg (repeatFrame I) (disjoint (available n) (f n) (g n) (h n))

#print axioms lift_agree
#print axioms operation_mul
#print axioms operation_one
#print axioms operation_zero
#print axioms operation_eventually
#print axioms operation_disjoint_sum

end Graviterra.MatrixSlots

end
end MatrixSlotsOperation

section MatrixSlotsProjection

/-!
# Graviterra — exact finite rank of coordinate projections

Selecting k of the 2^N multiplicity rows has relative length k/2^N.
The calculation holds for the tensor stage and after repetition
on the whole frame product.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear Hat Function
variable {N m : ℕ} (h : N ≤ m) (A : Finset (Bits N))

abbrev select (A : Finset (Bits N)) : Mask (Bits N) :=
  fun p => if p ∈ A then some p else none

theorem project_at (x : Stage N m) (p : Bits N) :
    group h (slotMap h (select A) x) p = if p ∈ A then group h x p else 0 := by
  rw [group_slotMap,Mask.apply]
  unfold select
  split <;> rfl

theorem project_card :
    Nat.card (slotMap h (select A)).range = Nat.card (A → Block h) := by
  let g : (slotMap h (select A)).range → (A → Block h) :=
    fun x p => group h x.val p.val
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    apply Subtype.ext
    apply (group h).injective
    funext p
    by_cases hp : p ∈ A
    · exact congrFun e ⟨p,hp⟩
    change group h (slotMap h (select A) x) p = group h (slotMap h (select A) y) p
    rw [project_at,project_at,ite_eq_right hp,ite_eq_right hp]
  intro z
  let x := (group h).symm fun p => if hp : p ∈ A then z ⟨p,hp⟩ else 0
  refine ⟨⟨_,x,rfl⟩,?_⟩
  funext p
  change group h (slotMap h (select A) x) p.val = z p
  rw [project_at,ite_eq_left p.property]
  unfold x
  rw [AddEquiv.apply_symm_apply,dite_eq_left p.property]

theorem project_size [Nontrivial (Stage N m)] :
    size (Stage N m) (slotMap h (select A)).range = (A.card : ℝ) / 2^N := by
  have full : Nat.card (Stage N m) = Nat.card (Block h) ^ (2^N) := by
    rw [Nat.card_congr (group h).toEquiv,Nat.card_fun,
      Nat.card_eq_fintype_card (α := Bits N),bits_card]
  have he := Hat.log_pos (Stage N m)
  rw [full,Nat.cast_pow,Real.log_pow] at he
  have hz : Real.log (Nat.card (Block h)) ≠ 0 := by
    intro e
    rw [e,mul_zero] at he
    exact lt_irrefl _ he
  unfold size
  rw [project_card,Nat.card_fun,Nat.card_eq_fintype_card (α := ↥A),Fintype.card_coe,
    full,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_mul_right _ _ hz]

theorem repeat_size {V : Type} [AddCommGroup V] [Finite V] [Nontrivial V]
    (I : Type) [Finite I] [Nonempty I] (F : AddMonoid.End V) :
    size (I → V) (repeatFrame I F).range = size V F.range := by
  have a := (size_self V).symm.trans (size_map V F)
  have b := (size_self (I → V)).symm.trans (size_map _ (repeatFrame I F))
  have c : size (I → V) (repeatFrame I F).ker = size V F.ker := defect_repeatFrame I F
  exact add_right_cancel ((congrArg (size (I → V) (repeatFrame I F).range + ·)
    c.symm).trans (b.symm.trans a))

#print axioms project_at
#print axioms project_card
#print axioms project_size
#print axioms repeat_size

end Graviterra.MatrixSlots

end
end MatrixSlotsProjection

section MatrixSlotsRank

/-!
# Graviterra — images of prefix projections in the arithmetic quotient

A varying sequence of selections has rank equal to the ultralimit
of the selected fractions. Every partial reindexing has an arithmetic
graph, including those whose support is negligible.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear Hat Filter
open scoped Topology

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

theorem operation_graph (f : Family) :
    Named {z : Bool → Space (gaussian I u hu) | operation I u hu f (z false) = z true} :=
  named_graph _ (ops I u hu f)

theorem operation_rank (A : ∀ n, Finset (Bits (depth n))) :
    Tendsto (fun n => ((A n).card : ℝ) / 2^(depth n)) (along (gaussian I u hu))
      (𝓝 (weight (Set.range (operation I u hu
        (fun n p => if p ∈ A n then some p else none))))) := by
  apply (image_limit (gaussian I u hu) (ops I u hu (fun n => select (A n)))).congr
  intro n
  exact (repeat_size I (slotMap (available n) (select (A n)))).trans
    (project_size (available n) (A n))

#print axioms operation_graph
#print axioms operation_rank

end Graviterra.MatrixSlots

end
end MatrixSlotsRank

section ProbabilityMaskCoordinates

/-!
# Graviterra — the algebra of moving prefix sets

Selectors are allowed to depend on depth. Equality on a set in the fixed
ultrafilter implies literal equality of the associated projections.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter

abbrev Region := ∀ n, Finset (Bits (depth n))

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)
local notation "S" => gaussian I u hu
local notation "op" => operation I u hu

def proj (A : Region) := op (fun n => MatrixSlots.select (A n))

def stable {J : Type} (P : Set (J → Space S)) := ∀ f : Family, ∀ v ∈ P, op f ∘ v ∈ P

theorem graph (f : Family) : (ambient S).alg.has (ScalarTerms.graph (op f)) :=
  operation_graph I u hu f

theorem has (A : Region) : (ambient S).alg.has (ScalarTerms.graph (proj I u hu A)) :=
  graph I u hu _

theorem congr {f g : Family} (e : ∀ᶠ n in u, f n = g n) : op f = op g := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := onto S y
  unfold operation
  erw [liftEnd_apply,liftEnd_apply,realizes_eq]
  unfold Tiny
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [show ∀ᶠ n in along S, f n = g n from e] with n hn
  have eq : ops I u hu f n = ops I u hu g n :=
    congrArg (fun m => repeatFrame I (slotMap (available n) m)) hn
  simp [cost,eq,size]

theorem agree {A B : Region} (e : ∀ᶠ n in u, A n = B n) : proj I u hu A = proj I u hu B := by
  apply congr
  filter_upwards [e] with n h
  rw [h]

theorem top : proj I u hu (fun _ => Finset.univ) = 1 := by
  rw [proj,← operation_one I u hu]
  congr 1
  funext n p
  simp [MatrixSlots.select]

variable {A B C : Region}
local notation "π₀" => proj I u hu

theorem inside (h : ∀ n, A n ⊆ B n) : π₀ A * π₀ B = π₀ A := by
  rw [proj,proj,operation_mul]
  congr 1
  funext n p
  by_cases e : p ∈ A n
  · simp [MatrixSlots.select,e,h n e]
  simp [MatrixSlots.select,e]

theorem over (h : ∀ n, A n ⊆ B n) : π₀ B * π₀ A = π₀ A := by
  rw [proj,proj,operation_mul]
  congr 1
  funext n p
  by_cases e : p ∈ A n
  · simp [MatrixSlots.select,e,h n e]
  by_cases b : p ∈ B n <;> simp [MatrixSlots.select,e,b]

theorem outside (h : ∀ n, Disjoint (A n) (B n)) : π₀ A * π₀ B = 0 := by
  rw [proj,proj,operation_mul,← operation_zero I u hu]
  congr 1
  funext n p
  by_cases e : p ∈ A n
  · simp [MatrixSlots.select,e,Finset.disjoint_left.mp (h n) e]
  simp [MatrixSlots.select,e]

theorem plus (h : ∀ n, Disjoint (A n) (B n)) :
    π₀ (fun n => A n ∪ B n) = π₀ A + π₀ B := by
  unfold proj
  rw [← operation_disjoint_sum]
  · congr 1
    funext n p
    by_cases a : p ∈ A n <;> by_cases b : p ∈ B n <;>
      simp [MatrixSlots.select,a,b,Option.orElse]
  intro n p
  by_cases e : p ∈ A n
  · exact Or.inr (by simp [MatrixSlots.select,Finset.disjoint_left.mp (h n) e])
  exact Or.inl (by simp [MatrixSlots.select,e])

#print axioms graph
#print axioms has
#print axioms congr
#print axioms agree
#print axioms top
#print axioms inside
#print axioms over
#print axioms outside
#print axioms plus

end Graviterra.ProbabilityMask
end

end ProbabilityMaskCoordinates

module
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Graviterra · Cyclic counts and their inverse thresholds
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

This numerical layer does not assume any polyhedral comparison.
The additive binomial formula gives F(d,d)=2, so the endpoint d can
be included in the minimization and handles k=1 automatically.
-/

namespace Graviterra.Cyclic

def F (d p : ℕ) : ℕ :=
  let j := d / 2
  if d % 2 = 0 then (p-j).choose j + (p-j-1).choose (j-1)
  else 2 * (p-j-1).choose j

noncomputable def threshold (d k : ℕ) : ℕ := sInf {p | d ≤ p ∧ k+1 ≤ F d p}

variable {d j k t p q : ℕ}

theorem even (j p : ℕ) :
    F (2*j) p = (p-j).choose j + (p-j-1).choose (j-1) := by
  simp [F]

theorem odd (j p : ℕ) :
    F (2*j+1) p = 2 * (p-j-1).choose j := by
  simp [F,show (2*j+1)/2 = j by omega]

theorem scaled_even (pos : 1 ≤ j) (le : 2*j ≤ p) :
    (p-j) * F (2*j) p = p * (p-j).choose j := by
  rw [even,mul_add]
  have step := Nat.add_one_mul_choose_eq (p-j-1) (j-1)
  rw [Nat.sub_add_cancel (show 1 ≤ p-j by omega),Nat.sub_add_cancel pos] at step
  rw [step,mul_comm ((p-j).choose j) j,← add_mul,Nat.sub_add_cancel (show j ≤ p by omega)]

theorem endpoint (d : ℕ) : F d d = 2 := by
  rcases (show ∃ j, d = 2*j ∨ d = 2*j+1 from ⟨d/2,by omega⟩) with ⟨j,rfl|rfl⟩
  · rw [even,show 2*j-j = j by omega,Nat.choose_self,Nat.choose_self]
  rw [odd,show 2*j+1-j-1 = j by omega,Nat.choose_self,mul_one]

theorem simplex (hd : 2 ≤ d) : F d (d+1) = d+1 := by
  rcases (show ∃ j, d = 2*j ∨ d = 2*j+1 from ⟨d/2,by omega⟩) with ⟨j,rfl|rfl⟩
  · have p : 1 ≤ j := by omega
    have a := Nat.choose_succ_self_right (j-1)
    rw [Nat.sub_add_cancel p] at a
    rw [even,show 2*j+1-j = j+1 by omega,Nat.choose_succ_self_right,Nat.add_sub_cancel,a]
    omega
  rw [odd,show 2*j+1+1-j-1 = j+1 by omega,Nat.choose_succ_self_right]
  omega

theorem count_mono (d : ℕ) (le : p ≤ q) : F d p ≤ F d q := by
  unfold F
  dsimp only
  split
  · exact Nat.add_le_add (Nat.choose_le_choose _ (by omega)) (Nat.choose_le_choose _ (by omega))
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

theorem count_growth (hd : 2 ≤ d) (hp : d ≤ p) : F d p + 1 ≤ F d (p+1) := by
  rcases (show ∃ j, d = 2*j ∨ d = 2*j+1 from ⟨d/2,by omega⟩) with ⟨j,rfl|rfl⟩
  · have h := Nat.choose_pos (show j-1 ≤ p-j by omega)
    have l := Nat.choose_le_choose (j-1) (show p-j-1 ≤ p-j+1-1 by omega)
    rw [even,even,show p+1-j = p-j+1 by omega,Nat.choose_succ_left _ _ (by omega)]
    omega
  have h := Nat.choose_pos (show j-1 ≤ p-j-1 by omega)
  rw [odd,odd,show p+1-j-1 = p-j-1+1 by omega,Nat.choose_succ_left _ _ (by omega)]
  omega

theorem count_lower (hd : 2 ≤ d) (hp : d+1 ≤ p) : p ≤ F d p := by
  induction p, hp using Nat.le_induction with
  | base => exact (simplex hd).ge
  | succ p h ih => exact (Nat.add_le_add_right ih 1).trans (count_growth hd (by omega))


theorem threshold_one (d : ℕ) : threshold d 1 = d := by
  have hd : d ∈ {p | d ≤ p ∧ 1+1 ≤ F d p} := ⟨le_rfl,(endpoint d).ge⟩
  have h : d ≤ threshold d 1 ∧ 1+1 ≤ F d (threshold d 1) :=
    Nat.sInf_mem (Set.nonempty_of_mem hd)
  exact le_antisymm (Nat.sInf_le hd) h.1

theorem specified (hd : 2 ≤ d) (k : ℕ) :
    d ≤ threshold d k ∧ k+1 ≤ F d (threshold d k) := by
  have h : {p | d ≤ p ∧ k+1 ≤ F d p}.Nonempty :=
    ⟨d+k+1,by omega,le_trans (by omega) (count_lower hd (by omega))⟩
  exact Nat.sInf_mem h

theorem inverse (hd : 2 ≤ d) :
    threshold d k ≤ p ↔ d ≤ p ∧ k+1 ≤ F d p := by
  constructor
  · intro le
    obtain ⟨h,t⟩ := specified hd k
    exact ⟨h.trans le,t.trans (count_mono d le)⟩
  intro h
  exact Nat.sInf_le (s := {p | d ≤ p ∧ k+1 ≤ F d p}) h

theorem threshold_iff (hd : 2 ≤ d) (hk : 2 ≤ k) :
    threshold d k ≤ p ↔ d+1 ≤ p ∧ k+1 ≤ F d p := by
  rw [inverse hd]
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨by omega,h.2⟩⟩
  by_contra! bad
  have eq : p = d := by omega
  subst p
  rw [endpoint] at h
  omega

theorem growth (hd : 2 ≤ d) (hk : 1 ≤ k) :
    threshold d (k+1) ≤ threshold d k + 1 := by
  apply (threshold_iff hd (by omega)).mpr
  obtain ⟨h,t⟩ := specified hd k
  exact ⟨Nat.add_le_add_right h _,(Nat.add_le_add_right t 1).trans (count_growth hd h)⟩

theorem mono (hd : 2 ≤ d) (hk : 1 ≤ k) (le : k ≤ t) :
    threshold d k ≤ threshold d t := by
  rcases eq_or_lt_of_le hk with rfl|pos
  · rw [threshold_one]
    exact (specified hd t).1
  obtain ⟨h,r⟩ := specified hd t
  exact (inverse hd).mpr ⟨h,(Nat.add_le_add_right le 1).trans r⟩

theorem subadd (hd : 2 ≤ d) (hk : 1 ≤ k) (t : ℕ) :
    threshold d (k+t) ≤ threshold d k + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact (growth hd (by omega)).trans (Nat.add_le_add_right ih 1)

theorem upper (hd : 2 ≤ d) (hk : 1 ≤ k) : threshold d k ≤ d+k-1 := by
  have t := subadd hd (le_refl 1) (k-1)
  rw [Nat.add_sub_of_le hk,threshold_one] at t
  omega

theorem saturation (hd : 2 ≤ d) (hk : 2 ≤ k) (le : k ≤ d) :
    threshold d k = d+1 := by
  have lt := (threshold_iff hd hk (p := threshold d k)).mp le_rfl
  exact le_antisymm ((threshold_iff hd hk).mpr
    ⟨le_rfl,(Nat.add_le_add_right le 1).trans_eq (simplex hd).symm⟩) lt.1

theorem search_bound (hd : 2 ≤ d) (hk : 2 ≤ k) : threshold d k ≤ max d k + 1 := by
  exact (threshold_iff hd hk).mpr ⟨by omega,le_trans (by omega) (count_lower hd (by omega))⟩


theorem planar_count (hp : 2 ≤ p) : F 2 p = p := by
  rw [show F 2 p = _ from even 1 p,Nat.choose_one_right,Nat.choose_zero_right]
  omega

theorem planar (hk : 1 ≤ k) : threshold 2 k = k+1 := by
  have l := specified (d := 2) le_rfl k
  rw [planar_count l.1] at l
  exact le_antisymm ((inverse le_rfl).mpr ⟨by omega,(planar_count (by omega)).ge⟩) l.2

theorem planar_inputs (hk : 1 ≤ k) :
    k + threshold 2 k = 2*k+1 ∧ min (k*2) (k + threshold 2 k) = 2*k := by
  rw [planar hk]
  omega

theorem spatial_count (p : ℕ) : F 3 p = 2*(p-2) := by
  rw [show F 3 p = _ from odd 1 p,Nat.choose_one_right]
  congr 1

theorem spatial (hk : 1 ≤ k) : threshold 3 k = (k+6)/2 := by
  have h : 2 ≤ 3 := by omega
  obtain ⟨a,b⟩ := specified h k
  rw [spatial_count] at b
  apply le_antisymm _ (by omega)
  rw [inverse h,spatial_count]
  omega

theorem middle_inputs (hd : 3 ≤ d) (hk : 2 ≤ k) :
    min (k*d) (k + threshold d k) = k + threshold d k := by
  apply min_eq_right
  refine (Nat.add_le_add_left (search_bound (d := d) (by omega) hk) k).trans ?_
  rcases le_total k d with h|h
  · rw [max_eq_left h]
    nlinarith
  rw [max_eq_right h]
  nlinarith

theorem four_count (hp : 4 ≤ p) : 2 * F 4 p = p*(p-3) := by
  rw [show F 4 p = _ from even 2 p,show 2-1 = 1 by rfl,Nat.choose_one_right,mul_add,
    Nat.two_mul_choose_two]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 4+n-2 = n+2 by omega,show n+2-1 = n+1 by omega,show 4+n-3 = n+1 by omega]
  ring

theorem four_inverse (k p : ℕ) :
    threshold 4 k ≤ p ↔ 4 ≤ p ∧ 2*(k+1) ≤ p*(p-3) := by
  rw [inverse (by decide : 2 ≤ 4)]
  by_cases hp : 4 ≤ p
  · rw [← four_count hp]; omega
  simp [hp]

/-- The lower certificate input in dimension four is k plus either
the integer square root of 2k plus two or that integer plus three. -/
theorem four_root (hk : 1 ≤ k) :
    Nat.sqrt (2*k) + 2 ≤ threshold 4 k ∧ threshold 4 k ≤ Nat.sqrt (2*k) + 3 := by
  rcases eq_or_lt_of_le hk with rfl|big
  · rw [threshold_one]
    have a : 1 ≤ Nat.sqrt (2*1) := Nat.le_sqrt.mpr (by omega)
    have b : Nat.sqrt (2*1) < 2 := Nat.sqrt_lt.mpr (by omega)
    omega
  let s := Nat.sqrt (2*k)
  have s2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have lo : s*s ≤ 2*k := Nat.sqrt_le _
  have hi : 2*k ≤ s*s+s+s := Nat.sqrt_le_add _
  constructor
  · by_contra! bad
    have le : threshold 4 k ≤ s+1 := by unfold s; omega
    have cut := ((four_inverse k (s+1)).mp le).2
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le s2
    rw [hn,show 2+n+1-3 = n by omega] at cut
    rw [hn] at lo
    nlinarith
  rw [four_inverse]
  change 4 ≤ s+3 ∧ 2*(k+1) ≤ (s+3)*(s+3-3)
  rw [Nat.add_sub_cancel]
  constructor <;> nlinarith

theorem four_inputs (hk : 2 ≤ k) :
    k + Nat.sqrt (2*k) + 2 ≤ min (k*4) (k + threshold 4 k) ∧
      min (k*4) (k + threshold 4 k) ≤ k + Nat.sqrt (2*k) + 3 ∧
      2 * (k + F 4 (k+4) - 1) = k*k + 7*k + 2 := by
  rw [middle_inputs (by decide) hk]
  have := four_root (k := k) (by omega)
  have r := four_count (p := k+4) (by omega)
  rw [show k+4-3 = k+1 by omega] at r
  rw [show k+F 4 (k+4)-1 = k-1 + F 4 (k+4) by omega,mul_add,r]
  exact ⟨by omega,by omega,by nlinarith [show k-1+1=k by omega]⟩

theorem hundred :
    threshold 4 100 = 16 ∧ F 4 15 = 90 ∧ F 4 16 = 104 ∧ F 4 104 = 5252 ∧
    100 + threshold 4 100 = 116 ∧ 100 + F 4 (100+4) - 1 = 5351 ∧
    min (100*4) (100 + threshold 4 100) = 116 ∧ 100*4 = 400 := by
  have a := four_inverse 100 15
  have b := four_inverse 100 16
  have c := four_count (p := 15) (by decide)
  have e := four_count (p := 16) (by decide)
  have f := four_count (p := 104) (by decide)
  rw [show 100+4 = 104 by rfl]
  omega


theorem sandwich (hd : 2 ≤ d) (k : ℕ) :
    (k+d/2).choose (d/2) ≤ F d (k+d) ∧
      F d (k+d) ≤ 2 * (k+d/2).choose (d/2) := by
  rcases (show ∃ j, d = 2*j ∨ d = 2*j+1 from ⟨d/2,by omega⟩) with ⟨j,rfl|rfl⟩
  · rw [even,show 2*j/2 = j by omega,show k+2*j-j = k+j by omega]
    have h := Nat.choose_succ_left (k+j-1) j (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ k+j by omega)] at h
    omega
  rw [odd,show (2*j+1)/2 = j by omega,show k+(2*j+1)-j-1 = k+j by omega]
  omega

theorem polynomial (hd : 2 ≤ d) (k : ℕ) :
    (k+1)^(d/2) ≤ (d/2).factorial * F d (k+d) ∧ F d (k+d) ≤ 2*(k+1)^(d/2) := by
  obtain ⟨lo,hi⟩ := sandwich hd k
  constructor
  · refine le_trans ?_ (Nat.mul_le_mul_left _ lo)
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    simpa only [show k+d/2+1-d/2 = k+1 by omega] using Nat.pow_sub_le_descFactorial (k+d/2) (d/2)
  exact hi.trans (Nat.mul_le_mul_left _ (Nat.choose_add_le_add_one_pow k (d/2)))

theorem threshold_order (hd : 2 ≤ d) (hk : 2 ≤ k) :
    k+1 ≤ 2 * (threshold d k - d + 1) ^ (d/2) ∧
      (threshold d k - d) ^ (d/2) ≤ (d/2).factorial * k := by
  obtain ⟨lo,hi⟩ := (threshold_iff hd hk (p := threshold d k)).mp le_rfl
  have b := (polynomial hd (threshold d k - d)).2
  rw [Nat.sub_add_cancel (by omega : d ≤ threshold d k)] at b
  refine ⟨hi.trans b,?_⟩
  have fail : F d (threshold d k - 1) ≤ k := by
    by_contra! e
    have bad := (inverse hd (k := k) (p := threshold d k - 1)).mpr ⟨by omega,e⟩
    omega
  have t := (polynomial hd (threshold d k - d - 1)).1
  rw [show threshold d k-d-1+d = threshold d k-1 by omega,
    show threshold d k-d-1+1 = threshold d k-d by omega] at t
  exact t.trans (Nat.mul_le_mul_left _ fail)

theorem spare_order (hd : 2 ≤ d) (hk : 1 ≤ k) :
    k^(d/2) ≤ (d/2).factorial * (k + F d (k+d) - 1) ∧
      k + F d (k+d) - 1 ≤ (1 + 2*2^(d/2)) * k^(d/2) := by
  obtain ⟨lo,hi⟩ := polynomial hd k
  constructor
  · exact (Nat.pow_le_pow_left (Nat.le_succ k) _).trans (lo.trans (Nat.mul_le_mul_left _ (by omega)))
  have a : k ≤ k ^ (d/2) := Nat.le_self_pow (by omega) k
  have b := Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) (d/2)
  rw [mul_pow] at b
  rw [add_mul,one_mul,mul_assoc]
  omega

theorem spare_small (k : ℕ) : F 2 (k+2) - 1 = k+1 ∧ F 3 (k+3) - 1 = 2*k+1 := by
  rw [planar_count (by omega),spatial_count]
  omega

end Graviterra.Cyclic

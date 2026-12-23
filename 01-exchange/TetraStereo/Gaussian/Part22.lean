module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TetraStereo.Gaussian.Part06
public import TetraStereo.Gaussian.Part07
public import TetraStereo.Gaussian.Part09
public import TetraStereo.Gaussian.Part11
public import TetraStereo.Gaussian.Part15
public import TetraStereo.Gaussian.Part16
public import TetraStereo.Gaussian.Part17
public import TetraStereo.Gaussian.Part21

@[expose] public section

section ScalarRealAtoms

/-!
# Graviterra — a share and its reciprocal degree

A component of weight a contributes a unit-cost trajectory with
reward a·q. Its measure has mass a at 1/a. A zero share contributes
the zero measure, including at the point 0.
-/

noncomputable section
namespace Graviterra.RealDegree

open MeasureTheory Set Function
open scoped ENNReal
variable {a b : ℝ}

def componentLaw (a : ℝ) : Measure ℝ := ENNReal.ofReal a • Measure.dirac (1/a)

theorem share_univ (a : ℝ) : componentLaw a univ = ENNReal.ofReal a := by
  simp [componentLaw]

theorem share_support (h : a ≤ 1) : componentLaw a (Iio 1) = 0 := by
  rcases le_or_gt a 0 with e|e
  · simp [componentLaw,ENNReal.ofReal_of_nonpos e]
  have f : 1 ≤ 1/a := (le_div_iff₀ e).mpr (by simpa using h)
  simp [componentLaw]
  exact Or.inr (by simpa using f)

theorem share_integral (h : 0 ≤ a) (x : ℝ) :
    transform (componentLaw a) x = max (x*a-1) 0 := by
  rw [transform,componentLaw,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal h,smul_eq_mul]
  rcases h.eq_or_lt with rfl|h
  · norm_num
  rw [hinge,mul_max_of_nonneg _ _ h.le,mul_zero,mul_sub,mul_one_div_cancel h.ne',mul_comm]

theorem share_finite (a : ℝ) : IsFiniteMeasure (componentLaw a) :=
  ⟨(share_univ a).trans_lt ENNReal.ofReal_lt_top⟩

theorem pair (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    Represents (componentLaw a + componentLaw b) (fun x => max (x*a-1) 0 + max (x*b-1) 0) := by
  have i := share_support (show a ≤ 1 by linarith)
  have j := share_support (show b ≤ 1 by linarith)
  refine ⟨by rw [add_apply,i,j,zero_add],?_,?_⟩
  · rw [add_apply,share_univ,share_univ,← ENNReal.ofReal_add ha hb]
    exact ENNReal.ofReal_le_one.mpr hab
  intro x
  let _ := share_finite a
  let _ := share_finite b
  change max (x*a-1) 0 + max (x*b-1) 0 = transform (componentLaw a + componentLaw b) x
  rw [transform,integral_add_measure (integrable i x) (integrable j x)]
  exact congrArg₂ (· + ·) (share_integral ha x).symm (share_integral hb x).symm

theorem pair_missing (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - (componentLaw a + componentLaw b).real univ = 1-a-b := by
  rw [measureReal_def,add_apply,share_univ,share_univ,← ENNReal.ofReal_add ha hb,
    ENNReal.toReal_ofReal (add_nonneg ha hb),sub_add_eq_sub_sub]

#print axioms share_univ
#print axioms share_support
#print axioms share_integral
#print axioms pair
#print axioms pair_missing

end Graviterra.RealDegree
end

end ScalarRealAtoms

section ScalarColumnPair

/-!
# Graviterra — joint column budgets for two separated actions

At length two, trajectories of two actions with injective difference
are disjoint. Each additional entry pays for at least one copy of
the generic trajectory rank. This holds on every old relation.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X Y U : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J]

theorem list_old (hg : D.has (ScalarTerms.graph X)) {P : Set (Index n J → Space S)}
    (hp : D.has P) : D.has (list X P) := by
  have e : list X P = P ∩ {v | ∀ p : Fin n × J, X (v (prev p)) = v (next p)} := by
    ext v
    exact and_congr_right fun _ => (res_zero _ _ _ _).trans (forall_congr' fun _ => eq_comm)
  rw [e]
  exact D.cap hp (D.all (fun p : Fin n × J => {v : Index n J → Space S |
    X (v (prev p)) = v (next p)}) fun p => D.pull
      (fun b : Bool => if b then next p else prev p) hg)

theorem rank_first (hx : (ambient S).alg.has (ScalarTerms.graph X))
    {P : Set (Index n J → Space S)} (hp : (ambient S).alg.has P) :
    rank (list X P) = rank (select first '' list X P) := by
  apply select_rank (ranks S) (labeled hx hp)
  intro v hv h
  rw [← as_column hv,h]
  funext p
  exact iterate_fixed X.map_zero _

theorem rank_full (hx : (ambient S).alg.has (ScalarTerms.graph X)) (n : ℕ) :
    rank (list X (univ : Set (Index n Unit → Space S))) = 1 := by
  have e : select first '' list X (univ : Set (Index n Unit → Space S)) = univ := by
    apply eq_univ_of_forall
    intro v
    exact ⟨column X v n,⟨mem_univ _,(res_zero _ _ _ _).mpr
      (fun p => iterate_succ_apply' X p.1.val _)⟩,rfl⟩
  rw [rank_first hx (ambient S).alg.full,e]
  have b : rank (univ : Set (Unit → Space S)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  simpa only [Fintype.card_unit,Nat.cast_one] using b

variable (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (sep : ∀ x, X x = Y x → x = 0)
include hx hy sep

theorem pair_base {P : Set (Index 1 J → Space S)} (hp : (ambient S).alg.has P) :
    rank (list X P) + rank (list Y P) ≤ rank P := by
  have a := labeled hx hp
  have b := labeled hy hp
  have e : list X P ∩ list Y P = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ((ambient S).zero ((ambient S).alg.cap a b)))
    intro v hv
    have h : select first v = 0 := by
      funext j
      exact sep _ (((res_zero _ _ _ _).mp hv.1.2 (0,j)).symm.trans
        ((res_zero _ _ _ _).mp hv.2.2 (0,j)))
    rw [mem_singleton_iff,← as_column hv.1,h]
    funext p
    exact iterate_fixed X.map_zero _
  have w : plus (list X P) (list Y P) ⊆ P := by
    rintro _ ⟨x,h,y,g,rfl⟩
    simpa only [zero_sub,sub_neg_eq_add] using
      (ambient S).diff hp h.1 ((ambient S).diff hp ((ambient S).zero hp) g.1)
  have m := modular (ranks S) a b
  rw [e,(ranks S).empty,add_zero] at m
  exact m.symm.trans_le (mono (ranks S) (plus_has (ranks S) a b) hp w)

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hu : Admissible D U)
include hd cl hu

theorem pair_budget (n : ℕ) {P : Set (Index (n+1) J → Space S)} (hp : D.has P) :
    rank (list X P) + rank (list Y P) + (n : ℝ) * rank (list U P) ≤ rank P := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact pair_base hx hy sep (hd hp)
  | succ n ih =>
    have h := ih (ScalarMatrixRules.map_image (select_has D prev) hp)
    have a := prefix_rank hx (hd hp)
    have b := prefix_rank hy (hd hp)
    have c := mul_le_mul_of_nonneg_left (prefix_rank hu.graph (hd hp)) (Nat.cast_nonneg (α := ℝ) n)
    have d : rank (list U P) ≤ rank (fibre P) := vertical hd cl hu hp prev next
    have e : rank P = rank (select prev '' P) + rank (fibre P) :=
      nullity (ranks S) (select_has (ambient S).alg prev) (hd hp)
    rw [Nat.cast_succ,add_mul,one_mul,e,← add_assoc]
    exact add_le_add ((add_le_add (add_le_add a b) c).trans h) d

#print axioms list_old
#print axioms rank_full
#print axioms pair_base
#print axioms pair_budget

end Graviterra.ScalarIteration
end

end ScalarColumnPair

section ScalarColumnMixture

/-!
# Graviterra — maximum column defect for a mixture of two visible actions

Take two old actions A and B with injective difference and an avoiding
reference U. If the column ranks of X are the indicated weighted mean,
only the two old components contribute to the maximum. Each pays once
for the dimension it occupies. No choice of a common maximizer for
different lengths is imposed.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain

variable {S : Hat.System} {D : Old (Space S)} {A B U X : Space S →+ Space S}
  {a b : ℝ} {n : ℕ}

structure Mixture (D : Old (Space S)) (A B U X : Space S →+ Space S) (a b : ℝ) : Prop where
  first : D.has (ScalarTerms.graph A)
  second : D.has (ScalarTerms.graph B)
  apart : ∀ x, A x = B x → x = 0
  keepsA : Preserves D A
  keepsB : Preserves D B
  generic : Admissible D U
  evaluated : (ambient S).alg.has (ScalarTerms.graph X)
  a_pos : 0 ≤ a
  b_pos : 0 ≤ b
  rest : 0 ≤ 1-a-b
  reads : ∀ {n : ℕ} {P : Set (Index n Unit → Space S)}, D.has P →
    rank (list X P) = a * rank (list A P) + b * rank (list B P) + (1-a-b) * rank (list U P)

theorem product_cap {x r : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    r * x ≤ max r 0 := by
  rcases le_total r 0 with e|e
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg e h.1) (le_max_right _ _)
  exact le_trans (mul_le_of_le_one_right e h.2) (le_max_left _ _)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)

include hd cl l

theorem unit_increment (hu : Admissible D U) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (keep : Preserves D X) {P : Set (Index n Unit → Space S)} (hp : D.has P) :
    rank (list X P) - rank (list U P) ∈ Icc (0:ℝ) 1 := by
  refine ⟨(kernel_budget prev next hd l cl hu hx keep (one hd hx) hp).1,?_⟩
  exact (sub_le_self _ (nonneg (ranks S) (labeled hu.graph (hd hp)))).trans (unit_size hx (hd hp))

variable (mix : Mixture D A B U X a b)
include mix

theorem Mixture.upper (n : ℕ) :
    potential D X (n+1) ≤ max (((n:ℝ)+2)*a-1) 0 + max (((n:ℝ)+2)*b-1) 0 := by
  obtain ⟨P,hp,e,_⟩ := maximizer hd cl l mix.evaluated (n+1)
  have ha := unit_increment hd cl l mix.generic (hd mix.first) mix.keepsA hp
  have hb := unit_increment hd cl l mix.generic (hd mix.second) mix.keepsB hp
  have w := pair_budget (hd mix.first) (hd mix.second) mix.apart hd cl mix.generic n hp
  apply le_trans _ (add_le_add (product_cap ha) (product_cap hb))
  rw [← e,gain,mix.reads hp,Nat.cast_succ]
  linarith only [w]

omit mix cl l [Module ℚ (Space S)] in
theorem full_contact (hg : D.has (ScalarTerms.graph A))
    {P : Set (Index n Unit → Space S)} (inc : list A univ ⊆ P) :
    rank (list A P) = 1 := by
  have eq : list A P = list A (univ : Set (Index n Unit → Space S)) := by
    ext v
    exact ⟨fun h => ⟨mem_univ _,h.2⟩,fun h => ⟨inc h,h.2⟩⟩
  rw [eq,rank_full (hd hg)]

theorem Mixture.lower (n : ℕ) :
    max (((n:ℝ)+1)*a-1) 0 + max (((n:ℝ)+1)*b-1) 0 ≤ potential D X n := by
  let F : Set (Index n Unit → Space S) := univ
  let P := list A F
  let Q := list B F
  have hp : D.has P := list_old mix.first D.full
  have hq : D.has Q := list_old mix.second D.full
  have hP : rank P = 1 := rank_full (hd mix.first) n
  have hQ : rank Q = 1 := rank_full (hd mix.second) n
  have lo {R : Set (Index n Unit → Space S)} (hr : D.has R) :
      ((n:ℝ)+1)*(a * rank (list A R) + b * rank (list B R)) - rank R ≤ potential D X n := by
    apply le_trans _ (le_potential hd cl l mix.evaluated hr)
    rw [gain,mix.reads hr]
    apply sub_le_sub _ le_rfl
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg mix.rest (nonneg (ranks S) (labeled mix.generic.graph (hd hr))))) (by positivity)
  have left := lo hp
  have right := lo hq
  rw [hP,full_contact hd mix.first (show list A univ ⊆ P from Subset.rfl)] at left
  rw [hQ,full_contact hd mix.second (show list B univ ⊆ Q from Subset.rfl)] at right
  have pp : 0 ≤ (n:ℝ)+1 := by positivity
  have lb : 0 ≤ ((n:ℝ)+1)*(b*rank (list B P)) :=
    mul_nonneg pp (mul_nonneg mix.b_pos (nonneg (ranks S) (labeled (hd mix.second) (hd hp))))
  have ra : 0 ≤ ((n:ℝ)+1)*(a*rank (list A Q)) :=
    mul_nonneg pp (mul_nonneg mix.a_pos (nonneg (ranks S) (labeled (hd mix.first) (hd hq))))
  have p : P ⊆ plus P Q := fun x h => ⟨_,h,0,(ambient S).zero (hd hq),add_zero _⟩
  have q : Q ⊆ plus P Q := fun x h => ⟨0,(ambient S).zero (hd hp),_,h,zero_add _⟩
  have both := lo (ScalarMatrixRules.sum l hp hq)
  rw [full_contact hd mix.first p,full_contact hd mix.second q] at both
  have cap : rank (plus P Q) + rank (P ∩ Q) = rank P + rank Q := modular (ranks S) (hd hp) (hd hq)
  have pos : 0 ≤ rank (P ∩ Q) := nonneg (ranks S) (hd (D.cap hp hq))
  rcases le_total 0 (((n:ℝ)+1)*a-1) with ha|ha <;>
    rcases le_total 0 (((n:ℝ)+1)*b-1) with hb|hb
  · rw [max_eq_left ha,max_eq_left hb]; linarith only [cap,pos,hP,hQ,both]
  · rw [max_eq_left ha,max_eq_right hb]; linarith only [left,lb]
  · rw [max_eq_right ha,max_eq_left hb]; linarith only [right,ra]
  rw [max_eq_right ha,max_eq_right hb,add_zero]
  exact potential_nonneg hd cl l mix.evaluated n

theorem Mixture.formula (n : ℕ) :
    potential D X n = max (((n:ℝ)+1)*a-1) 0 + max (((n:ℝ)+1)*b-1) 0 := by
  refine le_antisymm ?_ (mix.lower hd cl l n)
  cases n with
  | zero =>
    rw [potential_zero hd cl l mix.evaluated]
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  | succ n =>
    rw [Nat.cast_succ,add_assoc,one_add_one_eq_two]
    exact mix.upper hd cl l n

#print axioms unit_increment
#print axioms Mixture.upper
#print axioms Mixture.lower
#print axioms Mixture.formula

end Graviterra.ScalarIteration
end

end ScalarColumnMixture

section ScalarRealLower

/-!
# Graviterra — attaining both positive parts at a real length

For a mixture of two visible actions and an avoiding reference, take
the sum of the old trajectories for the active visible components.
The resulting lower bound already uses the real length.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain History

variable {S : Hat.System} {D : Old (Space S)} {A B U X : Space S →+ Space S}
  {a b q t : ℝ} {n : ℕ}

theorem charge_bound {J : Type} [Fintype J] {P : Set (Index (n+1) J → Space S)}
    (hp : (ambient S).alg.has P) (ht : t ∈ Icc (0:ℝ) 1) : charge t P ≤ rank P := by
  have eq : rank P = rank (select prev '' P) + rank (fibre P) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hp
  rw [charge_eq t hp,eq]
  exact add_le_add le_rfl (mul_le_of_le_one_left (nonneg (ranks S) (fibre_has hp)) ht.2)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (mix : Mixture D A B U X a b) (keep : Preserves D X)

include hd cl l mix keep

theorem Mixture.real_lower (hq' : 1 ≤ q) :
    max (q*a-1) 0 + max (q*b-1) 0 ≤ curve D X q := by
  obtain ⟨n,t,ht,eq⟩ := split_length hq'
  let F : Set (Index (n+1) Unit → Space S) := univ
  let P := list A F
  let Q := list B F
  have hp : D.has P := list_old mix.first D.full
  have hq : D.has Q := list_old mix.second D.full
  have hP : rank P = 1 := rank_full (hd mix.first) (n+1)
  have hQ : rank Q = 1 := rank_full (hd mix.second) (n+1)
  have lo {R : Set (Index (n+1) Unit → Space S)} (hr : D.has R) :
      q*(a * rank (list A R) + b * rank (list B R)) - rank R ≤ curve D X q := by
    rw [eq]
    apply le_trans _ (test_le hd cl mix.evaluated keep ht hr)
    rw [profit,mix.reads hr]
    apply sub_le_sub _ (charge_bound (hd hr) ht)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg mix.rest (nonneg (ranks S) (labeled mix.generic.graph (hd hr))))) (zero_le_one.trans (eq ▸ hq'))
  have left := lo hp
  have right := lo hq
  rw [hP,full_contact hd mix.first (show list A univ ⊆ P from Subset.rfl)] at left
  rw [hQ,full_contact hd mix.second (show list B univ ⊆ Q from Subset.rfl)] at right
  have pp : 0 ≤ q := zero_le_one.trans hq'
  have lb : 0 ≤ q*(b*rank (list B P)) :=
    mul_nonneg pp (mul_nonneg mix.b_pos (nonneg (ranks S) (labeled (hd mix.second) (hd hp))))
  have ra : 0 ≤ q*(a*rank (list A Q)) :=
    mul_nonneg pp (mul_nonneg mix.a_pos (nonneg (ranks S) (labeled (hd mix.first) (hd hq))))
  have p : P ⊆ plus P Q := fun x h => ⟨_,h,0,(ambient S).zero (hd hq),add_zero _⟩
  have subQ : Q ⊆ plus P Q := fun x h => ⟨0,(ambient S).zero (hd hp),_,h,zero_add _⟩
  have both := lo (ScalarMatrixRules.sum l hp hq)
  rw [full_contact hd mix.first p,full_contact hd mix.second subQ] at both
  have cap : rank (plus P Q) + rank (P ∩ Q) = rank P + rank Q := modular (ranks S) (hd hp) (hd hq)
  have pos : 0 ≤ rank (P ∩ Q) := nonneg (ranks S) (hd (D.cap hp hq))
  rcases le_total 0 (q*a-1) with ha|ha <;>
    rcases le_total 0 (q*b-1) with hb|hb
  · rw [max_eq_left ha,max_eq_left hb]; linarith only [cap,pos,hP,hQ,both]
  · rw [max_eq_left ha,max_eq_right hb]; linarith only [left,lb]
  · rw [max_eq_right ha,max_eq_left hb]; linarith only [right,ra]
  rw [max_eq_right ha,max_eq_right hb,add_zero]
  exact curve_nonneg hd cl keep q

#print axioms charge_bound
#print axioms Mixture.real_lower

end Graviterra.ScalarIteration
end

end ScalarRealLower

section ScalarRealPair

/-!
# Graviterra — the exact real curve for two visible alternatives

For lengths between one and two only the larger share can pay for a
whole input. At greater lengths both trajectories fit in the budget.
Each share contributes its own positive part.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain History
variable {S : Hat.System} {D : Old (Space S)} {A B U X : Space S →+ Space S}
  {a b q t : ℝ} {n : ℕ}

theorem small_share {x y z r : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (rest : 0 ≤ 1-a-b)
    (ha : x-z ∈ Icc (0:ℝ) 1) (hb : y-z ∈ Icc (0:ℝ) 1)
    (le : y ≤ x) (h : x + t*y ≤ r) :
    (1+t)*(a*x + b*y + (1-a-b)*z) - r ≤ max ((1+t)*a-1) 0 := by
  have c : x-y ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr le,by linarith only [ha.2,hb.1]⟩
  have p := mul_nonneg (add_nonneg zero_le_one ht.1) (mul_nonneg rest hb.1)
  exact le_trans (by linarith only [h,p] :
    (1+t)*(a*x+b*y+(1-a-b)*z)-r ≤ ((1+t)*a-1)*(x-y)) (product_cap c)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (mix : Mixture D A B U X a b)
  (ht : t ∈ Icc (0:ℝ) 1)
include hd cl l mix ht

theorem Mixture.short {P : Set (Index 1 Unit → Space S)} (hp : D.has P) :
    profit X t P ≤ max ((1+t)*a-1) 0 + max ((1+t)*b-1) 0 := by
  have ha := unit_increment hd cl l mix.generic (hd mix.first) mix.keepsA hp
  have hb := unit_increment hd cl l mix.generic (hd mix.second) mix.keepsB hp
  have c := pair_base (hd mix.first) (hd mix.second) mix.apart (hd hp)
  have h := hd (ScalarMatrixRules.map_image (select_has D prev) hp)
  have bound {F : Space S →+ Space S} (g : D.has (ScalarTerms.graph F)) :
      rank (list F P) ≤ rank (select prev '' P) :=
    (prefix_rank (n := 0) (hd g) (hd hp)).trans
      (mono (ranks S) (labeled (hd g) h) h (fun _ h => h.1))
  rw [profit,mix.reads hp,Nat.cast_zero,zero_add]
  rcases le_total (rank (list B P)) (rank (list A P)) with e|e
  · refine le_trans ?_ (le_add_of_nonneg_right (le_max_right _ _))
    apply small_share ht mix.rest ha hb e
    rw [charge]
    refine le_trans ?_ (blend_le ht (bound mix.first) c)
    rw [blend]
    exact le_of_eq (by ring)
  refine le_trans ?_ (le_add_of_nonneg_left (le_max_right _ _))
  rw [add_comm (a*_),show 1-a-b = 1-b-a by ring]
  apply small_share ht (by linarith only [mix.rest]) hb ha e
  rw [charge]
  refine le_trans ?_ (blend_le ht (bound mix.second) c)
  rw [blend]
  exact le_of_eq (by ring)

theorem Mixture.long {P : Set (Index (n+2) Unit → Space S)} (hp : D.has P) :
    profit X t P ≤ max (((n:ℝ)+2+t)*a-1) 0 + max (((n:ℝ)+2+t)*b-1) 0 := by
  have ha := unit_increment hd cl l mix.generic (hd mix.first) mix.keepsA hp
  have hb := unit_increment hd cl l mix.generic (hd mix.second) mix.keepsB hp
  have prior := pair_budget (hd mix.first) (hd mix.second) mix.apart hd cl mix.generic n
    (ScalarMatrixRules.map_image (select_has D prev) hp)
  have now := pair_budget (hd mix.first) (hd mix.second) mix.apart hd cl mix.generic (n+1) hp
  have low := (add_le_add (add_le_add
    (prefix_rank (hd mix.first) (hd hp)) (prefix_rank (hd mix.second) (hd hp)))
    (mul_le_mul_of_nonneg_left (prefix_rank mix.generic.graph (hd hp))
      (Nat.cast_nonneg (α := ℝ) n))).trans prior
  rw [Nat.cast_succ] at now
  have g := blend_le ht low now
  apply le_trans _ (add_le_add (product_cap ha) (product_cap hb))
  rw [profit,charge,mix.reads hp,Nat.cast_succ]
  unfold blend at g ⊢
  linarith only [g]

variable (keep : Preserves D X)
omit ht in
include keep in
theorem Mixture.real_formula (hq : 1 ≤ q) :
    curve D X q = max (q*a-1) 0 + max (q*b-1) 0 := by
  refine le_antisymm ?_ (mix.real_lower hd cl l keep hq)
  obtain ⟨n,t,ht,rfl⟩ := split_length hq
  apply (upper_iff hd cl mix.evaluated keep ht).mpr
  intro P hp
  cases n with
  | zero =>
    rw [Nat.cast_zero,zero_add]
    exact mix.short hd cl l ht hp
  | succ n =>
    rw [Nat.cast_succ,show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    exact mix.long hd cl l ht hp

#print axioms small_share
#print axioms Mixture.short
#print axioms Mixture.long
#print axioms Mixture.real_formula

end Graviterra.ScalarIteration
end

end ScalarRealPair

section ScalarRealIdentification

/-!
# Graviterra — recovering two unordered shares from the real law

The finite mass is the sum of the two shares. The reciprocal lower
endpoint gives their maximum. These two data distinguish precisely
the unordered pair, including a vanishing share.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain History MeasureTheory
variable {S : Hat.System} {D : Old (Space S)} {A B U X Y : Space S →+ Space S}
  {a b c d : ℝ}

theorem determined_by_cut (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : ∀ q : ℝ, q*a ≤ 1 ↔ q*b ≤ 1) : a = b := by
  by_contra g
  have pos : 0 < a+b := by rcases lt_or_gt_of_ne g with h|h <;> linarith only [ha,hb,h]
  have h := e (2/(a+b))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ pos,div_le_iff₀ pos] at h
  rcases lt_or_gt_of_ne g with r|r
  · exact (not_le.mpr (by linarith only [r])) (h.mp (by linarith only [r]))
  exact (not_le.mpr (by linarith only [r])) (h.mpr (by linarith only [r]))

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (mix : Mixture D A B U X a b) (keep : Preserves D X)
include hd cl l mix keep

theorem Mixture.real_curve :
    curve D X = fun q => max (q*a-1) 0 + max (q*b-1) 0 := by
  funext q
  rcases le_total 1 q with e|e
  · exact mix.real_formula hd cl l keep e
  have u := mul_le_of_le_one_left mix.a_pos e
  have v := mul_le_of_le_one_left mix.b_pos e
  rw [vanish hd cl keep _ e,
    max_eq_right (by linarith only [u,mix.b_pos,mix.rest] : q*a-1 ≤ 0),
    max_eq_right (by linarith only [v,mix.a_pos,mix.rest] : q*b-1 ≤ 0),zero_add]

theorem Mixture.real_law :
    law D X hd cl keep = RealDegree.componentLaw a + RealDegree.componentLaw b := by
  apply (History.real_law hd cl keep).unique
  rw [mix.real_curve hd cl l keep]
  exact RealDegree.pair mix.a_pos mix.b_pos (by linarith only [mix.rest])

theorem Mixture.infinite :
    (distribution hd cl l mix.evaluated keep).infinity = 1-a-b := by
  rw [History.infinity hd cl l mix.evaluated keep,mix.real_law hd cl l keep]
  exact RealDegree.pair_missing mix.a_pos mix.b_pos

theorem Mixture.real_rate : ScalarIteration.rate D X = max a b := by
  apply determined_by_cut (rate_nonneg hd mix.evaluated) (le_max_of_le_left mix.a_pos)
  intro q
  rw [← History.cutoff hd cl mix.evaluated keep l mix.generic,mix.real_curve hd cl l keep]
  have h : max (q*a-1) 0 + max (q*b-1) 0 = 0 ↔ q*a ≤ 1 ∧ q*b ≤ 1 := by
    rw [add_eq_zero_iff_of_nonneg (le_max_right _ _) (le_max_right _ _)]
    simp
  rw [h]
  rcases le_total 0 q with hq|hq
  · rw [mul_max_of_nonneg _ _ hq,max_le_iff]
  have k {s : ℝ} (hs : 0 ≤ s) : q*s ≤ 1 := (mul_nonpos_of_nonpos_of_nonneg hq hs).trans zero_le_one
  exact iff_of_true ⟨k mix.a_pos,k mix.b_pos⟩ (k (le_max_of_le_left mix.a_pos))

theorem Mixture.law_iff (other : Mixture D A B U Y c d) (ky : Preserves D Y) :
    law D X hd cl keep = law D Y hd cl ky ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro e
    have g := RealDegree.pair_missing mix.a_pos mix.b_pos
    rw [← mix.real_law hd cl l keep,e,other.real_law hd cl l ky,
      RealDegree.pair_missing other.a_pos other.b_pos] at g
    have m : max a b = max c d := by
      rw [← mix.real_rate hd cl l keep,← other.real_rate hd cl l ky]
      apply determined_by_cut (rate_nonneg hd mix.evaluated) (rate_nonneg hd other.evaluated)
      intro q
      rw [← first_mass hd cl l mix.evaluated keep mix.generic,
        ← first_mass hd cl l other.evaluated ky other.generic,e]
    rw [max_def,max_def] at m
    split_ifs at m
    · exact Or.inl ⟨by linarith only [g,m],m⟩
    · exact Or.inr ⟨by linarith only [g,m],m⟩
    · exact Or.inr ⟨m,by linarith only [g,m]⟩
    exact Or.inl ⟨m,by linarith only [g,m]⟩
  rw [mix.real_law hd cl l keep,other.real_law hd cl l ky]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact add_comm _ _

#print axioms determined_by_cut
#print axioms Mixture.real_curve
#print axioms Mixture.real_law
#print axioms Mixture.infinite
#print axioms Mixture.real_rate
#print axioms Mixture.law_iff

end Graviterra.ScalarIteration
end

end ScalarRealIdentification

section ScalarCycleFrame

/-!
# Graviterra — coordinate identities for simultaneous copies of the Gaussian space

Each partial coordinate selection is an arithmetic endomorphism. A mask
keeps selected coordinates. A broadcast fills every component with the
value of one coordinate. These identities hold on the original vectors.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

def mask (s : Finset I) := frame u hu (fun j => if j ∈ s then some j else none)
def broadcast (i : I) := frame u hu (fun _ : I => some i)

theorem mask_graph (s : Finset I) :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (mask u hu s)) :=
  has_graph _ (frameStage _ _ _)

omit [DecidableEq I] in
theorem broadcast_graph (i : I) :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (broadcast u hu i)) :=
  has_graph _ (frameStage _ _ _)

theorem mask_raw (s : Finset I) (f : Raw (model I u hu)) :
    mask u hu s (realize (model I u hu) f) = realize (model I u hu)
      (fun n w j => if j ∈ s then f n w j else 0) := by
  unfold mask frame
  rw [liftEnd_apply]
  apply congrArg
  funext n w j
  change (if j ∈ s then some j else none : Option I).elim 0 (f n w) = _
  split <;> rfl

omit [DecidableEq I] in
theorem broadcast_raw (i : I) (f : Raw (model I u hu)) :
    broadcast u hu i (realize (model I u hu) f) =
      realize (model I u hu) (fun n w _ => f n w i) := rfl

variable {s t : Finset I} {i : I} (x : V I u hu)

theorem empty : mask u hu ∅ x = 0 := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw]
  simp only [Finset.notMem_empty,↓reduceIte]
  exact (realize (model I u hu)).map_zero

theorem full : mask u hu Finset.univ x = x := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw]
  simp

theorem inside (h : s ⊆ t) : mask u hu s (mask u hu t x) = mask u hu s x := by
  obtain ⟨f,rfl⟩ := onto _ x
  simp only [mask_raw]
  refine (mask_raw u hu s (fun n w j => if j ∈ t then f n w j else 0)).trans ?_
  apply congrArg
  funext n w j
  by_cases a : j ∈ s
  · simp [a,h a]
  simp [a]

theorem disjoint (h : i ∉ s) : mask u hu s (mask u hu {i} x) = 0 := by
  obtain ⟨f,rfl⟩ := onto _ x
  simp only [mask_raw]
  refine (mask_raw u hu s (fun n w j => if j ∈ ({i} : Finset I) then f n w j else 0)).trans ?_
  rw [← (realize (model I u hu)).map_zero]
  apply congrArg
  funext n w j
  change (if j ∈ s then (if j ∈ ({i} : Finset I) then f n w j else 0) else 0) = 0
  by_cases a : j = i
  · subst j
    simp [h]
  simp [a]

theorem at_mask (h : i ∈ s) : broadcast u hu i (mask u hu s x) = broadcast u hu i x := by
  obtain ⟨f,rfl⟩ := onto _ x
  simp only [mask_raw,broadcast_raw]
  refine (broadcast_raw u hu i (fun n w j => if j ∈ s then f n w j else 0)).trans ?_
  simp [h]

omit [DecidableEq I] in
theorem broadcast_twice (i j : I) :
    broadcast u hu i (broadcast u hu j x) = broadcast u hu j x := by
  obtain ⟨f,rfl⟩ := onto _ x
  rfl

theorem split_insert (h : i ∉ s) : mask u hu (insert i s) x =
    mask u hu s x + mask u hu {i} (broadcast u hu i x) := by
  obtain ⟨f,rfl⟩ := onto _ x
  simp only [mask_raw,broadcast_raw]
  refine Eq.trans ?_ (congrArg (fun y => realize (model I u hu) (fun n w j => if j ∈ s then f n w j else 0) + y)
    (mask_raw u hu {i} (fun n w _ => f n w i)).symm)
  erw [← (realize (model I u hu)).map_add]
  apply congrArg
  funext n w j
  change (if j ∈ insert i s then f n w j else 0) =
    (if j ∈ s then f n w j else 0) + (if j ∈ ({i} : Finset I) then f n w i else 0)
  by_cases a : j = i
  · subst j
    simp [h]
  simp [a]

theorem separate (h : ∀ j, broadcast u hu j x = 0) : x = 0 := by
  have p (s : Finset I) : mask u hu s x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact empty u hu x
    | @insert i s hi ih => erw [split_insert u hu x hi,ih,h i,(mask u hu {i}).map_zero,add_zero]
  simpa only [full] using p Finset.univ

#print axioms mask_graph
#print axioms broadcast_graph
#print axioms inside
#print axioms disjoint
#print axioms at_mask
#print axioms split_insert
#print axioms separate

end Graviterra.Gaussian.Cycle
end

end ScalarCycleFrame

section ScalarCycleRank

/-!
# Graviterra — the exact rank of the common diagonal

Every arithmetic relation stable under partial coordinate selections
splits into equally ranked components. The diagonal is the image of
the broadcast of any one component.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
section
variable {S : Hat.System} {J : Type} [Fintype J] {P : Set (J → Space S)}
  {X : Space S →+ Space S}

theorem injection (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) (h : ∀ v ∈ P, X ∘ v = 0 → v = 0) :
    rank P = rank (act X J '' P) := by
  have e : part (act X J) P = {0} := by
    ext v
    exact ⟨fun hv => h _ hv.1 hv.2,fun hv => (show v = 0 from hv).symm ▸
      (show (0 : J → Space S) ∈ part _ P from ⟨(ambient S).zero hp,(act X J).map_zero⟩)⟩
  have eq := nullity (ranks S) (act_has (J := J) hx) hp
  rw [e,(ranks S).empty,add_zero] at eq
  exact eq
end

variable {I J : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {P : Set (J → V I u hu)} (hp : (ambient (model I u hu)).alg.has P)
  (h : ∀ e : Selector I, ∀ v ∈ P, frame u hu e ∘ v ∈ P) (j : I)

def piece (P : Set (J → V I u hu)) (s : Finset I) := act (mask u hu s) J '' P
def diagonal (P : Set (J → V I u hu)) (i : I) := act (broadcast u hu i) J '' P

omit [Fintype J] in
theorem push_mask {s : Finset I} {i : I} :
    act (mask u hu s) J '' piece P (insert i s) = piece P s := by
  unfold piece
  rw [image_image]
  have e : act (mask u hu s) J ∘ act (mask u hu (insert i s)) J = act (mask u hu s) J :=
    funext fun _ => funext fun _ => inside u hu _ (Finset.subset_insert _ _)
  exact congrArg (fun g => g '' P) e
include h in
omit [Fintype J] in
theorem push_broadcast {s : Finset I} {i : I} (hi : i ∉ s) :
    act (broadcast u hu i) J '' part (act (mask u hu s) J) (piece P (insert i s)) =
      diagonal P j := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨⟨x,hx,rfl⟩,_⟩,rfl⟩
    have hm : act (mask u hu (insert i s)) J x ∈ P := h _ _ hx
    refine ⟨_,h (fun _ => some i) _ hm,?_⟩
    exact funext fun _ => broadcast_twice u hu _ _ _
  rintro _ ⟨v,hv,rfl⟩
  let y := act (broadcast u hu j) J v
  have hy : y ∈ P := h (fun _ => some j) v hv
  let z := act (mask u hu {i}) J y
  have hz : z ∈ P := h _ y hy
  have hm : z ∈ piece P (insert i s) := by
    refine ⟨z,hz,?_⟩
    funext k
    have he : broadcast u hu i (y k) = y k := broadcast_twice u hu _ _ _
    change mask u hu (insert i s) (mask u hu {i} (y k)) = mask u hu {i} (y k)
    rw [split_insert u hu _ hi,disjoint u hu _ hi,zero_add,
      at_mask u hu _ (Finset.mem_singleton_self i),he]
  refine ⟨z,⟨hm,funext fun _ => disjoint u hu _ hi⟩,?_⟩
  funext k
  exact (at_mask u hu (y k) (Finset.mem_singleton_self i)).trans (broadcast_twice u hu _ _ _)

omit [Fintype J] in
theorem reconstruct {s : Finset I} {i : I} (hi : i ∉ s) {v : J → V I u hu}
    (hv : v ∈ part (act (mask u hu s) J) (piece P (insert i s)))
    (h0 : broadcast u hu i ∘ v = 0) : v = 0 := by
  obtain ⟨⟨x,hx,rfl⟩,e⟩ := hv
  funext k
  have a : mask u hu s (x k) = 0 :=
    (inside u hu (x k) (Finset.subset_insert i s)).symm.trans (congrFun e k)
  have b : broadcast u hu i (x k) = 0 :=
    (at_mask u hu (x k) (Finset.mem_insert_self i s)).symm.trans (congrFun h0 k)
  change mask u hu (insert i s) (x k) = 0
  erw [split_insert u hu _ hi,a,b,(mask u hu {i}).map_zero,add_zero]

include hp h
theorem pieces (s : Finset I) : rank (piece P s) = s.card * rank (diagonal P j) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : piece P ∅ = {0} := by
      apply Subset.antisymm
      · rintro _ ⟨x,_,rfl⟩
        exact funext fun _ => empty u hu _
      exact singleton_subset_iff.mpr ⟨0,(ambient _).zero hp,(ScalarTable.act (mask u hu (∅ : Finset I)) J).map_zero⟩
    rw [e,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact (ranks _).empty
  | @insert i s hi ih =>
    have hn : (ambient (model I u hu)).alg.has (piece P (insert i s)) :=
      image_has (act_has (mask_graph u hu _)) hp
    have hm := act_has (J := J) (mask_graph u hu s)
    have r := nullity (ranks _) hm hn
    have q := injection (broadcast_graph u hu i) (part_has hm hn)
      (fun _ hv => reconstruct hi hv)
    rw [push_broadcast h j hi] at q
    rw [push_mask] at r
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← ih,← q]
    exact r

theorem diagonal_rank : Fintype.card I * rank (diagonal P j) = rank P := by
  have e : piece P Finset.univ = P := by
    have he : ⇑(act (mask u hu (Finset.univ : Finset I)) J) = id := funext fun _ => funext fun _ => full u hu _
    rw [piece,he,image_id]
  simpa only [e,Finset.card_univ] using (pieces hp h j Finset.univ).symm

#print axioms injection
#print axioms push_broadcast
#print axioms reconstruct
#print axioms pieces
#print axioms diagonal_rank

end Graviterra.Gaussian.Cycle
end

end ScalarCycleRank

section ScalarCycleDensity

/-!
# Graviterra — a finite cyclic permutation passes the full length-m test

Read only coordinate zero of each entry of a list following the
rotation. The m reads recover all m components of its first entry.
The diagonal rank lemma then proves the column inequality.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarIteration
variable {n : ℕ} (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

abbrev Copies (n : ℕ) := Fin (n+1)
def shift (n : ℕ) := relabel u hu (finRotate (n+1))

theorem graph (n : ℕ) : (ambient (model (Copies n) u hu)).alg.has
    (ScalarTerms.graph (shift u hu n)) := has_graph _ (relabelOp _ _ _)

theorem bijective (n : ℕ) : Bijective (shift u hu n) :=
  relabel_bijective u hu (finRotate (n+1))

theorem shift_broadcast (i : Copies n) (x : V (Copies n) u hu) :
    shift u hu n (broadcast u hu i x) = broadcast u hu i x := by
  obtain ⟨f,rfl⟩ := onto _ x
  rfl

theorem broadcast_step (i : Fin n) (x : V (Copies n) u hu) :
    broadcast u hu i.castSucc (shift u hu n x) = broadcast u hu i.succ x := by
  obtain ⟨f,rfl⟩ := onto _ x
  change broadcast u hu (finRotate _ i.castSucc) (realize (model (Copies n) u hu) f) = _
  rw [show finRotate _ i.castSucc = i.succ from finRotate_of_lt i.isLt]

theorem travel (i : Copies n) (x : V (Copies n) u hu) :
    broadcast u hu 0 ((shift u hu n)^[i.val] x) = broadcast u hu i x := by
  induction i using Fin.induction generalizing x with
  | zero => rfl
  | succ i ih =>
    exact (ih (shift u hu n x)).trans (broadcast_step u hu i x)

variable {u hu} {J : Type} [Fintype J] {D : Old (V (Copies n) u hu)}
  {P : Set (Index n J → V (Copies n) u hu)}

omit [Fintype J] in
theorem decode (v : Index n J → V (Copies n) u hu)
    (hv : v ∈ list (shift u hu n) P) (f : broadcast u hu (0 : Copies n) ∘ v = 0) : v = 0 := by
  have e (j : J) (i : Copies n) : v (i,j) = (shift u hu n)^[i.val] (v (0,j)) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact ((res_zero _ _ _ _).mp hv.2 (i,j)).trans
        ((congrArg (shift u hu n) ih).trans (iterate_succ_apply' _ _ _).symm)
  have z (j : J) : v (0,j) = 0 := by
    apply separate u hu
    intro i
    rw [← travel,← e]
    exact congrFun f (i,j)
  funext ⟨i,j⟩
  induction i using Fin.induction with
  | zero => exact z j
  | succ i ih =>
    exact ((res_zero _ _ _ _).mp hv.2 (i,j)).trans
      ((congrArg (shift u hu n) ih).trans (shift u hu n).map_zero)

theorem density (hd : InAmbient (ambient (model (Copies n) u hu)) D)
    (h : ∀ e : Selector (Copies n), Preserves D (frame u hu e)) :
    Density D (shift u hu n) n := by
  intro A _ Q hq
  let a := list (shift u hu n) Q
  have c := broadcast_graph u hu (0 : Copies n)
  have la := labeled (graph u hu n) (hd hq)
  have eq : rank a = rank (diagonal a 0) := injection c la decode
  have le : rank (diagonal a (0 : Copies n)) ≤ rank (diagonal Q 0) :=
    mono (ranks _) (image_has (act_has c) la) (image_has (act_has c) (hd hq))
      (image_mono (fun _ h => h.1))
  have r := diagonal_rank (hd hq) (fun e => h e hq) 0
  simp only [Copies,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at r
  exact (mul_le_mul_of_nonneg_left (eq.trans_le le) (show 0 ≤ (n : ℝ)+1 by positivity)).trans_eq r

#print axioms graph
#print axioms bijective
#print axioms travel
#print axioms decode
#print axioms density

end Graviterra.Gaussian.Cycle
end

end ScalarCycleDensity

section ScalarCycleCuts

/-!
# Graviterra — all tests shared by the copies

Here the frame at each depth and the entire real score test are arbitrary
but common to every component. The diagram is generated from these cuts
by the old rational operations and rank closure. Partial component maps
preserve the predicates. Their graphs are not adjoined as observations.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain
variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies n) u hu)]

abbrev Sensor := ((m : ℕ) → Frame (depth m)) × (ℕ → Shear.Test)
def commonFrames (a : Sensor) : Frames (Copies n) := fun m _ => a.1 m
def commonTests (a : Sensor) : Tests (Copies n) := fun m _ => a.2 m

def raw := selected u hu (commonFrames n) (commonTests n)
def shared := (raw n u hu).completed

theorem common (a : Sensor) : (shared n u hu).has
    (hat (testLabel (commonFrames n a) (commonTests n a) Unit u hu)) :=
  (raw n u hu).seen _ ⟨a,rfl⟩

theorem keep (e : Selector (Copies n)) : Preserves (shared n u hu) (frame u hu e) := by
  apply ((raw n u hu).arithmetic_preserves (Reconstruction.asLinear (frame u hu e))
    (has_graph _ (frameStage u hu e))).mp
  rintro _ ⟨a,rfl⟩ _ ⟨f,hf,rfl⟩
  refine ⟨fun m w j i => (e i).elim 0 (f m w j),?_,rfl⟩
  intro m w j i
  change (e i).elim 0 (f m w j) ∈
    (tested (commonFrames n a) (commonTests n a) m i).upper
  cases e i with
  | none => exact AddSubgroup.zero_mem _
  | some k => exact hf m w j k

theorem shift_keeps : Preserves (shared n u hu) (shift u hu n) :=
  keep n u hu (fun i => some (finRotate _ i))

theorem passes : ScalarIteration.Density (shared n u hu) (shift u hu n) n :=
  density (raw n u hu).inside (keep n u hu)

theorem inside_observed {J : Type} [Fintype J] {P : Set (J → V (Copies n) u hu)}
    (hp : (shared n u hu).has P) : (observed (Copies n) u hu).has P :=
  bare_observed u hu (selected_le u hu (commonFrames n) (commonTests n) hp)

theorem reference : Admissible (shared n u hu) (shear (Copies n) u hu) := by
  have h : Admissible (observed (Copies n) u hu) (shear (Copies n) u hu) := by
    simpa only [Cubic.orbit,pow_zero,pow_one] using ScalarChain.admissible
      (experiment (Copies n) u hu) (contains_observed (Copies n) u hu).linear
  exact ⟨h.graph,fun {_} [_] {_} hp => h.keep (inside_observed n u hu hp),
    fun {_ _} [_] [_] {_ _} hp hz => h.avoids (inside_observed n u hu hp)
      (inside_observed n u hu hz)⟩

#print axioms common
#print axioms keep
#print axioms shift_keeps
#print axioms passes
#print axioms reference

end Graviterra.Gaussian.Cycle
end

end ScalarCycleCuts

section ScalarCopiesBroadcast

/-!
# Graviterra — shared predicates are tested on individual components

The repeated-coordinate vectors form the common fixed space of all
broadcasts. A family in this space can be assembled into a vector
with the prescribed repeated coordinates.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Function Set Hat Shear ScalarTerms ScalarTable
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "B" => broadcast u hu

theorem off_mask (x : V I u hu) {s : Finset I} {i : I} (h : i ∉ s) :
    B i (mask u hu s x) = 0 := by
  obtain ⟨f,rfl⟩ := onto _ x
  simp only [mask_raw]
  refine (broadcast_raw u hu i (fun n w j => if j ∈ s then f n w j else 0)).trans ?_
  rw [← (realize (model I u hu)).map_zero]
  apply congrArg
  funext n w j
  simp [h]
  rfl

theorem assemble (x : I → V I u hu) (hx : ∀ i, B i (x i) = x i) :
    ∃ y : V I u hu, ∀ i, B i y = x i := by
  refine ⟨∑ i, mask u hu {i} (x i),fun i => ?_⟩
  rw [map_sum,Finset.sum_eq_single i,at_mask u hu _ (Finset.mem_singleton_self _),hx]
  · intro j _ h
    exact off_mask u hu _ (by simpa using Ne.symm h)
  simp

theorem ext_broadcast {x y : V I u hu} (h : ∀ i, B i x = B i y) : x = y := by
  apply sub_eq_zero.mp
  apply separate u hu
  intro i
  rw [map_sub,h i,sub_self]

theorem all_components (n : ℕ) [Module ℚ (V (Copies n) u hu)]
    {J : Type} [Fintype J] {P : Set (J → V (Copies n) u hu)}
    (hp : (shared n u hu).has P) (v : J → V (Copies n) u hu) :
    v ∈ P ↔ ∀ i : Copies n, B i ∘ v ∈ P := by
  refine ⟨fun h _ => keep n u hu _ hp _ h,fun h => ?_⟩
  have ha := (raw n u hu).inside hp
  have a (s : Finset (Copies n)) : mask u hu s ∘ v ∈ P := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show mask u hu (∅ : Finset (Copies n)) ∘ v = 0 from funext fun j => empty _ _ _]
      exact (ambient _).zero ha
    | @insert i s hi ih =>
      have m : mask u hu {i} ∘ B i ∘ v ∈ P := keep n u hu _ hp _ (h i)
      have add := (ambient _).diff ha ih ((ambient _).diff ha ((ambient _).zero ha) m)
      rw [zero_sub,sub_neg_eq_add] at add
      rwa [show mask u hu (insert i s) ∘ v =
        mask u hu s ∘ v + mask u hu {i} ∘ B i ∘ v from funext fun _ => split_insert _ _ _ hi]
  have b := a Finset.univ
  rwa [show mask u hu Finset.univ ∘ v = v from funext fun j => full _ _ _] at b

#print axioms off_mask
#print axioms assemble
#print axioms ext_broadcast
#print axioms all_components

end Graviterra.Gaussian.Cycle
end

end ScalarCopiesBroadcast

section ScalarCopiesChart

/-!
# Graviterra — a simultaneous finite decomposition of the arithmetic vectors

One bijection to any positive finite power realizes every arithmetic
predicate coordinatewise. Consequently it intertwines all arithmetic
total maps. This is a statement about concrete vectors, independent
of any choice of an observed subdiagram.
-/

noncomputable section
namespace Graviterra.Hat.FiniteCopies

open Function Set ScalarTerms
variable {S : Hat.System} {E F : Type}

structure Chart (S : Hat.System) (E : Type) where
  out : Space S → E → Space S
  bij : Bijective out
  read : ∀ {J : Type} [Fintype J] {P : Set (J → Space S)}, (ambient S).alg.has P →
    ∀ v, v ∈ P ↔ ∀ i, (fun j => out (v j) i) ∈ P

namespace Chart
variable (c : Chart S E)

theorem natural (T : Space S → Space S) (h : (ambient S).alg.has (ScalarTerms.graph T))
    (x : Space S) (i : E) : c.out (T x) i = T (c.out x i) :=
  ((c.read h (ScalarLift.pair x (T x))).mp rfl i).symm

def rename (e : F ≃ E) : Chart S F where
  out x i := c.out x (e i)
  bij := by
    constructor
    · intro x y h
      apply c.bij.1
      ext j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact congrFun h i
    intro y
    obtain ⟨x,h⟩ := c.bij.2 (y ∘ e.symm)
    exact ⟨x,funext fun i => (congrFun h (e i)).trans (congrArg y (e.symm_apply_apply _))⟩
  read h v := by
    rw [c.read h v]
    exact ⟨fun a i => a (e i),fun a j => by obtain ⟨i,rfl⟩ := e.surjective j; exact a i⟩

def single [Nonempty E] [Subsingleton E] (S : Hat.System) : Chart S E where
  out x _ := x
  bij := by
    let i : E := Classical.arbitrary _
    exact ⟨fun _ _ h => congrFun h i,fun y => ⟨y i,funext fun j => congrArg y (Subsingleton.elim _ _)⟩⟩
  read _ _ := ⟨fun h _ => h,fun h => h (Classical.arbitrary E)⟩

def extend (g : Space S ≃ Space S × Space S)
    (ok : ∀ {J : Type} [Fintype J] {P : Set (J → Space S)}, (ambient S).alg.has P →
      ∀ v, v ∈ P ↔ ScalarExchange.onBoth P (g ∘ v)) : Chart S (Option E) where
  out x i := i.elim (g x).1 (c.out (g x).2)
  bij := by
    constructor
    · intro x y h
      exact g.injective (Prod.ext (congrFun h none)
        (c.bij.1 (funext fun i => congrFun h (some i))))
    intro y
    obtain ⟨x,hx⟩ := c.bij.2 (y ∘ some)
    obtain ⟨u,hu⟩ := g.surjective (y none,x)
    refine ⟨u,?_⟩
    funext i
    change i.elim (g u).1 (c.out (g u).2) = _
    rw [hu]
    cases i with
    | none => rfl
    | some i => exact congrFun hx i
  read h v := by
    rw [ok h v,ScalarExchange.onBoth,c.read h (Prod.snd ∘ g ∘ v)]
    refine ⟨?_,fun a => ⟨a none,fun i => a (some i)⟩⟩
    rintro ⟨a,b⟩ (_|i)
    · exact a
    exact b i

end Chart

theorem charts (S : Hat.System) [Module ℚ (Space S)] (E : Type) [Fintype E] :
    Nonempty E → Nonempty (Chart S E) := by
  obtain ⟨g,hg⟩ := Hat.double S
  refine Fintype.induction_empty_option
    (P := fun A [_] => Nonempty A → Nonempty (Chart S A)) ?_ ?_ ?_ E
  · intro A B _ e ih ne
    exact ⟨(Classical.choice (ih (ne.map e.symm))).rename e.symm⟩
  · rintro ⟨x⟩; exact x.elim
  intro A _ ih _
  cases isEmpty_or_nonempty A with
  | inl empty =>
    let : Subsingleton (Option A) := ⟨by rintro (_|x) (_|y) <;> first | rfl | exact isEmptyElim x | exact isEmptyElim y⟩
    exact ⟨Chart.single S⟩
  | inr ne =>
    exact ⟨(Classical.choice (ih ne)).extend g.toEquiv hg⟩

#print axioms Chart.natural
#print axioms Chart.rename
#print axioms Chart.extend
#print axioms charts

end Graviterra.Hat.FiniteCopies
end

end ScalarCopiesChart

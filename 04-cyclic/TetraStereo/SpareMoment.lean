module
public import TetraStereo.Polar
public import TetraStereo.Roots
public import TetraStereo.Sign
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Graviterra · Attaining the spare-capacity vertex count
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Begin with the polynomial g whose roots are the first d integer nodes.
Each nonnegative supporting polynomial is normalized using its leading
coefficient and values at these nodes. The normalized values form a
vertex of the dual. Their ratios come from integral measurements.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Facets
open Finset
open scoped Classical Polynomial
open Polynomial (C X)
variable {D : Type} [Fintype D] {d k p : ℕ}

namespace Spare

def g (d : ℕ) : ℝ[X] := ∏ j ∈ range d, (X - C (j:ℝ))


lemma g_degree (d : ℕ) : (g d).natDegree = d := by
  unfold g
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card,card_range]

lemma g_top (d : ℕ) : (g d).coeff d = 1 := by
  have m : (g d).Monic := Polynomial.monic_prod_X_sub_C (fun j : ℕ => (j:ℝ)) (range d)
  simpa only [Polynomial.Monic,Polynomial.leadingCoeff,g_degree] using m

lemma g_zero {t : ℕ} (ht : t < d) : (g d).eval (t:ℝ) = 0 := by
  rw [g,Polynomial.eval_prod]
  apply prod_eq_zero (mem_range.mpr ht)
  simp


lemma g_pos {t : ℕ} (ht : d ≤ t) : 0 < (g d).eval (t:ℝ) := by
  rw [g,Polynomial.eval_prod]
  apply prod_pos
  intro j hj
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact sub_pos.mpr (Nat.cast_lt.mpr ((mem_range.mp hj).trans_le ht))

def omitAt (j : Fin d) : ℝ[X] := ∏ r ∈ (range d).erase j.val, (X - C (r:ℝ))

def ell (j : Fin d) : ℝ[X] := C ((omitAt j).eval (j.val:ℝ))⁻¹ * omitAt j

lemma denominator (j : Fin d) : 1 ≤ |(omitAt j).eval (j.val:ℝ)| := by
  rw [omitAt,Polynomial.eval_prod,Finset.abs_prod]
  apply Finset.one_le_prod₀
  intro r hr
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rcases lt_or_gt_of_ne (mem_erase.mp hr).1 with h|h
  · have le : (r:ℝ)+1 ≤ j.val := by exact_mod_cast h
    linarith [le_abs_self ((j.val:ℝ)-r)]
  have le : (j.val:ℝ)+1 ≤ r := by exact_mod_cast h
  linarith [neg_le_abs ((j.val:ℝ)-r)]

lemma ell_deg (j : Fin d) : (ell j).natDegree < d := by
  apply lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
  rw [omitAt,Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  exact (card_erase_lt_of_mem (mem_range.mpr j.isLt)).trans_eq (card_range _)

lemma ell_eval (j i : Fin d) :
    (ell j).eval (i.val:ℝ) = if i = j then 1 else 0 := by
  rw [ell,Polynomial.eval_mul,Polynomial.eval_C]
  by_cases h : i = j
  · subst i
    have ne := abs_pos.mp (zero_lt_one.trans_le (denominator j))
    rw [ite_eq_left rfl,inv_mul_cancel₀ ne]
  have z : (omitAt j).eval (i.val:ℝ) = 0 := by
    rw [omitAt,Polynomial.eval_prod]
    apply prod_eq_zero (mem_erase.mpr ⟨fun e => h (Fin.ext e),mem_range.mpr i.isLt⟩)
    simp
  rw [ite_eq_right h,z,mul_zero]

lemma ell_bound (j : Fin d) {t : ℕ} (ht : d ≤ t) :
    (ell j).eval (t:ℝ) / (g d).eval (t:ℝ) ≤ 1 := by
  have big : (1:ℝ) ≤ t - j.val := by
    have l : (j.val:ℝ)+1 ≤ t := by exact_mod_cast j.isLt.trans_le ht
    linarith
  have gform : (g d).eval (t:ℝ) = (t-j.val:ℝ) * (omitAt j).eval (t:ℝ) := by
    have e : g d = (X-C (j.val:ℝ)) * omitAt j :=
      (mul_prod_erase (range d) (fun r => X-C (r:ℝ)) (mem_range.mpr j.isLt)).symm
    rw [e,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have b := g_pos ht
  rw [div_le_one b,ell,Polynomial.eval_mul,Polynomial.eval_C,gform]
  rw [gform] at b
  have le : ((omitAt j).eval (j.val:ℝ))⁻¹ ≤ 1 := by
    have a := inv_le_one_of_one_le₀ (denominator j)
    rw [← abs_inv] at a
    exact (le_abs_self _).trans a
  exact mul_le_mul_of_nonneg_right (le.trans big)
    (pos_of_mul_pos_right b (by linarith)).le

def profile (e : D ≃ Fin d) (t : ℕ) (j : D) : ℝ :=
  2 - (ell (e j)).eval (t:ℝ) / (g d).eval (t:ℝ)

def family (e : D ≃ Fin d) (k : ℕ) : Finset (D → ℝ) :=
  (range k).image fun i => profile e (d+i)

def shape (e : D ≃ Fin d) (y : D → ℝ) : ℝ[X] :=
  C (1-2 * ∑ j, y j) * g d + ∑ j, C (y j) * ell (e j)

lemma shape_at (e : D ≃ Fin d) (y : D → ℝ) (i : D) :
    (shape e y).eval ((e i).val:ℝ) = y i := by
  simp only [shape,Polynomial.eval_add,Polynomial.eval_mul,g_zero (e i).isLt,
    mul_zero,zero_add,Polynomial.eval_finsetSum,Polynomial.eval_C,ell_eval,e.injective.eq_iff]
  simp

lemma shape_degree (e : D ≃ Fin d) (y : D → ℝ) : (shape e y).natDegree ≤ d := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (g_degree d).le) ?_)
  exact Polynomial.natDegree_sum_le_of_forall_le _ _
    (fun j _ => (Polynomial.natDegree_C_mul_le _ _).trans (ell_deg (e j)).le)

lemma shape_top (e : D ≃ Fin d) (y : D → ℝ) : (shape e y).coeff d = 1-2 * ∑ j, y j := by
  rw [shape,Polynomial.coeff_add,Polynomial.coeff_C_mul,g_top,mul_one,Polynomial.finsetSum_coeff]
  have z (j : D) : (C (y j) * ell (e j)).coeff d = 0 := by
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_eq_zero_of_natDegree_lt (ell_deg _),mul_zero]
  rw [sum_eq_zero (fun j _ => z j),add_zero]


def norm (e : D ≃ Fin d) (f : ℝ[X]) := f.coeff d + 2 * ∑ j, f.eval ((e j).val:ℝ)

lemma norm_mul (e : D ≃ Fin d) (a : ℝ) (f : ℝ[X]) : norm e (C a * f) = a * norm e f := by
  simp only [norm,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.coeff_C_mul,← mul_sum]
  ring

lemma norm_shape (e : D ≃ Fin d) (y : D → ℝ) : norm e (shape e y) = 1 := by
  simp only [norm,shape_top,shape_at]
  ring

lemma shape_inj (e : D ≃ Fin d) : Function.Injective (shape e) := by
  intro x y eq
  ext i
  rw [← shape_at e x i,← shape_at e y i,eq]

lemma eval_at (e : D ≃ Fin d) (y : D → ℝ) {t : ℕ} (ht : d ≤ t) :
    (shape e y).eval (t:ℝ) = (g d).eval (t:ℝ) * (1 - Polar.pair (profile e t) y) := by
  have eq : (g d).eval (t:ℝ) * Polar.pair (profile e t) y =
      (g d).eval (t:ℝ) * (2 * ∑ j, y j) - ∑ j, y j * (ell (e j)).eval (t:ℝ) := by
    simp only [Polar.pair,profile,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j _
    have := g_pos ht
    field_simp
  rw [shape,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_finsetSum,
    mul_sub,eq]
  simp only [Polynomial.eval_mul,Polynomial.eval_C]
  ring

lemma dual_iff (e : D ≃ Fin d) (y : D → ℝ) :
    y ∈ Polar.dual (family e k) 0 ↔
    ∀ t ∈ range (k+d), 0 ≤ (shape e y).eval (t:ℝ) := by
  constructor
  · intro hy t ht
    rcases lt_or_ge t d with l|l
    · obtain ⟨i,hi⟩ := e.surjective ⟨t,l⟩
      have u := shape_at e y i
      rw [hi] at u
      exact u.symm ▸ hy.1 i
    have mem : profile e t ∈ family e k :=
      mem_image.mpr ⟨t-d,mem_range.mpr (by have := mem_range.mp ht;omega),by
        rw [Nat.add_sub_of_le l]⟩
    have le := hy.2 _ mem
    rw [sub_zero] at le
    rw [eval_at e _ l]
    exact mul_nonneg (g_pos l).le (sub_nonneg.mpr le)
  intro good
  constructor
  · intro i
    rw [← shape_at e y i]
    exact good _ (mem_range.mpr (by have := (e i).isLt;omega))
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have h := good (d+i) (mem_range.mpr (by have := mem_range.mp hi;omega))
  rw [eval_at _ _ (Nat.le_add_right _ _)] at h
  rw [sub_zero]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (g_pos (Nat.le_add_right _ _)))

lemma affine (e : D ≃ Fin d) {y v : D → ℝ} {a b : ℝ} (ab : a+b=1) (t : ℕ) :
    (shape e (a•y + b•v)).eval (t:ℝ) =
      a * (shape e y).eval (t:ℝ) + b * (shape e v).eval (t:ℝ) := by
  simp only [shape,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_finsetSum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
    add_mul,mul_assoc]
  rw [show b = 1-a by linarith]
  ring

lemma root_bound {S : Finset ℕ} {f : ℝ[X]} (size : S.card = d)
    (vanish : ∀ t ∈ S, f.eval (t : ℝ) = 0) (nz : f ≠ 0) : d ≤ f.natDegree := by
  let Z := S.image (fun i : ℕ => (i:ℝ))
  have inj : Function.Injective (fun i : ℕ => (i:ℝ)) := Nat.cast_injective
  have card : Z.card = d := (card_image_of_injective _ inj).trans size
  have roots : Z.val ⊆ f.roots := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ Z from hx)
    exact (Polynomial.mem_roots nz).mpr (vanish i hi)
  exact card.symm.trans_le (Polynomial.card_le_degree_of_subset_roots roots)

lemma unique_norm (e : D ≃ Fin d) {S : Finset ℕ} {f k : ℝ[X]} (size : S.card = d)
    (df : f.natDegree ≤ d) (dk : k.natDegree ≤ d)
    (nf : norm e f = 1) (nk : norm e k = 1)
    (vf : ∀ t ∈ S, f.eval (t:ℝ) = 0) (vk : ∀ t ∈ S, k.eval (t:ℝ) = 0) :
    f = k := by
  have nz : f ≠ 0 := by
    intro zero
    simp [zero,norm] at nf
  have deg := le_antisymm df (root_bound size vf nz)
  have top : f.coeff d ≠ 0 := by
    rw [← deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr nz
  have eq : C (k.coeff d) * f = C (f.coeff d) * k := by
    let z := C (k.coeff d) * f - C (f.coeff d) * k
    have dz : z.natDegree ≤ d := (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans df) ((Polynomial.natDegree_C_mul_le _ _).trans dk))
    have vz : ∀ t ∈ S, z.eval (t:ℝ) = 0 := by
      intro t ht
      simp [z,vf _ ht,vk _ ht]
    apply sub_eq_zero.mp
    by_contra n
    have ne : z.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr n
    have same := le_antisymm dz (root_bound size vz n)
    apply ne
    rw [Polynomial.leadingCoeff,same]
    simp [z,mul_comm]
  have c := congrArg (norm e) eq
  rw [norm_mul,norm_mul,nf,nk,mul_one,mul_one] at c
  rw [c] at eq
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr top) eq


lemma reconstruct (e : D ≃ Fin d) {f : ℝ[X]} (degree : f.natDegree ≤ d) (n : norm e f = 1) :
    shape e (fun i => f.eval ((e i).val:ℝ)) = f := by
  let y := fun i => f.eval ((e i).val:ℝ)
  let z := shape e y - f
  have dz : z.natDegree ≤ d := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (shape_degree e y) degree)
  have van : ∀ t ∈ range d, z.eval (t:ℝ) = 0 := by
    intro t ht
    obtain ⟨i,hi⟩ := e.surjective ⟨t,mem_range.mp ht⟩
    have hit := shape_at e y i
    unfold y at hit
    rw [hi] at hit
    rw [show z = _ from rfl,Polynomial.eval_sub]
    exact sub_eq_zero.mpr hit
  apply sub_eq_zero.mp
  by_contra nz
  have deg := le_antisymm dz (root_bound (card_range d) van nz)
  have top := Polynomial.leadingCoeff_ne_zero.mpr (show z ≠ 0 from nz)
  apply top
  rw [Polynomial.leadingCoeff,deg,show z = _ from rfl,Polynomial.coeff_sub,shape_top]
  unfold norm at n
  unfold y
  linarith

lemma vertex (e : D ≃ Fin d) {S : Finset ℕ} (size : S.card = d) (sub : S ⊆ range (k+d))
    {y : D → ℝ} (hy : y ∈ Polar.dual (family e k) 0)
    (hit : ∀ t ∈ S, (shape e y).eval (t:ℝ) = 0) :
    y ∈ (Polar.dual (family e k) 0).extremePoints ℝ := by
  refine ⟨hy,?_⟩
  rintro x hx v hv ⟨a,b,pa,pb,ab,eq⟩
  apply shape_inj e
  refine unique_norm e size (shape_degree _ _) (shape_degree _ _) (norm_shape _ _)
    (norm_shape _ _) ?_ hit
  intro t ht
  have h := hit t ht
  rw [← eq,affine e ab] at h
  have u := (dual_iff e x).mp hx t (sub ht)
  have w := (dual_iff e v).mp hv t (sub ht)
  exact (u.eq_or_lt.resolve_right fun lt => by
    linarith only [h,mul_pos pa lt,mul_nonneg pb.le w]).symm

lemma natural {S : Finset ℕ} {s : ℝ} (sign : s = 1 ∨ s = -1) (i : ℕ)
    (nn : 0 ≤ s * ∏ n ∈ S, ((i:ℝ)-n)) :
    ∃ w : ℕ, (w:ℝ) = s * ∏ n ∈ S, ((i:ℝ)-n) := by
  refine ⟨∏ n ∈ S, ((i:ℤ) - n).natAbs,?_⟩
  have unit : |s| = 1 := by rcases sign with rfl|rfl <;> simp
  rw [← abs_of_nonneg nn,abs_mul,unit,one_mul,Finset.abs_prod,Nat.cast_prod]
  apply prod_congr rfl
  intro n _
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

lemma measured (e : D ≃ Fin d) {S : Finset ℕ} (size : S.card = d)
    (sub : S ⊆ range (k+d)) (omitFirst : S ≠ range d)
    {y : D → ℝ} (hy : y ∈ Polar.dual (family e k) 0)
    (hit : ∀ t ∈ S, (shape e y).eval (t:ℝ) = 0)
    (w : D → ℕ) {L : ℝ} (pos : 0 < L) (val : ∀ j, y j = w j / L)
    {H : (D → ℕ) → ℝ} (data : Capacity.covers H Set.univ (family e k)) :
    w ≠ 0 ∧ y = Polar.scaled H 0 w := by
  have notsub : ¬ S ⊆ range d := fun h =>
    omitFirst (eq_of_subset_of_card_le h ((card_range d).trans size.symm).le)
  obtain ⟨t,ht,out⟩ := not_subset.mp notsub
  have dt : d ≤ t := le_of_not_gt (fun lt => out (mem_range.mpr lt))
  have mem : profile e t ∈ family e k := mem_image.mpr
    ⟨t-d,mem_range.mpr (by have := mem_range.mp (sub ht);omega),by rw [Nat.add_sub_of_le dt]⟩
  have h := hit t ht
  rw [eval_at e _ dt,mul_eq_zero,or_iff_right (g_pos dt).ne',sub_eq_zero] at h
  have pair (a) : Polar.pair a y = Capacity.eval a w / L := by
    simp only [Polar.pair,Capacity.eval,val,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [pair,eq_div_iff pos.ne',one_mul] at h
  have height : H w = L := by
    apply le_antisymm _ (h.trans_le (data.1 _ mem w trivial))
    obtain ⟨a,ha,eq⟩ := data.2 w trivial
    have t := hy.2 a ha
    rw [sub_zero,pair,eq,div_le_one pos] at t
    exact t
  refine ⟨?_,?_⟩
  · intro zero
    simp [zero,Capacity.eval] at h
    exact pos.ne h.symm
  ext i
  simp [Polar.scaled,val,height,Capacity.eval]


lemma realize (e : D ≃ Fin d) {S : Finset ℕ} (size : S.card = d)
    (sub : S ⊆ range (k+d)) (omitFirst : S ≠ range d)
    (par : ∀ a ∈ range (k+d), a ∉ S → ∀ b ∈ range (k+d), b ∉ S →
      (S.filter (a < ·)).card % 2 = (S.filter (b < ·)).card % 2)
    {H : (D → ℕ) → ℝ} (data : Capacity.covers H Set.univ (family e k)) :
    ∃ y ∈ (Polar.dual (family e k) 0).extremePoints ℝ,
      (∀ t : ℕ, (shape e y).eval (t:ℝ) = 0 ↔ t ∈ S) ∧ y ≠ 0 ∧
      ∃ w : D → ℕ, w ≠ 0 ∧ y = Polar.scaled H 0 w := by
  obtain ⟨s,sign,nn⟩ := Sign.signs par
  obtain ⟨f,deg,lead,roots,val,margin⟩ := Sign.polynomial sign nn
  have df := deg.trans size
  have good (t) (ht : t ∈ range (k+d)) : 0 ≤ f.eval (t:ℝ) := (nn _ ht).trans_eq (val _).symm
  obtain ⟨u,hu,out⟩ := not_subset.mp (show ¬range d ⊆ S from fun h =>
    omitFirst (eq_of_subset_of_card_le h (size.trans (card_range d).symm).le).symm)
  obtain ⟨i,hi⟩ := e.surjective ⟨u,mem_range.mp hu⟩
  have before (j : D) : (e j).val ∈ range (k+d) := mem_range.mpr (by have := (e j).isLt;omega)
  have ge : 1 ≤ f.eval ((e i).val:ℝ) := by
    rw [hi]
    exact margin u (range_mono (by omega) hu) out
  have pos : 0 < norm e f := by
    have n := ge.trans (single_le_sum (s := univ)
      (f := fun j => f.eval ((e j).val:ℝ)) (fun j _ => good _ (before j)) (mem_univ i))
    have l : -1 ≤ f.coeff d := by
      have c : f.coeff d = s := by rw [← df]; exact lead
      rw [c]
      rcases sign with rfl|rfl <;> norm_num
    unfold norm
    linarith
  let L := norm e f
  let b := C L⁻¹ * f
  have db : b.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans df.le
  have nb : norm e b = 1 := by unfold b L; rw [norm_mul,inv_mul_cancel₀ pos.ne']
  let y := fun j => b.eval ((e j).val:ℝ)
  have eval (t : ℕ) : (shape e y).eval (t:ℝ) = f.eval (t:ℝ) / L := by
    rw [show shape e y = b from reconstruct e db nb]
    unfold b
    rw [Polynomial.eval_mul,Polynomial.eval_C,div_eq_inv_mul]
  have eq (t : ℕ) : (shape e y).eval (t:ℝ) = 0 ↔ t ∈ S := by
    rw [eval,div_eq_zero_iff,or_iff_left (show L ≠ 0 from pos.ne'),roots]
  have feasible := (dual_iff (k := k) e y).mpr (fun t ht =>
    (div_nonneg (good t ht) pos.le).trans_eq (eval t).symm)
  have hit (t) (ht : t ∈ S) := (eq t).mpr ht
  refine ⟨y,vertex e size sub feasible hit,eq,?_,?_⟩
  · have p : 0 < y i := by
      rw [← shape_at e y i,eval]
      exact div_pos (zero_lt_one.trans_le ge) pos
    exact fun h => p.ne' (congrFun h i)
  choose w hw using fun j => natural sign _ (nn _ (before j))
  refine ⟨w,measured e size sub omitFirst feasible hit w pos ?_ data⟩
  intro j
  rw [← shape_at e y j,eval,val,hw]

end Spare

open Spare Cyclic Capacity

theorem attain (D : Type) [Fintype D] [Nontrivial D] (k : ℕ) (hk : 0 < k) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (V : Finset (D → ℝ)),
      A.card ≤ k ∧ (∀ a ∈ A, ∀ j, 0 < a j) ∧ covers H Set.univ A ∧
      V.card = F (Fintype.card D) (k+Fintype.card D) ∧
      (V : Set _) ⊆ (Polar.dual A 0).extremePoints ℝ ∧
      ∀ v ∈ V, v ≠ 0 → ∃ p : D → ℕ, p ≠ 0 ∧ v = Polar.scaled H 0 p := by
  let d := Fintype.card D
  have hd : 2 ≤ d := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  let e := Fintype.equivFin D
  let A := family e k
  have ne : A.Nonempty := (show (range k).Nonempty from ⟨0,mem_range.mpr hk⟩).image _
  choose a mem top using fun w : D → ℕ => exists_max_image A (fun x => eval x w) ne
  let H := fun w => eval (a w) w
  have data : covers H Set.univ A := ⟨fun x hx w _ => top w x hx,fun w _ => ⟨_,mem w,rfl⟩⟩
  have large : 1 ≤ F d (k+d) := le_trans (by omega) (count_lower hd (by omega))
  let I := Fin (F d (k+d) - 1)
  obtain ⟨R,inj,size,sub,omitFirst,par⟩ :=
    patterns (I := I) d (k+d) hd (by omega) (by rw [Fintype.card_fin];omega)
  choose x vertex roots nz words using fun i =>
    Spare.realize e (size i) (sub i) (omitFirst i) (par i) data
  have distinct : Function.Injective x := by
    intro i j eq
    apply inj
    ext t
    rw [← roots i,eq,roots j]
  have out : (0 : D → ℝ) ∉ univ.image x := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact nz i hi
  refine ⟨A,H,insert 0 (univ.image x),card_image_le.trans (card_range _).le,?_,data,?_,?_,?_⟩
  · intro z hz j
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact sub_pos.mpr ((ell_bound (e j) (Nat.le_add_right _ i)).trans_lt (by norm_num))
  · rw [card_insert_of_notMem out,card_image_of_injective _ distinct,card_univ,Fintype.card_fin]
    exact Nat.sub_add_cancel large
  · intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact Polar.origin _ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact vertex i
  intro v hv nv
  obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_insert.mp hv).resolve_left nv)
  exact words i

end Graviterra.Facets
end

module
public import TetraStereo.Vertices
public import TetraStereo.Sign
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Graviterra · Integer moments realizing prescribed vertex patterns
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Begin with the polynomial g whose roots are the first d integer nodes.
Changing the basis by adding nonnegative multiples of g produces integral
measurement rows. A single normalization then converts signed polynomials
with d prescribed roots to feasible vertices of one common system.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset
open scoped Classical Polynomial
open Polynomial (C X)
variable {I D : Type} [Fintype I] [Fintype D] {d p : ℕ}

namespace Moment

def g (d : ℕ) : ℝ[X] := ∏ j ∈ range d, (X - C (j:ℝ))

def h (d t : ℕ) : ℕ := ∏ j ∈ range d, (t-j)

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

lemma g_eval (d t : ℕ) : (g d).eval (t:ℝ) = h d t := by
  rcases lt_or_ge t d with ht|ht
  · rw [g_zero ht,show h d t = 0 from prod_eq_zero (mem_range.mpr ht) (Nat.sub_self t)]
    simp
  rw [g,Polynomial.eval_prod,h,Nat.cast_prod]
  apply prod_congr rfl
  intro j hj
  have l := (mem_range.mp hj).le.trans ht
  simp [Nat.cast_sub l]

def low (e : D ≃ Fin d) (x : D → ℝ) : ℝ[X] :=
  ∑ i, C (x i) * X ^ (e i).val

lemma low_coeff (e : D ≃ Fin d) (x : D → ℝ) (i : D) :
    (low e x).coeff (e i).val = x i := by
  simp only [low,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Fin.val_inj,e.injective.eq_iff]
  simp

lemma low_high (e : D ≃ Fin d) (x : D → ℝ) {n : ℕ} (hn : d ≤ n) :
    (low e x).coeff n = 0 := by
  rw [low,Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun i _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right ((e i).isLt.trans_le hn).ne']

lemma low_degree (e : D ≃ Fin d) (x : D → ℝ) : (low e x).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun _ lt => low_high e x lt.le)

lemma low_eval (e : D ≃ Fin d) (x : D → ℝ) (t : ℕ) :
    (low e x).eval (t:ℝ) = ∑ i, (t:ℝ) ^ (e i).val * x i := by
  simp only [low,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  apply sum_congr rfl
  intro i _
  ring

def mass (d : ℕ) (f : ℝ[X]) := 2 * ∑ r ∈ range d, f.eval (r:ℝ)

def norm (d : ℕ) (f : ℝ[X]) : ℝ := mass d f - f.coeff d

def slack (e : D ≃ Fin d) (x : D → ℝ) : ℝ[X] :=
  C (-(1 + mass d (low e x))) * g d - low e x

lemma slack_top (e : D ≃ Fin d) (x : D → ℝ) :
    (slack e x).coeff d = -(1 + mass d (low e x)) := by
  rw [slack,Polynomial.coeff_sub,Polynomial.coeff_C_mul,g_top,low_high e x le_rfl,mul_one,sub_zero]

lemma slack_degree (e : D ≃ Fin d) (x : D → ℝ) : (slack e x).natDegree ≤ d := by
  refine Polynomial.natDegree_sub_le _ _ |>.trans ?_
  exact max_le ((Polynomial.natDegree_C_mul_le _ _).trans (g_degree d).le) (low_degree e x)

lemma mass_drop (a : ℝ) (f : ℝ[X]) : mass d (C a * g d - f) = -mass d f := by
  unfold mass
  rw [← mul_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [Polynomial.eval_sub,Polynomial.eval_mul,g_zero (mem_range.mp hr),mul_zero,zero_sub]

lemma slack_norm (e : D ≃ Fin d) (x : D → ℝ) : norm d (slack e x) = 1 := by
  rw [norm,slack_top,slack,mass_drop]
  ring


lemma slack_injective (e : D ≃ Fin d) : Function.Injective (slack e) := by
  intro x y eq
  have top := congrArg (fun z : ℝ[X] => z.coeff d) eq
  change (slack e x).coeff d = (slack e y).coeff d at top
  rw [slack_top,slack_top] at top
  rw [slack,slack,top] at eq
  have h : low e x = low e y := by linear_combination -eq
  ext i
  exact (low_coeff e x i).symm.trans ((congrArg (fun f : ℝ[X] => f.coeff (e i).val) h).trans
    (low_coeff e y i))

lemma realize (e : D ≃ Fin d) {f : ℝ[X]} (deg : f.natDegree ≤ d) (n : norm d f = 1) :
    ∃ x, slack e x = f := by
  let P := C (f.coeff d) * g d - f
  let x := fun i => P.coeff (e i).val
  have eq : low e x = P := by
    ext j
    rcases lt_trichotomy j d with lt|rfl|gt
    · obtain ⟨i,hi⟩ := e.surjective ⟨j,lt⟩
      have v := congrArg Fin.val hi
      change (e i).val = j at v
      rw [← v,low_coeff]
    · rw [low_high e x le_rfl]
      simp [P,Polynomial.coeff_C_mul,g_top]
    rw [low_high e x gt.le]
    simp [P,Polynomial.coeff_C_mul,Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt gt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((g_degree d).trans_lt gt)]
  have t : -(1 + mass d P) = f.coeff d := by
    unfold P
    rw [mass_drop]
    unfold norm at n
    linarith
  exact ⟨x,by rw [slack,eq,t];unfold P; abel⟩

def row (e : D ≃ Fin d) (t : ℕ) (i : D) : ℕ :=
  t ^ (e i).val + 2 * h d t * ∑ r ∈ range d, r ^ (e i).val

def height (e : D ≃ Fin d) (hd : 0 < d) (w : D → ℕ) : ℝ :=
  -(((w (e.symm ⟨0,hd⟩) : ℝ)-1)/(2*d))

omit [Fintype D] in
lemma value (e : D ≃ Fin d) (hd : 0 < d) (t : ℕ) :
    height e hd (row e t) = -(h d t:ℝ) := by
  simp [height,row]
  field_simp

lemma evaluate (e : D ≃ Fin d) (hd : 0 < d) (x : D → ℝ) (t : ℕ) :
    (slack e x).eval (t:ℝ) = height e hd (row e t) - Capacity.eval x (row e t) := by
  have eq : Capacity.eval x (row e t) =
      (low e x).eval (t:ℝ) + h d t * mass d (low e x) := by
    simp only [Capacity.eval,row,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sum,add_mul,sum_add_distrib,mass,low_eval]
    congr 1
    rw [sum_comm]
    simp only [mul_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro r _
    ring
  rw [value,eq,slack,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,g_eval]
  ring


lemma norm_mul (a : ℝ) (f : ℝ[X]) : norm d (C a * f) = a * norm d f := by
  simp only [norm,mass,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.coeff_C_mul,
    ← mul_sum]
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

lemma unique_norm {S : Finset ℕ} {f k : ℝ[X]} (size : S.card = d)
    (df : f.natDegree ≤ d) (dk : k.natDegree ≤ d)
    (nf : norm d f = 1) (nk : norm d k = 1)
    (vf : ∀ t ∈ S, f.eval (t:ℝ) = 0) (vk : ∀ t ∈ S, k.eval (t:ℝ) = 0) :
    f = k := by
  have nz : f ≠ 0 := by
    intro zero
    simp [zero,norm,mass] at nf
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
  have c := congrArg (norm d) eq
  rw [norm_mul,norm_mul,nf,nk,mul_one,mul_one] at c
  rw [c] at eq
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr top) eq

lemma vertex (e : D ≃ Fin d) (hd : 0 < d) {S : Finset ℕ} (size : S.card = d)
    (sub : S ⊆ range p) {x : D → ℝ}
    (ok : ∀ t ∈ range p, 0 ≤ (slack e x).eval (t:ℝ))
    (hit : ∀ t ∈ S, (slack e x).eval (t:ℝ) = 0) :
    x ∈ ({u : D → ℝ | ∀ w ∈ (range p).image (row e), Capacity.eval u w ≤ height e hd w} :
      Set _).extremePoints ℝ := by
  constructor
  · intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    exact sub_nonneg.mp ((evaluate e hd x t) ▸ ok t ht)
  rintro z hz y hy ⟨a,b,ha,hb,ab,eq⟩
  apply slack_injective e
  refine unique_norm size (slack_degree _ _) (slack_degree _ _) (slack_norm _ _) (slack_norm _ _) ?_ hit
  intro t ht
  let w := row e t
  have mem : w ∈ (range p).image (row e) := mem_image_of_mem _ (sub ht)
  have tight := hit t ht
  rw [evaluate e hd] at tight
  have same : a * Capacity.eval z w + b * Capacity.eval y w = height e hd w := by
    rw [sub_eq_zero.mp tight,← eq]
    simp only [Capacity.eval,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  rw [evaluate e hd]
  apply sub_eq_zero.mpr
  symm
  exact (hz w mem).eq_or_lt.resolve_right fun lt => by
    linarith only [same,congrArg (· * height e hd w) ab,mul_lt_mul_of_pos_left lt ha,
      mul_le_mul_of_nonneg_left (hy w mem) hb.le]


lemma pattern (e : D ≃ Fin d) (hp : d ≤ p)
    {S : Finset ℕ} {s : ℝ} (size : S.card = d) (omitFirst : S ≠ range d)
    (sign : s = 1 ∨ s = -1) (nonneg : ∀ t ∈ range p, 0 ≤ s * ∏ n ∈ S, ((t:ℝ) - n)) :
    ∃ x : D → ℝ, (∀ t ∈ range p, 0 ≤ (slack e x).eval (t:ℝ)) ∧
      (∀ t : ℕ, (slack e x).eval (t:ℝ) = 0 ↔ t ∈ S) := by
  obtain ⟨f,deg,lead,roots,val,margin⟩ := Sign.polynomial sign nonneg
  have df := deg.trans size
  have bound (t) (ht : t ∈ range p) : 0 ≤ f.eval (t:ℝ) := (nonneg _ ht).trans_eq (val _).symm
  have pos : 0 < norm d f := by
    have misses : ¬ range d ⊆ S := fun h =>
      omitFirst (eq_of_subset_of_card_le h (size.trans (card_range d).symm).le).symm
    obtain ⟨u,hu,out⟩ := not_subset.mp misses
    have ge := (margin u (range_mono hp hu) out).trans (single_le_sum (s := range d)
      (f := fun i : ℕ => f.eval (i:ℝ)) (fun i hi => bound i (range_mono hp hi)) hu)
    have lt : f.coeff d ≤ 1 := by
      have c : f.coeff d = s := by rw [← df]; exact lead
      rw [c]
      rcases sign with rfl|rfl <;> norm_num
    unfold norm mass
    linarith
  let k := C (norm d f)⁻¹ * f
  have dk : k.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans df.le
  have nk : norm d k = 1 := by rw [show k = _ from rfl,norm_mul,inv_mul_cancel₀ pos.ne']
  obtain ⟨x,eq⟩ := realize e dk nk
  refine ⟨x,?_,?_⟩
  · intro t ht
    rw [eq,show k = _ from rfl,Polynomial.eval_mul,Polynomial.eval_C]
    exact mul_nonneg (inv_nonneg.mpr pos.le) (bound t ht)
  intro t
  rw [eq,show k = _ from rfl,Polynomial.eval_mul,Polynomial.eval_C,mul_eq_zero,
    inv_eq_zero,or_iff_right pos.ne',roots]

end Moment

open Moment

theorem moment_realization (d p : ℕ) (hd : 2 ≤ d) (hp : d ≤ p)
    (eqd : Fintype.card D = d) (R : I → Finset ℕ) (s : I → ℝ)
    (distinct : Function.Injective R) (size : ∀ i, (R i).card = d)
    (sub : ∀ i, R i ⊆ range p) (omitFirst : ∀ i, R i ≠ range d)
    (sign : ∀ i, s i = 1 ∨ s i = -1)
    (nonneg : ∀ i, ∀ t ∈ range p, 0 ≤ s i * ∏ n ∈ R i, ((t:ℝ) - n)) :
    ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧ Q.card ≤ p := by
  let e : D ≃ Fin d := Fintype.equivFinOfCardEq eqd
  have pos : 0 < d := by omega
  choose A ok roots using fun i => pattern e hp (size i) (omitFirst i) (sign i) (nonneg i)
  refine ⟨A,height e pos,(range p).image (row e),?_,?_,card_image_le.trans (card_range _).le⟩
  · intro i j eq
    apply distinct
    ext t
    rw [← roots i,← roots j,eq]
  intro i _
  exact vertex e pos (size i) (sub i) (ok i) (fun t ht => (roots i t).mpr ht)

end Graviterra.Ties
end

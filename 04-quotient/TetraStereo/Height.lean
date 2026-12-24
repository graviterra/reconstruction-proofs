module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Graviterra · Integral height in a four-dimensional simple frame

Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Height
open Finset
open scoped BigOperators
abbrev Point := Fin 4 → ℝ
def ht (x : Point) : ℝ := ∑ i, x i
def Box (x : Point) : Prop := ∀ i, 0 ≤ x i ∧ x i < 1
def part (x : Point) : Point := fun i => Int.fract (x i)
def Integral (x : Point) : Prop := ∃ k : ℤ, ht x = k
def anchor (q z : Point) : Point := fun i => ht z * q i - z i

/-- The lattice contains integer vectors. Apart from its vertices,
the unit simplex has no lattice points. The finite set H lists the
canonical representatives of its integral-height classes. -/
structure Residues (L : AddSubgroup Point) (H : Finset Point) : Prop where
  integers : ∀ v : Fin 4 → ℤ, (fun i => (v i : ℝ)) ∈ L
  empty : ∀ u ∈ L, Box u → u ≠ 0 → 1 < ht u
  classes : ∀ u, u ∈ H ↔ u ∈ L ∧ Box u ∧ Integral u

/-- The four anchors are primitive and a lattice point in their cone
using two distinct rays lies coordinatewise above the top. -/
structure Frame (L : AddSubgroup Point) (H : Finset Point) (q : Point)
    : Prop extends Residues L H where
  top : q ∈ L
  large : ∀ i, 1 < q i
  primitive : ∀ z, Box z → anchor q z ∈ L →
    ∀ i, 0 < z i → ∃ j, j ≠ i ∧ 0 < z j
  mixed : ∀ z, (∀ i, 0 ≤ z i) → anchor q z ∈ L →
    ∀ i j, i ≠ j → 0 < z i → 0 < z j → ∀ k, q k ≤ anchor q z k

variable {L : AddSubgroup Point} {H : Finset Point} {q u v : Point}

theorem part_box (x : Point) : Box (part x) := fun _ =>
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem part_mem (r : Residues L H) (hu : u ∈ L) : part u ∈ L :=
  L.sub_mem hu (r.integers fun i => ⌊u i⌋)

theorem ht_part (x : Point) : ht (part x) = ht x - (∑ i, ⌊x i⌋ : ℤ) := by
  simp only [ht,part,Int.fract,sum_sub_distrib,Int.cast_sum]

theorem ht_sub (x y : Point) : ht (x-y) = ht x - ht y := by
  simp [ht,sum_sub_distrib]

theorem ht_add (x y : Point) : ht (x+y) = ht x + ht y := by
  simp [ht,sum_add_distrib]

theorem part_zero (x : Point) (b : Box x) : part x = x :=
  funext fun i => Int.fract_eq_self.mpr (b i)

theorem class_of_integer (r : Residues L H) (hu : u ∈ L) (iu : Integral u) :
    part u ∈ H := by
  obtain ⟨n,e⟩ := iu
  refine (r.classes _).mpr ⟨part_mem r hu,part_box _,n - ∑ i, ⌊u i⌋,?_⟩
  rw [ht_part,e,Int.cast_sub]

theorem class_zero (r : Residues L H) : 0 ∈ H :=
  (r.classes _).mpr ⟨L.zero_mem, fun _ => by simp, 0, by simp [ht]⟩

theorem card_pos (r : Residues L H) : 0 < H.card :=
  Finset.card_pos.mpr ⟨0,class_zero r⟩

theorem class_sub (r : Residues L H) (hu : u ∈ H) (hv : v ∈ H) : part (u-v) ∈ H := by
  obtain ⟨a,_,n,e⟩ := (r.classes _).mp hu
  obtain ⟨b,_,m,f⟩ := (r.classes _).mp hv
  exact class_of_integer r (L.sub_mem a b) ⟨n-m,by rw [ht_sub,e,f,Int.cast_sub]⟩

theorem class_multiple (r : Residues L H) (hu : u ∈ H) (k : ℕ) : part (k • u) ∈ H := by
  obtain ⟨a,_,n,e⟩ := (r.classes _).mp hu
  refine class_of_integer r (L.nsmul_mem a k) ⟨k*n,?_⟩
  have h : ht (k • u) = (k:ℝ) * ht u := by
    simp [ht, nsmul_eq_mul, mul_sum]
  rw [h,e,Int.cast_mul,Int.cast_natCast]

theorem part_sub_cancel (b : Box u) (e : part (u-v) = 0) (c : Box v) : u = v := by
  ext i
  have eq : Int.fract (u i) = Int.fract (v i) := by
    obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp
      (show Int.fract (u i - v i) = 0 from congrFun e i)
    exact Int.fract_eq_fract.mpr ⟨z,hz.symm⟩
  rwa [Int.fract_eq_self.mpr (b i),Int.fract_eq_self.mpr (c i)] at eq

/-- Emptiness of the deficit simplex forces both a nonzero integral-height
class and its inverse to have height two and full support. -/
theorem balance (r : Residues L H) (hu : u ∈ H) (nz : u ≠ 0) :
    ht u = 2 ∧ ∀ i, 0 < u i := by
  obtain ⟨a,b,n,e⟩ := (r.classes _).mp hu
  have hv := class_sub r (class_zero r) hu
  let v := part (0-u)
  obtain ⟨c,d,m,f⟩ := (r.classes v).mp hv
  have hv0 : v ≠ 0 := fun h => nz
    (part_sub_cancel ((r.classes _).mp (class_zero r)).2.1 h b).symm
  have un := r.empty u a b nz
  have vn := r.empty v c d hv0
  have uu : 2 ≤ ht u := by
    have hn : (1:ℤ) < n := by exact_mod_cast (show (1:ℝ) < n by linarith)
    rw [e]; exact_mod_cast (show 2 ≤ n by omega)
  have vv : 2 ≤ ht v := by
    have hm : (1:ℤ) < m := by exact_mod_cast (show (1:ℝ) < m by linarith)
    rw [f]; exact_mod_cast (show 2 ≤ m by omega)
  have ub : ∀ i, u i + v i ≤ 1 := by
    intro i
    have lo : ((-1:ℤ):ℝ) ≤ (0-u i) := by push_cast; linarith [(b i).2]
    have fl : (-1:ℤ) ≤ ⌊0-u i⌋ := Int.le_floor.mpr lo
    have fl' : (-1:ℝ) ≤ (⌊0-u i⌋ : ℝ) := by exact_mod_cast fl
    change u i + Int.fract (0-u i) ≤ 1
    rw [Int.fract];linarith
  have total : ht u + ht v ≤ 4 := by
    rw [← ht_add]
    exact (sum_le_sum fun i _ => ub i).trans (by simp)
  refine ⟨by linarith,?_⟩
  intro i
  by_contra! hn
  have uz := le_antisymm hn (b i).1
  have vz : v i = 0 := by change Int.fract (0-u i) = 0; simp [uz]
  have small : ht u + ht v < ∑ _i : Fin 4, (1:ℝ) := by
    rw [← ht_add]
    exact sum_lt_sum (fun j _ => ub j)
      ⟨i,mem_univ _,by simp [uz,vz]⟩
  simp at small
  linarith

theorem coordinate_injective (r : Residues L H) (i : Fin 4) :
    Set.InjOn (fun x : Point => x i) H := by
  intro u hu v hv hi
  have e : part (u-v) = 0 := by
    by_contra hn
    have p := (balance r (class_sub r hu hv) hn).2 i
    change u i = v i at hi
    simp [part,hi] at p
  exact part_sub_cancel ((r.classes _).mp hu).2.1 e ((r.classes _).mp hv).2.1


theorem class_add (r : Residues L H) (hu : u ∈ H) (hv : v ∈ H) : part (u+v) ∈ H := by
  obtain ⟨a,_,n,e⟩ := (r.classes _).mp hu
  obtain ⟨b,_,m,f⟩ := (r.classes _).mp hv
  exact class_of_integer r (L.add_mem a b) ⟨n+m,by rw [ht_add,e,f,Int.cast_add]⟩

/-- Translating all representatives by u permutes them. The change in their
coordinate sum therefore counts exactly the carries in that coordinate. -/
theorem carries (r : Residues L H) (hu : u ∈ H) (i : Fin 4) :
    (H.card:ℝ) * u i = (∑ v ∈ H, ⌊v i + u i⌋ : ℤ) := by
  have eq : ∑ v ∈ H, part (v+u) i = ∑ v ∈ H, v i := by
    refine sum_nbij' (fun v => part (v+u)) (fun v => part (v-u))
      (fun _ hv => class_add r hv hu) (fun _ hv => class_sub r hv hu) ?_ ?_ (fun _ _ => rfl)
    · intro v hv
      ext j
      simpa only [part,Pi.sub_apply,Pi.add_apply,Int.fract_fract_sub,
        add_sub_cancel_right] using Int.fract_eq_self.mpr (((r.classes _).mp hv).2.1 j)
    · intro v hv
      ext j
      simpa only [part,Pi.sub_apply,Pi.add_apply,Int.fract_fract_add,
        sub_add_cancel] using Int.fract_eq_self.mpr (((r.classes _).mp hv).2.1 j)
  simp only [part,Pi.add_apply,Int.fract,sum_sub_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul] at eq
  rw [Int.cast_sum]
  linarith

def digit (H : Finset Point) (i : Fin 4) (u : Point) : ℕ :=
  (∑ v ∈ H, ⌊v i + u i⌋ : ℤ).toNat

theorem digit_mul (r : Residues L H) (hu : u ∈ H) (i : Fin 4) :
    (digit H i u : ℝ) = H.card * u i := by
  rw [carries r hu]
  have nn : 0 ≤ (∑ v ∈ H, ⌊v i + u i⌋ : ℤ) := by
    apply sum_nonneg
    intro v hv
    exact Int.floor_nonneg.mpr (add_nonneg (((r.classes _).mp hv).2.1 i).1
      (((r.classes _).mp hu).2.1 i).1)
  unfold digit
  exact_mod_cast Int.toNat_of_nonneg nn

theorem digit_lt (r : Residues L H) (hu : u ∈ H) (i : Fin 4) : digit H i u < H.card := by
  have hp : 0 < (H.card:ℝ) := by exact_mod_cast card_pos r
  have le : (digit H i u : ℝ) < H.card := by
    rw [digit_mul r hu]
    exact mul_lt_of_lt_one_right hp (((r.classes _).mp hu).2.1 i).2
  exact_mod_cast le

theorem coord (r : Residues L H) (hu : u ∈ H) (i : Fin 4) :
    (digit H i u : ℝ) / H.card = u i := by
  have hp : 0 < (H.card:ℝ) := by exact_mod_cast card_pos r
  rw [digit_mul r hu, mul_div_cancel_left₀ _ hp.ne']

theorem digit_inj (r : Residues L H) (i : Fin 4) : Set.InjOn (digit H i) H := by
  intro u hu v hv e
  apply coordinate_injective r i hu hv
  change u i = v i
  rw [← coord r hu i,e,coord r hv]

theorem full_digits (r : Residues L H) (i : Fin 4) :
    H.image (digit H i) = range H.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (digit_lt r hx i)
  · rw [card_image_iff.mpr (digit_inj r i),card_range]

/-- Each coordinate displays all h fractions, once each. -/
theorem uniform (r : Residues L H) (i : Fin 4) (j : ℕ) (hj : j < H.card) :
    ∃! u ∈ H, u i = (j:ℝ) / H.card := by
  obtain ⟨x,hx,hj'⟩ := mem_image.mp (show j ∈ H.image (digit H i) by
    rw [full_digits r]; exact mem_range.mpr hj)
  have val : x i = (j:ℝ) / H.card := by rw [← hj',coord r hx]
  exact ⟨x,⟨hx,val⟩,fun _ hy => coordinate_injective r i hy.1 hx (hy.2.trans val.symm)⟩

/-- One residue generates every class by repeated addition modulo integers. -/
theorem cyclic (r : Residues L H) :
    ∃ g ∈ H, ∀ v ∈ H, ∃ k : ℕ, k < H.card ∧ v = part (k • g) := by
  by_cases hh : 1 < H.card
  · obtain ⟨g,⟨hg,eg⟩,_⟩ := uniform r 0 1 hh
    refine ⟨g,hg,?_⟩
    intro v hv
    let k := digit H 0 v
    refine ⟨k,digit_lt r hv 0,coordinate_injective r 0 hv (class_multiple r hg k) ?_⟩
    change v 0 = Int.fract ((k • g) 0)
    rw [Pi.smul_apply,nsmul_eq_mul,eg,Nat.cast_one,← mul_div_assoc,mul_one,coord r hv 0,
      Int.fract_eq_self.mpr (((r.classes _).mp hv).2.1 0)]
  · have hz := class_zero r
    refine ⟨0,hz,?_⟩
    intro v hv
    refine ⟨0,card_pos r,digit_inj r 0 hv (class_multiple r hz 0) ?_⟩
    have h1 := digit_lt r hv 0
    have h2 := digit_lt r (class_multiple r hz 0) 0
    omega

theorem hermite (r : Residues L H) (i : Fin 4) (x : ℝ) :
    ∑ u ∈ H, ⌊x + u i⌋ = ⌊(H.card:ℝ) * x⌋ := by
  rw [← Int.sum_floor_add_div]
  refine sum_nbij (digit H i) (fun _ hu => mem_range.mpr (digit_lt r hu i))
    (digit_inj r i) ?_ (fun _ hu => by rw [coord r hu])
  intro j hj
  exact mem_image.mp (show j ∈ H.image (digit H i) by rwa [full_digits r])


def m (q : Point) := ht q - 1
def t (q : Point) (i : Fin 4) := q i / m q
def support (x : Point) : Finset (Fin 4) := univ.filter fun i => 0 < x i

theorem m_large (r : Frame L H q) : 3 < m q := by
  have h : (∑ _i : Fin 4, (1:ℝ)) < ht q :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => r.large i)
  simp at h
  unfold m; linarith

theorem m_pos (r : Frame L H q) : 0 < m q := by linarith [m_large r]

theorem anchor_total (q z : Point) : ht (anchor q z) = ht z * m q := by
  simp only [anchor,ht,m,sum_sub_distrib,← mul_sum]
  ring

theorem anchor_integers (r : Frame L H q) (a : Fin 4 → ℤ) :
    anchor q (fun i => (a i : ℝ)) ∈ L := by
  have e : anchor q (fun i => (a i : ℝ)) =
      (∑ i, a i) • q - (fun i => (a i : ℝ)) := by
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply]
    simp only [anchor,ht,zsmul_eq_mul,Int.cast_sum]
  exact e.symm ▸ L.sub_mem (L.zsmul_mem r.top _) (r.integers a)

theorem anchor_sub (x y : Point) :
    anchor q (x - y) = anchor q x - anchor q y := by
  ext i
  simp only [anchor,ht_sub,Pi.sub_apply]
  ring

theorem major (r : Frame L H q) (b : Box u) (a : anchor q u ∈ L)
    (nz : u ≠ 0) : ∀ i, q i ≤ anchor q u i := by
  have p : ∃ i, 0 < u i := by
    by_contra! e
    exact nz (funext fun i => le_antisymm (e i) (b i).1)
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,ne,hj⟩ := r.primitive _ b a i hi
  exact r.mixed _ (fun i => (b i).1) a j i ne hj hi

theorem anchor_lower (r : Frame L H q) (b : Box u) (a : anchor q u ∈ L)
    (nz : u ≠ 0) : m q + 1 ≤ ht u * m q := by
  rw [← anchor_total]
  have h : ht q ≤ ht (anchor q u) := sum_le_sum (fun i _ => major r b a nz i)
  unfold m; linarith

/-- A fractional anchor combination and its reflection across their common
support both descend to the orthant. This controls the height on both sides. -/
theorem anchor_bounds (r : Frame L H q) (b : Box u) (a : anchor q u ∈ L)
    (nz : u ≠ 0) :
    (∀ i, q i ≤ anchor q u i) ∧
    1 + 1 / m q ≤ ht u ∧ ht u ≤ ((support u).card : ℝ) - 1 - 1 / m q := by
  let v : Point := fun i => if 0 < u i then 1 else 0
  have vi : anchor q v ∈ L := by
    simpa [v] using anchor_integers r (fun i => if 0 < u i then 1 else 0)
  have ht_v : ht v = ((support u).card : ℝ) := by
    simp [ht,v,support,sum_boole]
  have sub : anchor q (v-u) ∈ L := by rw [anchor_sub]; exact L.sub_mem vi a
  have box : Box (v-u) := by
    intro i
    simp only [Pi.sub_apply,v]
    split
    · constructor <;> linarith [(b i).2]
    · constructor <;> linarith [(b i).1]
  have ne : v-u ≠ 0 := by
    intro h
    apply nz
    ext i
    have k := congrFun h i
    simp only [Pi.sub_apply,Pi.zero_apply,v] at *
    split at k
    · linarith [(b i).2]
    · linarith
  have h₁ := anchor_lower r b a nz
  have h₂ := anchor_lower r box sub ne
  rw [ht_sub,ht_v] at h₂
  refine ⟨major r b a nz,?_,?_⟩
  · rw [← le_sub_iff_add_le',div_le_iff₀ (m_pos r)]
    linarith
  · rw [le_sub_comm,div_le_iff₀ (m_pos r)]
    linarith

theorem anchor_upper (r : Frame L H q) (b : Box u) (a : anchor q u ∈ L) :
    ht u * m q ≤ 3 * m q - 1 := by
  by_cases nz : u = 0
  · rw [nz,show ht 0 = 0 by simp [ht]]; linarith [m_large r]
  have le : ((support u).card : ℝ) ≤ 4 := by
    exact_mod_cast (show (support u).card ≤ 4 by
      simpa using (card_le_univ (support u)))
  have ub := (anchor_bounds r b a nz).2.2
  have d : 1 / m q ≤ 3 - ht u := by linarith
  rw [div_le_iff₀ (m_pos r)] at d
  linarith


def shift (q : Point) (n : ℤ) (u : Point) : Point := fun i => n * (2 * t q i) + u i
def carrySum (q : Point) (n : ℤ) (u : Point) : ℤ := ∑ i, ⌊shift q n u i⌋
def excess (q : Point) := ∑ i, ⌊2 * t q i⌋

theorem shift_total (r : Frame L H q) (n : ℤ) (u : Point) :
    ht (shift q n u) = 2 * (n:ℝ) + ht u + 2 * n / m q := by
  have p := (m_pos r).ne'
  have a : ht (shift q n u) = n * (2 * (ht q / m q)) + ht u := by
    simp only [shift,t,ht,sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul]
  rw [a, show ht q / m q = 1 + 1 / m q from by
    field_simp;unfold m;ring]
  ring

theorem carry_total (r : Frame L H q) (n : ℤ) (u : Point) :
    ht (part (shift q n u)) =
    2 * (n:ℝ) + ht u + 2 * n / m q - (carrySum q n u:ℝ) := by
  rw [ht_part,shift_total r]; rfl

theorem shifted_anchor (r : Frame L H q) (n : ℤ) (hu : u ∈ H) :
    anchor q (part (shift q n u)) ∈ L := by
  obtain ⟨a,_,k,e⟩ := (r.classes _).mp hu
  let j := fun i => ⌊shift q n u i⌋
  have expr : anchor q (part (shift q n u)) =
      (2*n+k-carrySum q n u) • q + (fun i => (j i:ℝ)) - u := by
    ext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
    simp only [anchor,carry_total r,e,
      zsmul_eq_mul,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    change _ - Int.fract _ = _ + (⌊shift q n u i⌋:ℝ) - u i
    rw [Int.fract]
    unfold shift t
    ring
  rw [expr]
  exact L.sub_mem (L.add_mem (L.zsmul_mem r.top _) (r.integers j)) a

theorem unit_bounds (r : Frame L H q) {k : ℤ} (hu : u ∈ H) (e : ht u = k) :
    k ≤ carrySum q 1 u ∧ carrySum q 1 u ≤ k + 1 ∧ part (shift q 1 u) ≠ 0 := by
  have p := m_pos r
  have p' := m_large r
  have f : 0 < 2 / m q := div_pos (by norm_num) p
  have g : 2 / m q < 1 := (div_lt_one p).mpr (by linarith)
  let z := part (shift q 1 u)
  let J := carrySum q 1 u
  have eq : ht z = 2 + (k:ℝ) + 2 / m q - (J:ℝ) := by
    simpa only [Int.cast_one, mul_one, e] using carry_total r 1 u
  have upper : ht z < 3 := by
    have b := anchor_upper r (part_box _) (shifted_anchor r 1 hu)
    exact (mul_lt_mul_iff_left₀ p).mp (show ht z * m q < 3 * m q by
      change ht z * m q ≤ _ at b; linarith)
  have ge : k ≤ J := by
    by_contra! hn
    have hk : (J:ℝ) + 1 ≤ k := by exact_mod_cast (show J + 1 ≤ k by omega)
    linarith
  have le : J ≤ k+2 := by
    have nn : 0 ≤ ht z := sum_nonneg (fun i _ => (part_box _ i).1)
    have h : (J:ℝ) < k + 3 := by linarith
    have : J < k+3 := by exact_mod_cast h
    omega
  have nz : z ≠ 0 := by
    intro hz
    have e' : ht z = 0 := by rw [hz];simp [ht]
    have h : (J:ℝ) ≤ k + 2 := by exact_mod_cast le
    linarith
  have lower : 1 < ht z := by
    have a := anchor_lower r (part_box _) (shifted_anchor r 1 hu) nz
    exact (mul_lt_mul_iff_left₀ p).mp (show 1 * m q < ht z * m q by linarith)
  refine ⟨ge,?_,nz⟩
  have h : (J:ℝ) < k + 2 := by linarith
  have : J < k+2 := by exact_mod_cast h
  change J ≤ _
  omega

theorem excess_cases (r : Frame L H q) : excess q = 0 ∨ excess q = 1 := by
  have h := unit_bounds r (k := 0) (class_zero r.toResidues) (by simp [ht])
  have eq : carrySum q 1 0 = excess q := by simp [carrySum,shift,excess]
  rw [eq] at h
  omega

theorem carries_two (r : Frame L H q) (hu : u ∈ H) (nz : u ≠ 0) :
    carrySum q 1 u = 2 := by
  obtain ⟨height,pos⟩ := balance r.toResidues hu nz
  have b := unit_bounds r (k := 2) hu (by simpa only [Int.cast_ofNat] using height)
  by_contra hn
  have he : carrySum q 1 u = 3 := by omega
  have lower := major r (part_box _) (shifted_anchor r 1 hu) b.2.2
  have each : ∀ i, 1 ≤ ⌊shift q 1 u i⌋ := by
    intro i
    have hi := lower i
    simp only [anchor,carry_total r 1 u,height,he,Int.cast_ofNat,Int.cast_one,mul_one,
      part,Int.fract] at hi
    have comp : u i ≤ (⌊shift q 1 u i⌋:ℝ) := by
      simp only [shift,t,Int.cast_one,one_mul,div_eq_mul_inv] at hi ⊢
      linarith
    have p : (0:ℝ) < ⌊shift q 1 u i⌋ := lt_of_lt_of_le (pos i) comp
    have p' : (0:ℤ) < ⌊shift q 1 u i⌋ := by exact_mod_cast p
    omega
  have big : (∑ _i : Fin 4, (1:ℤ)) ≤ carrySum q 1 u :=
    sum_le_sum (fun i _ => each i)
  simp [he] at big


/-- Hermite's sum identity turns the classwise carry calculation into
one evaluation on the h-fold dilate. -/
theorem carry_identity (r : Frame L H q) :
    carrySum q (H.card:ℤ) 0 = 2 * ((H.card:ℤ) - 1) + excess q := by
  classical
  calc
    _ = ∑ i, ⌊(H.card:ℝ) * (2 * t q i)⌋ := by simp [carrySum,shift]
    _ = ∑ i, ∑ x ∈ H, ⌊2 * t q i + x i⌋ :=
      sum_congr rfl fun i _ => (hermite r.toResidues i _).symm
    _ = ∑ x ∈ H, carrySum q 1 x := by rw [sum_comm];simp [carrySum,shift]
    _ = ∑ x ∈ H, (2 + if x = 0 then excess q - 2 else 0) := by
      apply sum_congr rfl
      intro x hx
      by_cases h : x = 0
      · subst x
        simp [carrySum,shift,excess]
      · simp [carries_two r hx h,h]
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left (class_zero r.toResidues)]
      ring

/-- The sharp integral-height obstruction. -/
theorem height_bound (r : Frame L H q) :
    (excess q = 0 ∨ excess q = 1) ∧
    2 * (H.card:ℝ) + 1 ≤ (1 + (excess q:ℝ)) * m q := by
  refine ⟨excess_cases r,?_⟩
  have ub := anchor_upper r (part_box _) (shifted_anchor r H.card (class_zero r.toResidues))
  rw [carry_total r,carry_identity r, show ht 0 = 0 by simp [ht]] at ub
  push_cast at ub
  have p := (m_pos r).ne'
  have e : 2 * (H.card:ℝ) / m q * m q = 2 * H.card := div_mul_cancel₀ _ p
  linarith

theorem strict_bound (r : Frame L H q) : (H.card:ℝ) < m q := by
  obtain ⟨e|e,h⟩ := height_bound r
  · rw [e,Int.cast_zero] at h; linarith [m_pos r]
  · rw [e,Int.cast_one] at h; linarith

theorem small_bound (r : Frame L H q) (small : ∀ i, q i < m q / 2) :
    (H.card:ℝ) ≤ (m q - 1) / 2 := by
  have e : excess q = 0 := by
    apply sum_eq_zero
    intro i _
    have le : 0 ≤ 2 * t q i := mul_nonneg (by norm_num) (div_nonneg
      (show 0 ≤ q i by linarith [r.large i]) (m_pos r).le)
    have lt : 2 * t q i < 1 := by
      rw [t,← mul_div_assoc,div_lt_one (m_pos r)]
      linarith [small i]
    exact Int.floor_eq_zero_iff.mpr ⟨le,lt⟩
  have h := (height_bound r).2
  rw [e,Int.cast_zero] at h
  linarith


/-- P lists all residue classes in the half-open unit cube. -/
def AllClasses (L : AddSubgroup Point) (P : Finset Point) :=
  ∀ x, x ∈ P ↔ x ∈ L ∧ Box x

/-- The sum of coordinates on L takes exactly the values in (1/b)ℤ. -/
def HeightImage (L : AddSubgroup Point) (b : ℕ) :=
  ∀ y : ℝ, (∃ x ∈ L, ht x = y) ↔ ∃ n : ℤ, y = (n:ℝ) / b

variable {P : Finset Point} {b : ℕ}

theorem height_digit (hb : 0 < b) (im : HeightImage L b) (hu : u ∈ L) :
    ∃ k : ℕ, k < b ∧ Int.fract (ht u) = (k:ℝ) / b := by
  obtain ⟨n,e⟩ := (im _).mp ⟨u,hu,rfl⟩
  have p : 0 < (b:ℝ) := by exact_mod_cast hb
  let j := n - ⌊ht u⌋ * (b:ℤ)
  have eq : Int.fract (ht u) = (j:ℝ) / b := by
    unfold j
    rw [Int.fract,Int.cast_sub,Int.cast_mul,Int.cast_natCast,e,sub_div,
      mul_div_cancel_right₀ _ p.ne']
  have lo := Int.fract_nonneg (ht u)
  have hi := Int.fract_lt_one (ht u)
  rw [eq,le_div_iff₀ p,zero_mul] at lo
  rw [eq,div_lt_one p] at hi
  have lo' : 0 ≤ j := by exact_mod_cast lo
  have hi' : j < (b:ℤ) := by exact_mod_cast hi
  refine ⟨j.toNat,by omega,?_⟩
  rw [eq]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg lo').symm

theorem height_coset (r : Residues L H) (hb : 0 < b) {a : Point}
    (ea : ht a = 1 / b) {k : ℕ} (hk : k < b) (hu : u ∈ H) :
    Int.fract (ht (part (k • a + u))) = (k:ℝ) / b := by
  obtain ⟨_,_,z,ez⟩ := (r.classes _).mp hu
  have p : 0 < (b:ℝ) := by exact_mod_cast hb
  have hm : ht (k • a) = (k:ℝ) / b := by
    rw [← mul_one_div]
    convert congrArg (fun t : ℝ => k*t) ea using 1
    simp [ht,nsmul_eq_mul,mul_sum]
  rw [ht_part, Int.fract_sub_intCast, ht_add, hm,ez,Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨div_nonneg (by positivity) p.le,
    (div_lt_one p).mpr (by exact_mod_cast hk)⟩

/-- The integral-height subgroup has index b in all residue classes. -/
theorem index_formula (r : Residues L H) (all : AllClasses L P) (hb : 0 < b)
    (im : HeightImage L b) : P.card = b * H.card := by
  classical
  obtain ⟨a,ha,ea⟩ := (im (1 / b)).mpr ⟨1,by simp⟩
  let f : ℕ × Point → Point := fun p => part (p.1 • a + p.2)
  have inverse (k : ℕ) (x : Point) (hx : Box x) :
      part (part (k • a + x) - k • a) = x := by
    ext i
    simp only [part,Pi.sub_apply,Pi.add_apply,Int.fract_fract_sub,add_sub_cancel_left,
      Int.fract_eq_self.mpr (hx i)]
  have e : ((range b) ×ˢ H).card = P.card := by
    refine card_nbij f ?_ ?_ ?_
    · rintro ⟨k,x⟩ hx
      obtain ⟨_,hu⟩ := mem_product.mp hx
      exact (all _).mpr ⟨part_mem r (L.add_mem (L.nsmul_mem ha k)
        ((r.classes _).mp hu).1),part_box _⟩
    · rintro ⟨k,x⟩ hx ⟨j,y⟩ hy eq
      obtain ⟨hk,hu⟩ := mem_product.mp hx
      obtain ⟨hj,hv⟩ := mem_product.mp hy
      have val := congrArg (fun z => Int.fract (ht z)) eq
      change Int.fract (ht (part (k • a + x))) =
        Int.fract (ht (part (j • a + y))) at val
      rw [height_coset r hb ea (mem_range.mp hk) hu,
        height_coset r hb ea (mem_range.mp hj) hv] at val
      have p : 0 < (b:ℝ) := by exact_mod_cast hb
      have kj : k = j := by exact_mod_cast (div_left_inj₀ p.ne').mp val
      subst j
      have vv := congrArg (fun z => part (z-k • a)) eq
      change part (part (k • a + x) - k • a) = part (part (k • a + y) - k • a) at vv
      rw [inverse k x ((r.classes _).mp hu).2.1,inverse k y ((r.classes _).mp hv).2.1] at vv
      rw [vv]
    · intro y hy
      obtain ⟨a',b'⟩ := (all _).mp hy
      obtain ⟨k,hk,ek⟩ := height_digit hb im a'
      have hm : ht (k • a) = (k:ℝ) / b := by
        rw [← mul_one_div]
        convert congrArg (fun t : ℝ => k*t) ea using 1
        simp [ht,nsmul_eq_mul,mul_sum]
      have hint : Integral (y - k • a) := by
        refine ⟨⌊ht y⌋,?_⟩
        rw [ht_sub, hm, ← ek, Int.fract]
        ring
      refine ⟨⟨k,part (y-k • a)⟩, mem_product.mpr ⟨mem_range.mpr hk,
        class_of_integer r (L.sub_mem a' (L.nsmul_mem ha _)) hint⟩,?_⟩
      ext i
      simp only [f,part,Pi.add_apply,Pi.sub_apply,Int.fract_add_fract,
        add_sub_cancel,Int.fract_eq_self.mpr (b' i)]
  simpa using e.symm

theorem integral_index (r : Frame L H q) (all : AllClasses L P)
    (integral : ∀ u ∈ L, Integral u) (bound : m q ≤ 29) :
    P.card = H.card ∧ (P.card:ℝ) < m q ∧ m q ≤ 29 := by
  have eq : P = H := by
    ext u
    exact (all u).trans (((r.classes u).trans
      ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,integral u h.1⟩⟩).symm)
  subst P
  exact ⟨rfl,strict_bound r,bound⟩


theorem product_lower (q : Point) (large : ∀ i, 1 < q i) :
    ht q - 3 < ∏ i, q i := by
  have ab := mul_pos (sub_pos.mpr (large 0)) (sub_pos.mpr (large 1))
  have abc := mul_pos (show 0 < q 0 * q 1 - 1 by linarith [large 0,large 1,ab])
    (sub_pos.mpr (large 2))
  have abcd := mul_pos (show 0 < q 0 * q 1 * q 2 - 1 by
    linarith [large 0,large 1,large 2,ab,abc]) (sub_pos.mpr (large 3))
  rw [ht,Fin.sum_univ_four,Fin.prod_univ_four]
  linarith

/-- The explicit upper limit on the index at budgets up to 29, with
the determinant obstruction displayed as an input. -/
theorem index_cap (q : Point) (p : ℕ) (large : ∀ i, 1 < q i) (budget : ht q ≤ 30)
    (det : p * (∏ i, q i) < 2 * (ht q - 1)^3) : p ≤ 1806 := by
  have h₁ : 4 < ht q := by
    rw [ht,Fin.sum_univ_four]
    linarith [large 0,large 1,large 2,large 3]
  have h₂ := product_lower q large
  have pos : 0 < 2 * (ht q - 1)^2 + 58 * (ht q - 1) - 125 := by
    linarith [sq_nonneg (ht q - 1)]
  have gap := mul_nonneg (sub_nonneg.mpr budget) pos.le
  by_contra! big
  have h₃ : (1807:ℝ) ≤ p := by exact_mod_cast (show 1807 ≤ p by omega)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ ∏ i, q i by linarith)
  linarith

end Graviterra.Height

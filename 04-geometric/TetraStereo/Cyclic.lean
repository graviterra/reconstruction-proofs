module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

/-!
# Graviterra · Small-index superlattices of the empty unit simplex
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.SmallIndex
open Finset

abbrev Point := Fin 4 → ℝ
abbrev Circle := AddCircle (1:ℝ)
abbrev Torus := Fin 4 → Circle

def modOne : Point →+ Torus where
  toFun x i := (x i : Circle)
  map_zero' := by ext i;simp
  map_add' x y := by ext i; simp

def ht (x : Point) := ∑ i, x i
def Box (x : Point) : Prop := ∀ i, 0 ≤ x i ∧ x i < 1
def part (x : Point) : Point := fun i => Int.fract (x i)

structure Lattice (L : AddSubgroup Point) (P : Finset Point) : Prop where
  integers : ∀ v : Fin 4 → ℤ, (fun i => (v i : ℝ)) ∈ L
  all : ∀ x, x ∈ P ↔ x ∈ L ∧ Box x
  empty : ∀ u ∈ L, Box u → u ≠ 0 → 1 < ht u

variable {L : AddSubgroup Point} {P : Finset Point}

theorem part_mem (r : Lattice L P) {u : Point} (hu : u ∈ L) : part u ∈ P :=
  (r.all _).mpr ⟨L.sub_mem hu (r.integers fun i => ⌊u i⌋),
    fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩

theorem mod_inj {u v : Point} (bu : Box u) (bv : Box v) (e : modOne u = modOne v) :
    u = v := by
  ext i
  have hl : u i ∈ Set.Ico (0:ℝ) (0 + 1) := by simpa using bu i
  have hr : v i ∈ Set.Ico (0:ℝ) (0 + 1) := by simpa using bv i
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hl hr).mp (congrFun e i)

theorem mod_part (u : Point) : modOne (part u) = modOne u := by
  ext i
  change (↑(Int.fract (u i)) : Circle) = ↑(u i)
  rw [Int.fract,AddCircle.coe_sub]
  have e : ((⌊u i⌋:ℝ):Circle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨⌊u i⌋,by simp⟩
  rw [e,sub_zero]

def cls (r : Lattice L P) (x : ↥P) : ↥(L.map modOne) :=
  ⟨modOne x.val, x.val, ((r.all _).mp x.property).1,rfl⟩

theorem cls_bijective (r : Lattice L P) : Function.Bijective (cls r) := by
  constructor
  · intro x y e
    exact Subtype.ext (mod_inj ((r.all _).mp x.property).2 ((r.all _).mp y.property).2
      (congrArg Subtype.val e))
  · rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨part x,part_mem r hx⟩,Subtype.ext (mod_part x)⟩

theorem quotient_card (r : Lattice L P) : Nat.card ↥(L.map modOne) = P.card := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (cls_bijective r)),Nat.card_eq_fintype_card,
    Fintype.card_coe]

theorem digit (r : Lattice L P) (x : Point) (hx : x ∈ P) (n : ℕ)
    (e : ∀ y : ↥(L.map modOne), n • y = 0) (i : Fin 4) :
    ∃ z : ℤ, (n:ℝ) * x i = z := by
  have eq : n • modOne x = 0 := congrArg Subtype.val (e (cls r ⟨x,hx⟩))
  have eq' : n • (x i : Circle) = 0 := congrFun eq i
  rw [← AddCircle.coe_nsmul] at eq'
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff _).mp eq'
  exact ⟨z, by simpa [zsmul_eq_mul,nsmul_eq_mul] using hz.symm⟩

theorem half_digits (r : Lattice L P) (exp : AddMonoid.exponent ↥(L.map modOne) = 2)
    (x : Point) (hx : x ∈ P) (i : Fin 4) : x i = 0 ∨ x i = 1/2 := by
  obtain ⟨z,eq⟩ := digit r x hx 2 (fun y => exp ▸ AddMonoid.exponent_nsmul_eq_zero y) i
  norm_num at eq
  obtain ⟨a,b⟩ := ((r.all _).mp hx).2 i
  have lo : (0:ℤ) ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z by linarith)
  have hi : z < (2:ℤ) := by exact_mod_cast (show (z:ℝ) < 2 by linarith)
  rcases show z = 0 ∨ z = 1 by omega with rfl|rfl
  · left; rw [Int.cast_zero] at eq; linarith
  · right; rw [Int.cast_one] at eq; linarith

theorem half_height (r : Lattice L P) (exp : AddMonoid.exponent ↥(L.map modOne) = 2)
    (x : Point) (hx : x ∈ P) (nz : x ≠ 0) : 3 ≤ 2 * ht x := by
  obtain ⟨hl,b⟩ := (r.all _).mp hx
  have h := r.empty x hl b nz
  have ex (i) := digit r x hx 2 (fun y => exp ▸ AddMonoid.exponent_nsmul_eq_zero y) i
  choose f hf using ex
  have hh : 2 * ht x = (∑ i, f i : ℤ) := by
    rw [ht,mul_sum,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    simpa using hf i
  have hi : (2:ℤ) < ∑ i, f i := by
    exact_mod_cast (show (2:ℝ) < (∑ i, f i : ℤ) by linarith)
  rw [hh]
  exact_mod_cast (show (3:ℤ) ≤ ∑ i, f i by omega)

theorem no_two_exponent (r : Lattice L P) (size : 2 < P.card) :
    AddMonoid.exponent ↥(L.map modOne) ≠ 2 := by
  classical
  intro exp
  have zero : 0 ∈ P := (r.all _).mpr ⟨L.zero_mem,fun _ => by simp⟩
  have big : 1 < (P.erase 0).card := by rw [card_erase_of_mem zero]; omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  obtain ⟨nx,hx⟩ := mem_erase.mp hx
  obtain ⟨ny,hy⟩ := mem_erase.mp hy
  let z := part (x+y)
  have hz : z ∈ P := part_mem r
    (L.add_mem ((r.all _).mp hx).1 ((r.all _).mp hy).1)
  have nz : z ≠ 0 := by
    intro eq
    apply ne
    ext i
    have a : Int.fract (x i + y i) = 0 := congrFun eq i
    rcases half_digits r exp x hx i with h|h <;>
      rcases half_digits r exp y hy i with k|k <;> norm_num [h,k,Int.fract] at a <;> simp [h,k]
  have each (i : Fin 4) : x i + y i + z i ≤ 1 := by
    change x i + y i + Int.fract (x i + y i) ≤ 1
    rcases half_digits r exp x hx i with h|h <;>
      rcases half_digits r exp y hy i with k|k <;> norm_num [h,k,Int.fract]
  have ub : ht x + ht y + ht z ≤ 4 := by
    simp only [ht,← sum_add_distrib]
    exact (sum_le_sum fun i _ => each i).trans (by simp)
  linarith [half_height r exp x hx nx,half_height r exp y hy ny,half_height r exp z hz nz]


theorem finite_quotient (r : Lattice L P) : Finite ↥(L.map modOne) :=
  Finite.of_surjective _ (cls_bijective r).2

/-- At order four the noncyclic case would have exponent two. At order
six Cauchy's theorem gives both prime factors of the exponent. -/
theorem cyclic (r : Lattice L P) (size : P.card ≤ 6) :
    IsAddCyclic ↥(L.map modOne) := by
  classical
  let G := ↥(L.map modOne)
  let _ : Finite G := finite_quotient r
  let _ : Fintype G := Fintype.ofFinite G
  have card : Nat.card G = P.card := quotient_card r
  have nonzero : 0 < P.card := by rw [← card];exact Nat.card_pos
  have dvd (p : ℕ) [Fact p.Prime] (h : p ∣ P.card) : p ∣ AddMonoid.exponent G := by
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card (G := G) p
      (by rw [← Nat.card_eq_fintype_card, card]; exact h)
    exact hx ▸ AddMonoid.addOrder_dvd_exponent x
  have cases : P.card ∣ 2 ∨ P.card ∣ 3 ∨ P.card = 4 ∨ P.card ∣ 5 ∨ P.card = 6 := by
    have hh : P.card = 1 ∨ P.card = 2 ∨ P.card = 3 ∨ P.card = 4 ∨ P.card = 5 ∨ P.card = 6 :=
      by omega
    rcases hh with h|h|h|h|h|h <;> rw [h] <;> decide
  rcases cases with h|h|h|h|h
  · exact isAddCyclic_of_card_dvd_prime (p:=2) (card ▸ h)
  · exact isAddCyclic_of_card_dvd_prime (p:=3) (card ▸ h)
  · by_contra hn
    have eq := (not_isAddCyclic_iff_exponent_eq_prime Nat.prime_two (α:=G)
      (by rw [card,h]; decide)).mp hn
    exact no_two_exponent r (by omega) eq
  · let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact isAddCyclic_of_card_dvd_prime (p:=5) (card ▸ h)
  · apply IsAddCyclic.of_exponent_eq_card
    apply Nat.dvd_antisymm AddGroup.exponent_dvd_nat_card
    rw [card,h]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 2) (n := 3) (by decide)
      (dvd 2 (by rw [h];decide)) (dvd 3 (by rw [h];decide))

/-- A single generator has integral scaled coordinates in [0,p).
All classes are its first p multiples, reduced coordinatewise. -/
theorem generator (r : Lattice L P) (size : P.card ≤ 6) :
    ∃ g ∈ P, (∀ i, ∃ a : ℕ, a < P.card ∧ g i = (a:ℝ) / P.card) ∧
      P = (range P.card).image (fun k => part (k • g)) := by
  classical
  let G := ↥(L.map modOne)
  let _ : Finite G := finite_quotient r
  let _ : Fintype G := Fintype.ofFinite G
  let _ : IsAddCyclic G := cyclic r size
  have card : Nat.card G = P.card := quotient_card r
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α := G)
  obtain ⟨⟨x,hx⟩,he⟩ := (cls_bijective r).2 g
  have image := IsAddCyclic.image_range_card hg
  rw [card] at image
  have m : modOne x = g.val := congrArg Subtype.val he
  refine ⟨x,hx,?_,?_⟩
  · intro i
    have hp : 0 < (P.card:ℝ) := by
      exact_mod_cast (show 0 < P.card by rw [← card]; exact Nat.card_pos)
    have mult (y : G) : P.card • y = 0 := by
      rw [← card,← IsAddCyclic.exponent_eq_card]
      exact AddMonoid.exponent_nsmul_eq_zero y
    obtain ⟨a,e⟩ := digit r x hx _ mult i
    obtain ⟨lo,hi⟩ := ((r.all _).mp hx).2 i
    have nn : (0:ℤ) ≤ a := by
      exact_mod_cast (show (0:ℝ) ≤ a by rw [← e]; exact mul_nonneg hp.le lo)
    have ub : a < (P.card:ℤ) := by
      exact_mod_cast (show (a:ℝ) < P.card by rw [← e];exact mul_lt_of_lt_one_right hp hi)
    have cast : (a.toNat:ℝ) = (a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg nn
    exact ⟨a.toNat,by omega, by rw [cast,← e,mul_div_cancel_left₀ _ hp.ne']⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨k,hk,ek⟩ := mem_image.mp (show cls r ⟨y,hy⟩ ∈
        (range P.card).image (fun i => i • g) by rw [image];simp)
      refine mem_image.mpr ⟨k,hk,mod_inj (fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
        ((r.all _).mp hy).2 ?_⟩
      rw [mod_part,map_nsmul,m]
      exact congrArg Subtype.val ek
    · intro hy
      obtain ⟨k,_,rfl⟩ := mem_image.mp hy
      exact part_mem r (L.nsmul_mem ((r.all _).mp hx).1 _)



theorem fract_scaled (p k a : ℕ) (hp : 0 < p) :
    Int.fract ((k:ℝ) * ((a:ℝ) / p)) = ((k*a%p:ℕ):ℝ) / p := by
  have he : ((k*a%p:ℕ):ℝ) + (p:ℝ) * ((k*a/p:ℕ):ℝ) = k * (a:ℝ) := by
    exact_mod_cast Nat.mod_add_div (k*a) p
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [← mul_div_assoc,← he,add_div,mul_div_cancel_left₀ _ pos.ne',Int.fract_add_natCast]
  exact Int.fract_eq_self.mpr ⟨div_nonneg (by positivity) pos.le,
    (div_lt_one pos).mpr (by exact_mod_cast Nat.mod_lt (k*a) hp)⟩

/-- Scaled digits of a generator. Every nonzero row has coordinate sum
strictly above p because it is a nonzero simplex residue. -/
theorem rows (r : Lattice L P) (size : P.card ≤ 6) :
    ∃ a : Fin 4 → ℕ, (∀ i, a i < P.card) ∧
      P = (range P.card).image (fun k i => ((k*a i%P.card:ℕ):ℝ) / P.card) ∧
      ∀ k : ℕ, 0 < k → k < P.card → P.card < ∑ i, (k*a i) % P.card := by
  classical
  have hp : 0 < P.card := card_pos.mpr ⟨0,(r.all _).mpr ⟨L.zero_mem,fun _ => by simp⟩⟩
  obtain ⟨g,_,digits,image⟩ := generator r size
  choose a ha ea using digits
  let f : ℕ → Point := fun k i => ((k*a i%P.card:ℕ):ℝ) / P.card
  have rep : P = (range P.card).image f := by
    have e : (fun k : ℕ => part (k • g)) = f := by
      ext k i
      change Int.fract ((k • g) i) = _
      rw [Pi.smul_apply,nsmul_eq_mul,ea,fract_scaled _ _ _ hp]
    rwa [e] at image
  refine ⟨a,ha,rep,?_⟩
  intro k hk h
  have inj : Set.InjOn f (range P.card) :=
    card_image_iff.mp (by rw [← rep,card_range])
  have mem : f k ∈ P := by rw [rep];exact mem_image.mpr ⟨k,mem_range.mpr h,rfl⟩
  have nz : f k ≠ 0 := by
    intro eq
    have eq0 : f k = f 0 := by rw [eq]; ext i; simp [f]
    exact hk.ne' (inj (mem_range.mpr h) (mem_range.mpr hp) eq0)
  obtain ⟨m,b⟩ := (r.all _).mp mem
  have high := r.empty _ m b nz
  have pos : 0 < (P.card:ℝ) := by exact_mod_cast hp
  simp only [ht,f,div_eq_mul_inv,← sum_mul,← Nat.cast_sum] at high
  rw [← div_eq_mul_inv,one_lt_div pos] at high
  exact_mod_cast high

end Graviterra.SmallIndex


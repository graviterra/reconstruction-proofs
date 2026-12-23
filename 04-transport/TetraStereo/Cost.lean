module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
# Graviterra · Nonnegative unimodular changes of cost
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
namespace Graviterra.Cost

open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

def size (x : J → ℕ) : ℕ := ∑ i, x i
def val (w x : J → ℕ) : ℕ := ∑ i, w i * x i
def primitive (w : J → ℕ) := ∀ p : ℕ, Nat.Prime p → ¬ ∀ i, p ∣ w i
def lift (x : J → ℕ) : J → ℤ := fun i => x i

def Realizes (w : J → ℕ) (e : (J → ℤ) ≃ₗ[ℤ] (J → ℤ)) : Prop :=
  ∀ x : J → ℕ, ∃ y, e (lift x) = lift y ∧ size y = val w x

omit [DecidableEq J] in
theorem part (x : J → ℕ) (i) : x i ≤ size x :=
  single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ _)

def shear (i j : J) (ne : i ≠ j) : (J → ℤ) ≃ₗ[ℤ] (J → ℤ) where
  toFun x k := x k + if k = j then x i else 0
  invFun x k := x k - if k = j then x i else 0
  left_inv x := by ext k; simp [ne]
  right_inv x := by ext k; simp [ne]
  map_add' x y := by ext k; by_cases h : k = j <;> simp [h]; ring
  map_smul' c x := by ext k; by_cases h : k = j <;> simp [h,mul_add]

theorem realize (w : J → ℕ) (pos : ∀ i, 0 < w i) (prim : primitive w) :
    ∃ e, Realizes w e := by
  induction hn : size w using Nat.strong_induction_on generalizing w with
  | ind n ih =>
  by_cases desc : ∃ i j, w j < w i
  · obtain ⟨i,j,h⟩ := desc
    have ne : i ≠ j := by rintro rfl; omega
    let w' k := if k = i then w i - w j else w k
    have eq (k) : w k = w' k + if k = i then w j else 0 := by
      by_cases t : k = i <;> simp [t,w']; omega
    have gt : ∀ k, 0 < w' k := by intro k; unfold w'; split; omega; exact pos _
    have prim' : primitive w' := by
      intro p hp all
      apply prim p hp
      intro k
      rw [eq]
      apply dvd_add (all _)
      split
      · simpa [w',ne.symm] using all j
      exact dvd_zero _
    have smaller : size w' < n := by
      have t : size w = size w' + w j := by
        unfold size
        calc
          ∑ k, w k = ∑ k, (w' k + if k = i then w j else 0) :=
            sum_congr rfl (fun k _ => eq k)
          _ = _ := by simp [sum_add_distrib]
      have := pos j
      omega
    obtain ⟨e,ok⟩ := ih _ smaller w' gt prim' rfl
    refine ⟨(shear i j ne).trans e, fun x => ?_⟩
    let z k := x k + if k = j then x i else 0
    have sheared : shear i j ne (lift x) = lift z := by ext k; simp [shear,lift,z]
    obtain ⟨y,hy,vy⟩ := ok z
    refine ⟨y,by rw [LinearEquiv.trans_apply,sheared,hy],vy.trans ?_⟩
    have a : val w x = val w' x + w j * x i := by
      calc
        val w x = ∑ k, (w' k + if k = i then w j else 0) * x k :=
          sum_congr rfl (fun k _ => congrArg (· * x k) (eq k))
        _ = _ := by simp [add_mul,ite_mul,sum_add_distrib,val]
    rw [a]
    simp [val,z,mul_add,mul_ite,sum_add_distrib,show w' j = w j by simp [w',ne.symm]]
  push Not at desc
  have one (i) : w i = 1 := by
    by_contra h
    obtain ⟨p,hp,hpi⟩ := Nat.exists_prime_and_dvd h
    apply prim p hp
    intro k
    exact (le_antisymm (desc i k) (desc k i)) ▸ hpi
  exact ⟨LinearEquiv.refl ℤ _, fun x => ⟨x,rfl,by simp [val,size,one]⟩⟩

#print axioms realize

def unit (k : J) : J → ℕ := fun i => if i = k then 1 else 0

theorem value_unit (k : J) (x : J → ℕ) : val (unit k) x = x k := by
  simp [val,unit,ite_mul]

omit [DecidableEq J] in
theorem value_add (u v x : J → ℕ) :
    val (fun i => u i + v i) x = val u x + val v x := by
  simp [val,add_mul,sum_add_distrib]

omit [DecidableEq J] in
theorem value_scale (d : ℕ) (v x : J → ℕ) :
    val (fun i => d * v i) x = d * val v x := by
  simp [val,mul_sum,mul_assoc]

omit [DecidableEq J] in
theorem value_bound (v x : J → ℕ) : val v x ≤ size v * size x := by
  unfold val
  rw [show size v * size x = ∑ i, size v * x i by simp [size,mul_sum]]
  exact sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (part v i))

/-- With one entry fixed to zero and one to one, arrange an invertible
pairing by successively avoiding each prime divisor of the total cost. -/
theorem perturb (q : J → ℕ) (prim : primitive q) (pos : 0 < size q)
    (a j : J) (aj : a ≠ j) :
    ∃ s : J → ℕ, s j = 0 ∧ s a = 1 ∧ Nat.Coprime (size q) (val s q) := by
  have make (P : Finset ℕ) (good : ∀ p ∈ P, Nat.Prime p ∧ p ∣ size q) :
      ∃ s : J → ℕ, s j = 0 ∧ s a = 1 ∧ ∀ p ∈ P, ¬p ∣ val s q := by
    induction P using Finset.induction_on with
    | empty => exact ⟨unit a, by simp [unit,aj.symm],by simp [unit],by simp⟩
    | @insert p P fresh ih =>
      obtain ⟨prime,div⟩ := good p (mem_insert_self ..)
      have gs (r) (hr : r ∈ P) := good r (mem_insert_of_mem hr)
      obtain ⟨s,sj,sa,unitP⟩ := ih gs
      by_cases hit : p ∣ val s q
      · have spare : ∃ k, k ≠ a ∧ k ≠ j ∧ ¬p ∣ q k := by
          by_contra! bad
          have qa : p ∣ q a := by
            have rest : p ∣ ∑ k ∈ univ.erase a, s k * q k := by
              apply dvd_sum
              intro k hk
              by_cases e : k = j
              · simp [e,sj]
              exact dvd_mul_of_dvd_right (bad _ (mem_erase.mp hk).1 e) _
            unfold val at hit
            rw [←add_sum_erase univ _ (mem_univ a),sa,one_mul] at hit
            exact (Nat.dvd_add_iff_left rest).mpr hit
          have hd (k) (ne : k ≠ j) : p ∣ q k := by
            by_cases e : k = a
            · exact e.symm ▸ qa
            exact bad k e ne
          have rest : p ∣ ∑ k ∈ univ.erase j, q k :=
            dvd_sum (fun k hk => hd _ (mem_erase.mp hk).1)
          unfold size at div
          rw [←add_sum_erase univ _ (mem_univ j)] at div
          apply prim p prime
          intro k
          by_cases e : k = j
          · rw [e]; exact (Nat.dvd_add_iff_left rest).mpr div
          exact hd k e
        obtain ⟨k,ka,kj,free⟩ := spare
        let m := ∏ r ∈ P, r
        have non : ¬ p ∣ m := by
          rw [←prime.coprime_iff_not_dvd]
          apply Nat.coprime_prod_right_iff.mpr
          intro r hr
          exact (Nat.coprime_primes prime (gs _ hr).1).mpr (by rintro rfl; contradiction)
        refine ⟨fun i => s i + m * unit k i,by simp [sj,unit,kj.symm],
          by simp [sa,unit,ka.symm],?_⟩
        intro r hr
        rw [value_add,value_scale,value_unit]
        rcases mem_insert.mp hr with rfl|hr
        · exact mt (Nat.dvd_add_iff_right hit).mpr (prime.not_dvd_mul non free)
        exact mt (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left
          (dvd_prod_of_mem (fun t : ℕ => t) hr) _)).mpr (unitP r hr)
      refine ⟨s,sj,sa,fun r hr => ?_⟩
      rcases mem_insert.mp hr with rfl|hr
      · exact hit
      exact unitP _ hr
  let P := (range (size q + 1)).filter (fun p => Nat.Prime p ∧ p ∣ size q)
  obtain ⟨s,sj,sa,unitP⟩ := make P (fun _ h => (mem_filter.mp h).2)
  exact ⟨s,sj,sa,Nat.coprime_of_dvd (fun p hp d =>
    unitP p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos d)),hp,d⟩))⟩

theorem residue (L c : ℕ) (pos : 0 < L) (unitC : Nat.Coprime L c)
    (z : ℕ) : ∃ t : ℕ, t < L ∧ c * t ≡ z [MOD L] := by
  let f : Fin L → Fin L := fun t => ⟨(c*t.val)%L,Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro a b e
    have h := Nat.ModEq.cancel_left_of_coprime (c:=c) (a:=a.val) (b:=b.val) unitC
      (congrArg Fin.val e)
    unfold Nat.ModEq at h
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at h)
  obtain ⟨t,e⟩ := Finite.surjective_of_injective inj ⟨z%L,Nat.mod_lt _ pos⟩
  exact ⟨t.val,t.isLt,congrArg Fin.val e⟩

#print axioms perturb
#print axioms residue
end Graviterra.Cost

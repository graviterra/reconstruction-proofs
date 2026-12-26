module
public import TetraStereo.SpectralTwoSharp
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.SetTheory.Cardinal.Finite
/-! Graviterra · Exact count for the four-probe fractional example. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Isolation.Four


def Ball (d n : ℕ) := {x : Fin d → ℕ // ∑ i, x i ≤ n}

theorem same {d n : ℕ} {a b : Fin (n+1)} {x : Ball d a.val} {y : Ball d b.val}
    (ha : a.val=b.val) (he : x.val=y.val) :
    (Sigma.mk a x : Σ i : Fin (n+1), Ball d i.val) = Sigma.mk b y := by
  obtain rfl := Fin.ext ha
  rw [show x = y from Subtype.ext he]

def split (d n : ℕ) : Ball (d+1) n ≃ Σ a : Fin (n+1), Ball d a.val where
  toFun x := ⟨⟨n-x.val 0,by omega⟩,⟨fun i => x.val i.succ,by
    have h := x.property
    rw [Fin.sum_univ_succ] at h
    dsimp
    omega⟩⟩
  invFun y := ⟨Fin.cons (n-y.1.val) y.2.val, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have := y.2.property
    omega⟩
  left_inv x := by
    apply Subtype.ext
    have h := x.property
    rw [Fin.sum_univ_succ] at h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; omega
    · simp only [Fin.cons_succ]
  right_inv := by
    intro y
    apply same
    · simp only [Fin.cons_zero];omega
    · funext i; simp only [Fin.cons_succ]

theorem counted (d n : ℕ) : Nonempty (Ball d n ≃ Fin ((n+d).choose d)) := by
  induction d generalizing n with
  | zero =>
    simp only [Nat.choose_zero_right]
    refine ⟨⟨fun _ => 0,fun _ => ⟨fun _ => 0,by simp⟩,?_,fun _ => Subsingleton.elim _ _⟩⟩
    intro x
    exact Subtype.ext (funext fun i => Fin.elim0 i)
  | succ d ih =>
    let f (a : Fin (n+1)) := (a.val+d).choose d
    let e := Equiv.sigmaCongrRight (fun a : Fin (n+1) => (ih a.val).some)
    have hc : Fintype.card (Σ i, Fin (f i)) = (n+(d+1)).choose (d+1) := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin,f]
      simpa only [Finset.sum_range,add_assoc] using Nat.sum_range_add_choose n d
    exact ⟨(split d n).trans (e.trans (Fintype.equivFinOfCardEq hc))⟩

def Subjects := {x : Ball 4 100 // 0 < ∑ i, x.val i}

theorem census : Nat.card Subjects = 4598125 := by
  let e := (counted 4 100).some
  let inst := Fintype.ofEquiv _ e.symm
  let z : Ball 4 100 := ⟨fun _ => 0,by simp⟩
  have eq (x : Ball 4 100) : (0 < ∑ i, x.val i) ↔ ¬x=z := by
    constructor
    · rintro h rfl
      simp [z] at h
    intro ne
    by_contra! h
    apply ne
    exact Subtype.ext (funext fun i =>
      Nat.eq_zero_of_le_zero ((single_le_sum (f:=x.val) (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans h))
  have H := Fintype.card_subtype_compl (fun x => x = z)
  simp only [Fintype.card_subtype_eq, Fintype.card_congr e,Fintype.card_fin] at H
  change Nat.card {x : Ball 4 100 // 0 < ∑ i, x.val i} = _
  simp_rw [eq]
  rw [Nat.card_eq_fintype_card,H]
  change Nat.choose 104 4 - 1 = _
  decide +kernel

end Graviterra.Isolation.Four

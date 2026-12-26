module
public import TetraStereo.DigitsTheorem
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
/-! Graviterra · The integer penalty in the hub example of ONE. -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Graviterra.Capped.Hub
variable {k : ℕ} {r t δ a z ε : ℝ}

def P (k : ℕ) (j : Option (Fin k)) : Set (Option (Fin k)) := {j}
def N (k : ℕ) (j : Option (Fin k)) : Set (Option (Fin k)) :=
  {i | (i = none ∧ j ≠ none) ∨ (j = none ∧ i ≠ none)}

def HubWin (k : ℕ) (t n y : ℝ) :=
  0 ≤ n ∧ 0 ≤ y ∧ 1 ≤ n-k*t*y ∧ 1 ≤ y-t*n

def allowed (k : ℕ) (t : ℝ) (T : ℕ) :=
  ∃ n y : ℕ, n+k*y ≤ T ∧ HubWin k t n y
def W (k : ℕ) (t : ℝ) := sInf {T | allowed k t T}

theorem collapse {x : Option (Fin k) → ℝ} :
    (∀ i, 1 ≤ ∑ j, x j * rowGap (P k) (N k) t i j) ↔
      1 ≤ x none - t*(∑ j, x (some j)) ∧ ∀ j, 1 ≤ x (some j) - t*x none := by
  rw [Option.forall]
  simp [rowGap,P,N,Fintype.sum_option,mul_ite,mul_sum,sub_eq_add_neg,
    mul_comm,add_comm]

theorem budget {T : ℕ} (ht : 0 ≤ t) :
    Feasible Set.univ (rowGap (P k) (N k) t) (fun _ => 1) T ↔ allowed k t T := by
  constructor
  · rintro ⟨x,hc,h⟩
    obtain ⟨g,f⟩ := (collapse (x:=fun i => x i) (t:=t)).mp (fun i => h i trivial)
    let y := ⌈1+t*(x none:ℝ)⌉₊
    have hy : k*y ≤ ∑ j, x (some j) := by
      have l (j) : y ≤ x (some j) := Nat.ceil_le.mpr (by linarith [f j])
      simpa using sum_le_sum (s:=univ) (fun j _ => l j)
    rw [Fintype.sum_option] at hc
    refine ⟨x none,y,by omega,by positivity,by positivity,?_,by unfold y;linarith [Nat.le_ceil (1+t*(x none:ℝ))]⟩
    have hm : (k:ℝ)*y ≤ ∑ j, (x (some j):ℝ) := by exact_mod_cast hy
    linarith [mul_le_mul_of_nonneg_left hm ht]
  rintro ⟨n,y,hc,_,_,h₁,h₂⟩
  let x : Option (Fin k) → ℕ := fun i => i.elim n (fun _ => y)
  have m := (collapse (x:=fun i => (x i:ℝ)) (t:=t)).mpr
    ⟨by simp [x];linarith,fun _ => h₂⟩
  exact ⟨x,by simpa [x,Fintype.sum_option] using hc, fun i _ => m i⟩

end Graviterra.Capped.Hub

module
public import TetraStereo.HubModel
/-! Graviterra · The integer penalty in the hub example of ONE. -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Graviterra.Capped.Hub
variable {k : ℕ} {r t δ a z ε : ℝ}

structure Root (k : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  id : k*r*r = 1

def center (k : ℕ) (t : ℝ) := (1+k*t)/(1-k*t*t)
def Q (k : ℕ) (t : ℝ) := k + (1+k*t)*center k t
def main (k : ℕ) (r : ℝ) := (1+k*r)/(k*(r+r))
def lead (k : ℕ) (r : ℝ) := (1+k*r)*main k r

namespace Root
theorem size (h : Root k r) : 0 < k := Nat.pos_of_ne_zero fun e => by
  have := h.id
  simp [e] at this

theorem gap (h : Root k r) (ht : 0 ≤ t) (lt : t < r) : 0 < 1-k*t*t := by
  rw [←h.id]
  have := h.size
  nlinarith [mul_lt_mul_of_pos_left (show t*t < r*r by nlinarith) (show 0 < (k:ℝ) by positivity)]

theorem least (h : Root k r) (ht : 0 ≤ t) (lt : t < r) :
    IsLeast {c : ℝ | ∃ x : Option (Fin k) → ℝ, (∀ i, 0 ≤ x i) ∧
      (∀ i, 1 ≤ ∑ j, x j * rowGap (P k) (N k) t i j) ∧ c = ∑ j, x j} (Q k t) := by
  have hp := h.gap ht lt
  have hc : 0 < center k t := div_pos (by positivity) hp
  have eq : center k t * (1-k*t*t) = 1+k*t := div_mul_cancel₀ _ hp.ne'
  constructor
  · let x : Option (Fin k) → ℝ := fun i => i.elim (center k t) (fun _ => 1+t*center k t)
    refine ⟨x,?_,collapse.mpr ⟨?_,?_⟩,?_⟩
    · rintro (_|j) <;> simp [x] <;> positivity
    · simp [x]; linarith
    · intro i; simp [x]
    · simp [Q,x,Fintype.sum_option];ring
  rintro _ ⟨x,_,hs,rfl⟩
  obtain ⟨hi,hj⟩ := collapse.mp hs
  have hm : (k:ℝ)*(1+t*x none) ≤ ∑ j, x (some j) := by
    have h' (j : Fin k) : 1+t*x none ≤ x (some j) := by linarith [hj j]
    have u := sum_le_sum (s:=univ) (fun j _ => h' j)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
    exact u
  have hn : center k t ≤ x none := by
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_left hm ht]
  rw [Q,Fintype.sum_option]
  linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ 1+(k:ℝ)*t by positivity)]

theorem feasible (h : Root k r) (ht : 0 ≤ t) (lt : t < r) : allowed k t (W k t) := by
  have g := h.gap ht lt
  let n := ⌈(1+k*t*2)/(1-k*t*t)⌉₊
  let y := ⌈1+t*n⌉₊
  have hn : 1+k*t*2 ≤ (n:ℝ)*(1-k*t*t) := (div_le_iff₀ g).mp (Nat.le_ceil _)
  have hy : (y:ℝ) < 1+t*n+1 := Nat.ceil_lt_add_one (by positivity)
  have hv : allowed k t (n+k*y) :=
    ⟨n,y,le_rfl,by positivity,by positivity,by
      linarith [mul_le_mul_of_nonneg_left hy.le (show 0 ≤ (k:ℝ)*t by positivity)],
      by linarith [show 1+t*n ≤ (y:ℝ) from Nat.le_ceil _]⟩
  exact Nat.sInf_mem (show Set.Nonempty {T | allowed k t T} from ⟨_,hv⟩)

theorem threshold (h : Root k r) (ht : 0 ≤ t) : (∃ T, allowed k t T) ↔ t < r := by
  refine ⟨?_,fun lt => ⟨_,h.feasible ht lt⟩⟩
  rintro ⟨T,n,y,_,_,_,h₁,h₂⟩
  by_contra! e
  have g : 1 ≤ k*t*t := by
    rw [←h.id]
    nlinarith [mul_le_mul_of_nonneg_left (show r*r ≤ t*t by nlinarith [h.pos])
      (Nat.cast_nonneg (α:=ℝ) k)]
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (k:ℝ)*t by positivity),
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) n),mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) ht]

theorem lower (h : Root k r) (ht : 0 ≤ t) (lt : t < r) : Q k t ≤ (W k t:ℝ) := by
  obtain ⟨x,hx,hu⟩ := (budget ht).mpr (h.feasible ht lt)
  apply le_trans (b:=∑ i, (x i:ℝ))
  · exact (h.least ht lt).2 ⟨fun i => x i,fun _ => by positivity,
      fun i => hu i trivial,rfl⟩
  exact_mod_cast hx

end Root
end Graviterra.Capped.Hub

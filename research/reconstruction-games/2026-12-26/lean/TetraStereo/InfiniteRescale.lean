module
public import TetraStereo.InfiniteGrade
/-! # Graviterra · The normalized inequalities extend continuously to infinite loss

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth.Mixed
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {d m n : ℕ} {S : Finset I} {h : I → ℕ} {v : J → ℕ}

variable [Fintype I] [Fintype J] {r : ℝ} {x : J → ℕ} {y : J → ℝ}

def scaled (v : J → ℕ) (r : ℝ) (x : J → ℕ) (j : J) : ℝ := (x j:ℝ)*r/r^(v j)

def gainAt (P : J → Set I) (v : J → ℕ) (y : J → ℝ) (i : I) (t : ℝ) (n : ℕ) :=
  ∑ j, if i ∈ P j then y j*t^(n-v j) else 0

def margin (P N : J → Set I) (h : I → ℕ) (v : J → ℕ) (t : ℝ) (y : J → ℝ) (i : I) :=
  gainAt P v y i t (h i) - gainAt N v y i t (h i-1)

def charge (v : J → ℕ) (d : ℕ) (t : ℝ) (y : J → ℝ) := ∑ j, y j*t^(d-v j)

def demand (h : I → ℕ) (t : ℝ) (i : I) := t^(h i-1)

structure Program (P N : J → Set I) (h : I → ℕ) (v : J → ℕ) (y : J → ℝ) : Prop where
  nn : ∀ j, 0 ≤ y j
  off : ∀ j, v j = 0 → y j = 0
  integral : ∀ j, v j = 1 → ∃ n : ℕ, y j = n
  feasible : ∀ i, demand h 0 i ≤ margin P N h v 0 y i

def wins (P N : J → Set I) (r : ℝ) (x : J → ℕ) :=
  ∀ i, 1 ≤ ∑ j, (x j:ℝ) * rowGap P N r i j

omit [Fintype I] [Fintype J] in
theorem scale_entry (_hr : 0 < r) {j : J} (he : v j ≤ n) :
    scaled v r x j*(r⁻¹)^(n-v j) = x j*r/r^n := by
  rw [scaled,inv_pow,←div_eq_mul_inv,div_div,←pow_add,Nat.add_sub_of_le he]

theorem recover (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (hr : 0 < r) (x : J → ℕ) (i) :
    margin P N h v r⁻¹ (scaled v r x) i =
      (∑ j, (x j:ℝ)*rowGap P N r i j)*(r/r^(h i)) := by
  simp only [margin,gainAt,←sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases hp : i ∈ P j
  · have hn := Set.disjoint_left.mp (hd j) hp
    rw [ite_eq_left hp,ite_eq_right hn,sub_zero,scale_entry hr (g.gain _ (mem_univ _) _ hp)]
    simp [rowGap,hp,mul_div_assoc]
  by_cases hn : i ∈ N j
  · have e := g.loss _ (mem_univ _) _ hn
    rw [ite_eq_right hp,ite_eq_left hn,scale_entry hr (show v j ≤ h i-1 by omega)]
    have he : r^(h i) = r^(h i-1)*r := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    simp [rowGap,hp,hn,he]
    field_simp
  · simp [hp,hn,rowGap]

theorem normalized (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (hr : 0 < r) : wins P N r x ↔ ∀ i, demand h r⁻¹ i ≤ margin P N h v r⁻¹ (scaled v r x) i := by
  apply forall_congr'
  intro i
  have hi := g.pos i (mem_univ _)
  have e : demand h r⁻¹ i = 1*(r/r^(h i)) := by
    have he : r^(h i) = r^(h i-1)*r := by rw [←pow_succ,Nat.sub_add_cancel hi]
    rw [demand,he,inv_pow]
    field_simp
  rw [recover g hd hr,e,mul_le_mul_iff_left₀ (by positivity : 0 < r/r^(h i))]

theorem fee (g : Graded P N univ p h v) (hr : 0 < r) (x : J → ℕ) :
    charge v p.length r⁻¹ (scaled v r x) = (∑ j, (x j:ℝ))*r/r^p.length := by
  simp only [charge,scale_entry hr (g.bound _),sum_div,sum_mul]

omit [Fintype I] in
theorem continuous_gain (P : J → Set I) (v : J → ℕ) (i : I) (n : ℕ) :
    Continuous (fun z : ℝ × (J → ℝ) => gainAt P v z.2 i z.1 n) := by
  unfold gainAt;apply continuous_finsetSum;intro j _;split <;> fun_prop

omit [Fintype I] in
theorem continuous_margin (P N : J → Set I) (h : I → ℕ) (v : J → ℕ) (i : I) :
    Continuous (fun z : ℝ × (J → ℝ) => margin P N h v z.1 z.2 i) :=
  (continuous_gain P v i _).sub (continuous_gain N v i _)

omit [Fintype I] in
theorem continuous_charge (v : J → ℕ) (d : ℕ) :
    Continuous (fun z : ℝ × (J → ℝ) => charge v d z.1 z.2) := by unfold charge;fun_prop

end Graviterra.Capped.Depth.Mixed

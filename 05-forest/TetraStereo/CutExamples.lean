module
public import TetraStereo.Prune
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Graviterra · Concrete cut tests with exact integer units
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]


/-- Entries are in units 1/d. Legality is stated for real scores. -/
def Table (d : ℕ) (q : I → I → ℕ) (g : I → J → ℤ) (w : J → ℕ) (score : I → ℤ) : Prop :=
  ∃ G : Graph I, G.q = q ∧ Legal G (fun i j => (g i j:ℝ) / d) ∧
    ∀ i, 0 < score i ∧ ∑ j, (g i j:ℝ) / d * w j = (score i:ℝ) / d

def avail (g : I → J → ℤ) (w : J → ℕ) (i : I) (k : J) :=
  if 0 < g i k then w k else 0

def debt [DecidableEq I] (g : I → J → ℤ) (w : J → ℕ) (S : I → Bool) (i : I) :=
  ∑ j, if S j = true ∧ i ≠ j then -(∑ k, g i k * (avail g w j k:ℤ)) else 0

/-- A multiplicity-vector version of the minimum budget at zero threshold. -/
def Packed [DecidableEq I] (g : I → J → ℤ) (w : J → ℕ) (S : I → Bool) (H : I → ℕ) : Prop :=
  ∀ i, (∃ u : J → ℕ, u ≤ avail g w i ∧ (∑ j, u j) = H i ∧
        debt g w S i < ∑ j, g i j * (u j:ℤ)) ∧
    ∀ u : J → ℕ, u ≤ avail g w i → (∑ j, u j) < H i →
      (∑ j, g i j * (u j:ℤ)) ≤ debt g w S i

def charge (q : I → I → ℕ) (S : I → Bool) (H : I → ℕ) (i : I) :=
  1 + ∑ j, if S j then q i j * H j else 0

def counts (q : I → I → ℕ) (f x : I → ℕ) : Prop :=
  Function.Injective f ∧ ∀ i, x i = 1 + ∑ j, if f j < f i then q i j * x j else 0

omit [Fintype I] in
theorem table_of_integral (d : ℕ) (q : I → I → ℕ) (g : I → J → ℤ) (w : J → ℕ)
    (score : I → ℤ) (pos : 0 < d) (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (cap : ∀ i j, g i j ≤ d) (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (pair : ∀ i k, i ≠ k → ∀ v : J → ℕ, (∑ j, v j) ≤ q i k + 1 →
      (∑ j, g i j * (v j:ℤ)) ≤ 0 ∨ (∑ j, g k j * (v j:ℤ)) ≤ 0)
    (sum : ∀ i, 0 < score i ∧ ∑ j, g i j * (w j:ℤ) = score i) : Table d q g w score := by
  have pd : (0:ℝ) < d := Nat.cast_pos.mpr pos
  have scale (i) (v : J → ℕ) :
      ∑ j, (g i j:ℝ) / d * v j = ((∑ j, g i j * (v j:ℤ) : ℤ):ℝ) / d := by
    simp only [div_mul_eq_mul_div,←sum_div,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  refine ⟨⟨q,symm,diag⟩,rfl,⟨?_,?_,?_⟩,?_⟩
  · intro i j
    rw [div_le_iff₀ pd,one_mul]
    exact_mod_cast cap i j
  · intro i k j a b
    rw [lt_div_iff₀ pd,zero_mul] at a b
    exact single i k j (by exact_mod_cast a) (by exact_mod_cast b)
  · intro i k ne v len
    rw [scale,scale,div_le_iff₀ pd,div_le_iff₀ pd,zero_mul]
    exact_mod_cast pair i k ne v len
  exact fun i => ⟨(sum i).1, by rw [scale,(sum i).2]⟩

theorem mixed_edge :
    let q : Fin 2 → Fin 2 → ℕ := ![![0,3],![3,0]]
    let g : Fin 2 → Fin 2 → ℤ := ![![10,-5],![-12,10]]
    let w : Fin 2 → ℕ := ![2,3]
    let S : Fin 2 → Bool := ![true,false]
    let T : Fin 2 → Bool := ![false,true]
    let H : Fin 2 → ℕ := ![1,3]
    let K : Fin 2 → ℕ := ![2,1]
    let x : Fin 2 → ℕ := ![1,4]
    let y : Fin 2 → ℕ := ![4,1]
    Table 10 q g w ![5,6] ∧ Packed g w (fun _ => true) w ∧
    Packed g w S H ∧ Packed g w T K ∧
    charge q S H 1 = 4 ∧ H 1 = 3 ∧ charge q T K 0 = 4 ∧ K 0 = 2 ∧
    counts q ![0,1] x ∧ counts q ![1,0] y ∧
    ¬ x ≤ w ∧ ¬ y ≤ w ∧ ∀ i, 2 * x i + y i = 3 * w i := by
  intro q g w S T H K x y
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩

  · apply table_of_integral <;> try decide +kernel
    intro i k ne v len
    fin_cases i <;> fin_cases k <;> first | exact (ne rfl).elim |
      (norm_num [g,q,Fin.sum_univ_succ] at len ⊢; omega)

  · intro i
    constructor
    · fin_cases i
      · exact ⟨![2,0],by decide +kernel⟩
      · exact ⟨![0,3],by decide +kernel⟩
    intro u bound lt
    have b0 := bound 0
    have b1 := bound 1
    fin_cases i <;> norm_num [avail,debt,g,w,S,H,T,K,Fin.sum_univ_succ] at b0 b1 lt ⊢ <;> omega

  · intro i
    constructor
    · fin_cases i
      · exact ⟨![1,0],by decide +kernel⟩
      · exact ⟨![0,3],by decide +kernel⟩
    intro u bound lt
    have b0 := bound 0
    have b1 := bound 1
    fin_cases i <;> norm_num [avail,debt,g,w,S,H,T,K,Fin.sum_univ_succ] at b0 b1 lt ⊢ <;> omega

  · intro i
    constructor
    · fin_cases i
      · exact ⟨![2,0],by decide +kernel⟩
      · exact ⟨![0,1],by decide +kernel⟩
    intro u bound lt
    have b0 := bound 0
    have b1 := bound 1
    fin_cases i <;> norm_num [avail,debt,g,w,S,H,T,K,Fin.sum_univ_succ] at b0 b1 lt ⊢ <;> omega

  all_goals first | decide +kernel | (unfold counts Function.Injective; decide +kernel)

#print axioms mixed_edge

/- With i first, the j-demand exceeds the first cut prefix. The second
block is feasible at its full hit counts and at the rounded demands. -/
set_option maxHeartbeats 1000000 in
theorem rounded_path :
    let q : Fin 3 → Fin 3 → ℕ := ![![0,1,0],![1,0,1],![0,1,0]]
    let g : Fin 3 → Fin 4 → ℤ := ![![20,-20,0,0],![-9,20,8,-22],![0,0,0,20]]
    let w : Fin 4 → ℕ := ![2,1,3,1]
    let S : Fin 3 → Bool := ![true,false,false]
    let T : Fin 3 → Bool := ![false,true,true]
    let H : Fin 3 → ℕ := ![1,1,1]
    let N : Fin 3 → ℕ := ![2,4,1]
    let a : Fin 3 → ℤ := ![0,20,0]
    Table 20 q g w ![20,4,20] ∧ Packed g w (fun _ => true) N ∧ Packed g w S H ∧
    charge q S H 1 = 2 ∧ H 1 < charge q S H 1 ∧ charge q S H 2 = 1 ∧
    (∀ i, T i = true →
      (∑ j, avail g w i j) = N i ∧
      (∀ u : Fin 4 → ℕ, u ≤ avail g w i → (∑ j, u j) < charge q S H i →
        (∑ j, g i j * (u j:ℤ)) ≤ a i) ∧
      a i + debt g w T i < ∑ j, g i j * (avail g w i j:ℤ)) ∧
    counts q ![0,2,1] ![1,3,1] ∧ ![1,3,1] ≤ N := by
  intro q g w S T H N a
  refine ⟨?_,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel⟩

  · apply table_of_integral <;> try decide +kernel
    intro i k ne v len
    fin_cases i <;> fin_cases k <;> first | exact (ne rfl).elim |
      (norm_num [g,q,Fin.sum_univ_succ] at len ⊢; omega)

  · intro i
    constructor
    · fin_cases i
      · exact ⟨![2,0,0,0],by decide +kernel⟩
      · exact ⟨![0,1,3,0],by decide +kernel⟩
      · exact ⟨![0,0,0,1],by decide +kernel⟩
    intro u bound lt
    have b0 := bound 0
    have b1 := bound 1
    have b2 := bound 2
    have b3 := bound 3
    fin_cases i <;> norm_num [avail,debt,g,w,S,H,T,N,Fin.sum_univ_succ] at b0 b1 b2 b3 lt ⊢ <;> first | omega | (have b : u 1 ≤ 1 := b1; omega)

  · intro i
    constructor
    · fin_cases i
      · exact ⟨![1,0,0,0],by decide +kernel⟩
      · exact ⟨![0,1,0,0],by decide +kernel⟩
      · exact ⟨![0,0,0,1],by decide +kernel⟩
    intro u bound lt
    have b0 := bound 0
    have b1 := bound 1
    have b2 := bound 2
    have b3 := bound 3
    fin_cases i <;> norm_num [avail,debt,g,w,S,H,T,N,Fin.sum_univ_succ] at b0 b1 b2 b3 lt ⊢ <;> omega

  · intro i hi
    refine ⟨?_,?_,?_⟩
    · fin_cases i <;> decide +kernel
    · intro u bound lt
      have b0 := bound 0
      have b1 := bound 1
      have b2 := bound 2
      have b3 := bound 3
      fin_cases i <;> norm_num [T] at hi
      all_goals (norm_num [avail,charge,q,g,w,S,H,a,Fin.sum_univ_succ] at b0 b1 b2 b3 lt ⊢; omega)
    fin_cases i <;> decide +kernel
  unfold counts Function.Injective
  decide +kernel

#print axioms rounded_path

end Graviterra.Delay.Prefix

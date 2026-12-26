module
public import TetraStereo.LimitRelations
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Transfer
variable {I J : Type} [Fintype I] [Fintype J]

def naturalImage (A : I → J → ℝ) :=
  Set.range fun z : J → ℕ => evalR A (fun j => (z j:ℝ))

omit [Fintype I] in
theorem shift_lattice (A : I → J → ℝ) (n : J → ℤ) {b : I → ℝ}
    (hb : b ∈ closure (lattice A)) :
    b - evalR A (fun j => (n j:ℝ)) ∈ closure (lattice A) := by
  refine closure_minimal (t := {x | x - evalR A (fun j => (n j:ℝ)) ∈ closure (lattice A)})
    ?_ (isClosed_closure.preimage (continuous_id.sub continuous_const)) hb
  rintro _ ⟨z,rfl⟩
  refine subset_closure ⟨z-n,?_⟩
  ext i
  simp [evalR,mul_sub,sum_sub_distrib]

/-- THREE-LIMIT §3. Uniformly in the target and the chosen point on the
kernel, the signed correction can be made without leaving the positive orthant
if the distance to the boundary is large enough relative to the accuracy. -/
theorem positive_correction (r : ℝ) (h : IsAlgebraic ℚ r) (A : I → J → ℚ⟮r⟯)
    (B : ℝ) (hp : 0 ≤ B) :
    let U i j := (A i j:ℝ)
    let k := (minpoly ℚ r).natDegree - 1
    ∃ C : ℝ, 0 < C ∧ ∀ b, b ∈ closure (lattice U) →
      (∀ i, |b i| ≤ B) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ u : J → ℝ, evalR U u = 0 → (∀ j, C ≤ u j * ε^k) →
      ∃ n : J → ℕ, (∀ j, |(n j:ℝ)-u j| * ε^k ≤ C) ∧
        ∀ i, |b i - evalR U (fun j => (n j:ℝ)) i| ≤ ε := by
  intro U k
  have hs : 0 ≤ size U := zero_le_one.trans (size_one U)
  obtain ⟨C,hC,H⟩ := uniform r h A (B + size U) (add_nonneg hp hs)
  refine ⟨C + 1, by positivity, fun b hb hB ε he he' u hu hmin => ?_⟩
  let n (j) := round (u j)
  let v (j) := (n j : ℝ)
  have e (j : J) : |v j-u j| ≤ 1 := by
    rw [abs_sub_comm]
    exact (abs_sub_round (u j)).trans (by norm_num)
  have bd (i : I) : |(b - evalR U v) i| ≤ B + size U := by
    have g := growth U (v-u) zero_le_one zero_le_one
      (fun j => by simpa using e j) i
    have t : evalR U (v-u) = evalR U v - evalR U u := by
      ext j; simp [evalR,mul_sub,sum_sub_distrib]
    rw [t,hu,sub_zero,mul_one,mul_one] at g
    exact (abs_sub _ _).trans (add_le_add (hB i) g)
  obtain ⟨z,hz,ha⟩ := H _ (shift_lattice U n hb) bd ε he he'
  have hd : 0 < ε^k := by positivity
  have ht (j) : |((n j+z j:ℤ):ℝ)-u j| * ε^k ≤ C+1 := by
    rw [Int.cast_add,add_comm,add_sub_assoc]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) hd.le).trans
    rw [add_mul]
    exact add_le_add (hz j) ((mul_le_of_le_one_left hd.le (e j)).trans (pow_le_one₀ he.le he'))
  have hn (j) : 0 ≤ n j + z j := by
    have f : -(u j*ε^k) ≤ (((n j + z j:ℤ):ℝ)-u j) * ε^k :=
      (neg_le_neg ((ht j).trans (hmin j))).trans (by
        rw [← neg_mul];exact mul_le_mul_of_nonneg_right (neg_abs_le _) hd.le)
    rw [sub_mul] at f
    have g : 0 ≤ ((n j + z j:ℤ):ℝ) := nonneg_of_mul_nonneg_left (by linarith) hd
    exact_mod_cast g
  have cr (j) : ((n j+z j).toNat:ℝ) = ((n j+z j:ℤ):ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (hn j)]
  refine ⟨fun j => (n j+z j).toNat,?_,?_⟩
  · intro j
    simpa only [cr] using ht j
  · intro i
    have hi := ha i
    simpa only [Pi.sub_apply,evalR,cr,Int.cast_add,U,mul_add,sum_add_distrib,← sub_sub] using hi

end Graviterra.Transfer

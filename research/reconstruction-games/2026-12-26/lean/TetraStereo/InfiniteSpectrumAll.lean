module
public import TetraStereo.InfiniteWitness
/-! # Graviterra · All and only the possible coefficients on actual closure labels

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace PolesLift



theorem spectrum {d : ℕ} {c : ℝ} (hd : 0 < d) (allRivals : Bool) :
    (∃ p, p.length = d ∧ attained p c allRivals) ↔
    ∃ r q : ℕ, 0 < r ∧ 0 < q ∧ (d = 1 → q = 1) ∧ (d = 2 → q ≤ r) ∧ c = (r:ℝ)/q := by
  constructor
  · rintro ⟨p,rfl,V,f,C,z,A,W,hc,_,_,_,H,hw,hl⟩
    have disj (j : Poles C z) : Disjoint (wins C z A j) (losses C z A j) :=
      Set.disjoint_left.mpr fun _ h h' => h' (hc.ext _ (Or.inr h))
    by_cases he : p.length = 1
    · obtain ⟨m,rfl⟩ := List.length_eq_one_iff.mp he
      obtain ⟨h,v,g⟩ := Mixed.grade H
      have := Mixed.inhabited H (by simp)
      obtain ⟨n,hn,he',_⟩ := Mixed.safe_eventual g disj hw
      refine ⟨n,1,hn,zero_lt_one,fun _ => rfl,fun e => by simp at e,?_⟩
      apply tendsto_nhds_unique hl
      apply tendsto_const_nhds.congr'
      filter_upwards [he'] with r hr
      simp [hr]
    have := Mixed.inhabited H (by rintro rfl;simp at hd)
    obtain ⟨_,_,a,_,ha,_,_,lim⟩ := Digits.horizon H disj
    have eq := tendsto_nhds_unique hl (lim W hw)
    have h₁ := Rat.num_pos.mpr ha
    have h₂ : (a.num.natAbs:ℤ) = a.num := Int.natAbs_of_nonneg h₁.le
    have h₃ : 0 < a.den := a.den_pos
    have E : c = (a.num.natAbs:ℝ)/a.den := by
      rw [eq,Rat.cast_def,show (a.num:ℝ) = (a.num.natAbs:ℝ) by rw [←Int.cast_natCast,h₂]]
    refine ⟨a.num.natAbs,a.den,by omega,h₃,fun e => (he e).elim,fun e => ?_,E⟩
    have h₄ := (Mixed.endpoints H disj e.ge hw hl).1
    rw [Mixed.denominator,e,E] at h₄
    simp only [Nat.sub_self,List.take_zero,List.prod_nil,Nat.cast_one,div_one] at h₄
    exact Nat.cast_le.mp ((one_le_div (by positivity : 0 < (a.den:ℝ))).mp h₄)

  intro he
  obtain ⟨D,p,C,W,H,hp,hc,H',hw,hl⟩ := (classification hd).mpr he
  have := Mixed.inhabited H (by rintro rfl;simp at hp;omega)
  refine ⟨p,hp,Option D.rows,inferInstance,C,none,Set.range some,W,hc.1,Set.range_nonempty _,
    by simp,fun _ a ha => ?_,?_,price hc hw,by rw [hp];exact hl⟩
  · cases a <;> simp_all
  convert H' using 1
  ext; simp

end PolesLift
end Graviterra.Capped.Depth


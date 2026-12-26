module
public import TetraStereo.FramingUpper
/-! # Graviterra · The selected private rivals have a strictly positive dependence

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable {x : Word d} {g : Gaps d k} {e : ℕ} {u : Gaps e k}
variable {p : Idx d → Idx k} {μ₀ : Idx d → ℝ}

def chosen (g : Gaps d k) (p : Idx d → Idx k) :=
  ∀ i, exclusive g i (p i) ∧ score (g (p i)) (fun _ => 1) = 0

theorem left (h : chosen g p) : ∃ μ : Idx d → ℝ, (∀ i, 0 < μ i) ∧
    ∀ j, ∑ i, μ i * g (p i) j = 0 := by
  let A := of (fun j i => (g (p i) j:ℝ))
  have hz (i) : ∑ j, A j i = 0 := by
    have e := (h i).2
    simp only [score,mul_one] at e
    simp only [A,of_apply,←Int.cast_sum,e,Int.cast_zero]
  have hI : Interior A := by
    by_contra bad
    obtain ⟨z,a,b,ha,hb,hz',hneg⟩ := normalized_separator A bad hz
    have ne : a ≠ b := fun e => zero_ne_one (ha.symm.trans ((congrArg z e).trans hb))
    have hh (j) : 0 ≤ (z j-1)*A j b := by
      by_cases he : j = b
      · simp [he,hb]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hz' j).2)
        (by change (g (p b) j:ℝ) ≤ 0; exact_mod_cast ((h b).1.2 j he).le)
    have he : 0 < ∑ j, (z j-1)*A j b := by
      refine sum_pos' (fun j _ => hh j) ⟨a,mem_univ _,?_⟩
      rw [ha,zero_sub,neg_one_mul,neg_pos]
      change (g (p b) a:ℝ) < 0
      exact_mod_cast (h b).1.2 a ne
    simp only [sub_mul,one_mul,sum_sub_distrib,hz,sub_zero] at he
    exact (hneg b).not_gt he
  obtain ⟨μ,hμ,hA⟩ := hI
  refine ⟨μ,hμ,fun j => ?_⟩
  simpa only [A,mulVec,dotProduct,of_apply,Pi.zero_apply,mul_comm] using congrFun hA j

def drift (p : Idx d → Idx k) (μ : Idx d → ℝ) (u : Gaps e k) (j : Idx e) :=
  ∑ i, μ i * u (p i) j

theorem outside_private (hu : ∀ j, ∃ i, u (p i) j < 0) (hp : ∀ i, 0 < μ₀ i) :
    ∃ t, respects u t ∧ ∀ j, drift p μ₀ t j < 0 := by
  choose a ha using hu
  obtain ⟨R,hR⟩ := (Set.finite_range fun j => drift p μ₀ u j / μ₀ (a j)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt R
  refine ⟨outside u 1 n,outside_order u (by positivity) zero_lt_one,fun j => ?_⟩
  let z := fun i => μ₀ i * ((if u (p i) j < 0 then ((n:ℤ)+1)*1 else 0 : ℤ) : ℝ)
  have hz (i) : 0 ≤ z i := by
    unfold z
    apply mul_nonneg (hp i).le
    exact_mod_cast (by split <;> omega : (0:ℤ) ≤ if u (p i) j < 0 then ((n:ℤ)+1)*1 else 0)
  have h₁ := single_le_sum (f:=z) (fun i _ => hz i) (mem_univ (a j))
  have h₂ : drift p μ₀ u j / μ₀ (a j) < (n:ℝ) := lt_of_le_of_lt (hR ⟨j,rfl⟩) hn
  have h₃ : drift p μ₀ u j < z (a j) := by
    simp only [z,ite_eq_left (ha j),mul_one,Int.cast_add,Int.cast_natCast,Int.cast_one]
    nlinarith [(div_lt_iff₀ (hp (a j))).mp h₂,hp (a j)]
  simp only [drift,outside,Int.cast_sub,mul_sub,sum_sub_distrib]
  exact sub_neg.mpr (h₃.trans_le h₁)

theorem flow_score (g : Gaps d k) (p : Idx l → Idx k) (μ : Idx l → ℝ) (w : Word d) :
    ∑ i, μ i * score (g (p i)) w = ∑ j, drift p μ g j * w j := by
  simp only [drift,score,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem flow_kills (hp : ∀ i, 0 < μ₀ i) (hz : ∀ j, drift p μ₀ g j = 0)
    (hu : ∀ j, drift p μ₀ u j < 0) (w : Word d) (v : Word e) (hv : ∀ j, 0 ≤ v j)
    (h : ∀ a, 0 ≤ score (g a) w + score (u a) v) : v = 0 := by
  have hh := sum_nonneg (s:=univ) fun i _ => mul_nonneg (hp i).le
    (show (0:ℝ) ≤ score (g (p i)) w + (score (u (p i)) v:ℝ) by exact_mod_cast h (p i))
  simp only [mul_add,sum_add_distrib,flow_score,hz,zero_mul,sum_const_zero,zero_add] at hh
  have hn (i) := mul_nonpos_of_nonpos_of_nonneg (hu i).le
    (show (0:ℝ) ≤ v i by exact_mod_cast hv i)
  have he := (sum_eq_zero_iff_of_nonpos fun i _ => hn i).mp
    (le_antisymm (sum_nonpos fun i _ => hn i) hh)
  funext i
  exact_mod_cast (mul_eq_zero.mp (he i (mem_univ _))).resolve_left (hu i).ne

end Graviterra.Isolation.Framing

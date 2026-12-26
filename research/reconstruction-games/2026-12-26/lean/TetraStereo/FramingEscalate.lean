module
public import TetraStereo.FramingUpper
/-! # Graviterra · Lower bound when the only external threat always loses on the support

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable {x c : Word d} {g : Gaps d k} {u : Idx k → ℤ} {z B : ℤ}

/-- One more rival, with support row c and outside gap z. The other k+1
rivals have support rows g and outside gaps u. -/
def augmented (g : Gaps d k) (u : Idx k → ℤ) (c x : Word d) (z B : ℤ) :=
  ∀ (w : Word d) (v : ℤ), (∀ i, 0 ≤ w i) → 0 ≤ v → 0 < size w + v → size w + v ≤ B →
    ((∀ a, 0 < score (g a) w + u a*v) ∧ 0 < score c w + z*v ↔ ray x w ∧ v = 0)

theorem support (hx : ∀ i, 0 < x i) (hb : size x ≤ B) (hc : ∀ i, 0 < c i)
    (hh : augmented g u c x z B) : isolates g x B := by
  refine ⟨hx,hb,fun w hw => ?_⟩
  have h : 0 < score c w := by
    have he := sum_le_sum (s:=univ) fun i _ => le_mul_of_one_le_left (hw.1 i) (hc i)
    exact hw.2.1.trans_le he
  simpa [h,win] using hh w 0 hw.1 le_rfl (by simpa using hw.2.1) (by simpa using hw.2.2)

theorem dominates (h : isolates g x B) (hc : ∀ i, 0 < c i) (hg : ∀ a i, g a i < c i)
    (a i) : |g a i| ≤ score c x := by
  have h₁ := single_le_sum (f:=fun j => c j*x j)
    (fun j _ => (mul_pos (hc j) (h.pos j)).le) (mem_univ i)
  have h₂ := single_le_sum (f:=fun j => (c j-g a j)*x j)
    (fun j _ => (mul_pos (sub_pos.mpr (hg a j)) (h.pos j)).le) (mem_univ i)
  simp only [sub_mul,sum_sub_distrib] at h₂
  have h₃ := le_mul_of_one_le_right (hc i).le (h.pos i)
  have h₄ := le_mul_of_one_le_right (sub_pos.mpr (hg a i)).le (h.pos i)
  have h₅ := h.center a
  unfold score at *
  rw [abs_le]
  constructor <;> linarith [hc i,hg a i]

theorem escalate (hx : ∀ i, 0 < x i) (hd : 0 < d) (hb : size x + d ≤ B)
    (hc : ∀ i, 0 < c i) (hg : ∀ a i, g a i < c i) (hu : ∀ a, 0 < u a)
    (hh : augmented g u c x z B) :
    B^(d+k) ≤ (size x+d)^d * (2*(d:ℤ)+1)^k * (2*size x)^k * (-z)^k := by
  have h := support hx (by omega) hc hh
  have hx' : 0 < size x := sum_pos (fun i _ => hx i) univ_nonempty
  have hp : 0 < score c x := sum_pos (fun i _ => mul_pos (hc i) (hx i)) univ_nonempty
  have hh' : bounded g (score c x).toNat := by
    intro a i
    rw [Int.toNat_of_nonneg hp.le]
    exact dominates h hc hg a i
  have h₁ := (price_scaled h hh' hd hb).1
  rw [Int.toNat_of_nonneg hp.le] at h₁
  let n := (B-1)/size x
  have hn : 1 ≤ n := (Int.le_ediv_iff_mul_le hx').mpr (by omega)
  have hr : n*size x ≤ B-1 := (Int.le_ediv_iff_mul_le hx').mp le_rfl
  have hr' : B-1 < (n+1)*size x := (Int.ediv_lt_iff_lt_mul hx').mp (by change n < n+1;omega)
  let w := fun i => n*x i
  have e : size w = n*size x := by simp only [w,size,mul_sum]
  have ew (b : Word d) : score b w = n*score b x := by
    simp only [score,w,mul_sum]
    apply sum_congr rfl;intros;ring
  have hf := hh w 1 (fun i => mul_nonneg (by omega) (hx i).le) zero_le_one
    (by rw [e];nlinarith) (by rw [e];omega)
  have hneg : n*score c x ≤ -z := by
    by_contra! he
    have he₁ := hf.mp ⟨fun a => by rw [ew];nlinarith [hu a,h.center a],by rw [ew];linarith⟩
    exact one_ne_zero he₁.2
  have he : score c x * B ≤ 2*size x * (-z) := calc
    _ ≤ score c x * (2*n*size x) := mul_le_mul_of_nonneg_left (by nlinarith) hp.le
    _ = 2*size x * (n*score c x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hneg (by positivity)
  have hB : 0 < B := by omega
  rw [pow_add,mul_assoc _ (((2:ℤ)*size x)^k),←mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ B^k))
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)

end Graviterra.Isolation.Framing

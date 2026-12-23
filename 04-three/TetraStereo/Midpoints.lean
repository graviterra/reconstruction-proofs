module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Graviterra · Finite covariance on an equally spaced midpoint grid
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The Chinese remainder theorem separates the residues of a pair of coprime
periods. A finite sum of squares evaluates the remaining common shift.
-/
@[expose] public section
noncomputable section
namespace Graviterra.Circuit
namespace Midpoint
open Finset
set_option maxHeartbeats 750000

def sample (L k : ℕ) : ℝ := ((k:ℝ) + 1/2) / L
def centered (m : ℕ) (t : ℝ) (u : ℕ) : ℝ := ((u:ℝ) + t) / m - 1/2
def wave (m M k : ℕ) : ℝ := Int.fract ((m:ℝ) * sample M k) - 1/2

variable {m n L M : ℕ}

lemma between {r : ℕ} (hr : r < L) : 0 < sample L r ∧ sample L r < 1 := by
  have hp : (0:ℝ) < L := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  have gt : (r:ℝ)+1 ≤ L := by exact_mod_cast hr
  constructor
  · exact div_pos (by linarith [Nat.cast_nonneg (α:=ℝ) r]) hp
  rw [sample,div_lt_one hp]
  linarith

lemma average (hm : 0 < m) (t : ℝ) :
    ∑ u ∈ range m, centered m t u = t - 1/2 := by
  have pos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have partialSum (N : ℕ) :
      ∑ u ∈ range N, centered m t u =
        (N:ℝ) * (N - 1 + 2*t - m) / (2*m) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,ih,centered]
      push_cast
      field_simp
      ring
  rw [partialSum]
  field_simp
  ring

lemma average_square (hL : 0 < L) :
    12 * (∑ r ∈ range L, (sample L r - 1/2)^2) = (L:ℝ) - 1/L := by
  have pos : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have partialSum (N : ℕ) :
      12 * (∑ r ∈ range N, (sample L r - 1/2)^2) =
      (N:ℝ) * (4*(N:ℝ)^2 - 6*N*L + 3*(L:ℝ)^2 - 1) / (L:ℝ)^2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,mul_add,ih,sample]
      push_cast
      field_simp
      ring
  rw [partialSum]
  field_simp
  ring

lemma blocks (m L : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (m*L), f k = ∑ r ∈ range L, ∑ u ∈ range m, f (u*L+r) := by
  rw [sum_comm (s:=range L)]
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

lemma residue (hm : 0 < m) (hn : 0 < n) {r : ℕ} (hr : r < L) (u : ℕ) :
    wave m (m*n*L) (u*L+r) = centered n (sample L r) (u % n) := by
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have pm : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have pL : (0:ℝ) < L := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  have e : (u%n:ℕ) + (n:ℝ) * ((u/n:ℕ):ℝ) = (u:ℝ) := by
    exact_mod_cast Nat.mod_add_div u n
  have eq : (m:ℝ) * sample (m*n*L) (u*L+r) =
      ((u/n:ℕ):ℝ) + (((u%n:ℕ):ℝ) + sample L r) / n := by
    unfold sample
    push_cast
    field_simp
    rw [← e]
    ring
  have lt : ((u%n:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast Nat.mod_lt u hn
  obtain ⟨pos,small⟩ := between hr
  rw [wave,eq,Int.fract_natCast_add,Int.fract_eq_self.mpr,centered]
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) pos.le) pn.le,
    (div_lt_one pn).mpr (by linarith)⟩

lemma rectangle (hm : 0 < m) (hn : 0 < n) (cop : m.Coprime n) (f g : ℕ → ℝ) :
    (∑ u ∈ range (m*n), f (u%m) * g (u%n)) =
      (∑ i ∈ range m, f i) * ∑ j ∈ range n, g j := by
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product']
  refine sum_bij (fun u _ => (u%m,u%n)) (fun u _ =>
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr (Nat.mod_lt _ hn)⟩)
    ?_ ?_ (fun _ _ => rfl)
  · intro u hu v hv eq
    apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp hu) (mem_range.mp hv)
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp (Prod.mk.inj eq)
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := mem_product.mp h
  let k := Nat.chineseRemainder cop a b
  exact ⟨k.val,mem_range.mpr (Nat.chineseRemainder_lt_mul cop a b hm.ne' hn.ne'),
    Prod.ext (Eq.trans k.prop.1 (Nat.mod_eq_of_lt (mem_range.mp ha)))
      (Eq.trans k.prop.2 (Nat.mod_eq_of_lt (mem_range.mp hb)))⟩


lemma unit_residue (hm : 0 < m) {r : ℕ} (hr : r < L) (u : ℕ) :
    wave m (m*L) (u*L+r) = sample L r - 1/2 := by
  simpa only [Nat.mul_one,centered,Nat.mod_one,Nat.cast_zero,zero_add,Nat.cast_one,div_one]
    using residue hm Nat.one_pos hr u

lemma live (hm : 0 < m) (hM : 0 < M) (dvd : m ∣ M) (k : ℕ) :
    Int.fract ((m:ℝ) * sample M k) ≠ 0 := by
  obtain ⟨L,rfl⟩ := dvd
  have hL : 0 < L := Nat.pos_of_mul_pos_left hM
  have z := unit_residue hm (Nat.mod_lt k hL) (k/L)
  rw [Nat.div_add_mod' k L,wave] at z
  exact ne_of_eq_of_ne (sub_left_inj.mp z) (between (Nat.mod_lt _ hL)).1.ne'

lemma diagonal (hm : 0 < m) (hM : 0 < M) (dvd : m ∣ M) :
    12 * (∑ k ∈ range M, wave m M k * wave m M k) = (M:ℝ) - (m:ℝ)^2 / M := by
  obtain ⟨L,rfl⟩ := dvd
  have hL : 0 < L := Nat.pos_of_mul_pos_left hM
  have pm : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have pL : (0:ℝ) < L := Nat.cast_pos.mpr hL
  rw [blocks]
  have steps (r : ℕ) (hr : r ∈ range L) :
      ∑ u ∈ range m, wave m (m*L) (u*L+r) * wave m (m*L) (u*L+r) =
        (m:ℝ) * (sample L r - 1/2)^2 := by
    simp only [unit_residue hm (mem_range.mp hr),sq,sum_const,card_range,nsmul_eq_mul]
  rw [sum_congr rfl steps,← mul_sum,mul_left_comm,average_square hL,Nat.cast_mul]
  field_simp

lemma pair (hm : 0 < m) (hn : 0 < n) (cop : m.Coprime n)
    (hM : 0 < M) (dvd : m*n ∣ M) :
    12 * (∑ k ∈ range M, wave m M k * wave n M k) =
      (M:ℝ) * (1 / m * (1 / n)) - (m:ℝ) * n / M := by
  obtain ⟨L,rfl⟩ := dvd
  have hL : 0 < L := Nat.pos_of_mul_pos_left hM
  have pm : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have pL : (0:ℝ) < L := Nat.cast_pos.mpr hL
  rw [blocks]
  have steps (r : ℕ) (hr : r ∈ range L) :
      ∑ u ∈ range (m*n), wave m (m*n*L) (u*L+r) * wave n (m*n*L) (u*L+r) =
        (sample L r - 1/2)^2 := by
    have right := residue hn hm (mem_range.mp hr)
    rw [Nat.mul_comm n m] at right
    simp only [residue hm hn (mem_range.mp hr),right]
    rw [Nat.mul_comm m n,rectangle hn hm cop.symm,average hn,average hm,sq]
  rw [sum_congr rfl steps,average_square hL,Nat.cast_mul,Nat.cast_mul]
  field_simp

end Midpoint
end Graviterra.Circuit
end


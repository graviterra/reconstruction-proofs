module
public import TetraStereo.EndpointTable
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.GCD.Basic

/-! Graviterra · Exact integer endpoint cost near a positive rational threshold. -/
@[expose] public noncomputable section
open Finset Graviterra.Absorption Graviterra.Capped
namespace Graviterra.Endpoint

variable {p q b : ℕ} {r δ : ℝ}

def width (q : ℕ) (δ : ℝ) := ⌈1 / ((q:ℝ)*δ)⌉₊

theorem width_lower (hq : 0 < q) (hd : 0 < δ) : 1 ≤ (q:ℝ)*δ * width q δ := by
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (q:ℝ)*δ)).mp (Nat.le_ceil _)

theorem below_width (hq : 0 < q) (hd : 0 < δ) {n : ℕ}
    (hn : n < b * width q δ) (hs : (q:ℝ)*δ*b ≤ 1) :
    (q:ℝ)*δ*n < b + (1:ℝ) := by
  have h : (n:ℝ) < b * (width q δ:ℝ) := by exact_mod_cast hn
  have hw : (width q δ:ℝ) < 1 / ((q:ℝ)*δ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  calc
    _ < (q:ℝ)*δ*(b*(1/((q:ℝ)*δ)+1)) := mul_lt_mul_of_pos_left
      (h.trans_le (mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg _))) (by positivity)
    _ = b + (q:ℝ)*δ*b := by field_simp
    _ ≤ _ := by linarith

/-- For a row with at most its average number of wins, viability forces the
total length to be a full multiple of the block size or pay a unit of slack. -/
theorem count_lower (hb : p+q = b) (hq : 0 < q) (hc : Nat.Coprime p q)
    (hr : (p:ℝ) = r * q) (hd : 0 < δ) (ht : δ ≤ r) (hs : (q:ℝ)*δ*b ≤ 1)
    {n a : ℕ} (ha : b*a ≤ p*n) (hw : 1 ≤ (1+(r-δ))*(a:ℝ) - (r-δ)*n) :
    b * width q δ ≤ n := by
  have hb' : (b:ℝ) = p + (q:ℝ) := by exact_mod_cast hb.symm
  have hpos : 0 < (b:ℝ) := by rw [hb'];positivity
  have eq : (q:ℝ)*δ*n = b*((1+(r-δ))*(a:ℝ)-(r-δ)*n) +
      (1+(r-δ))*((p:ℝ)*n-b*a) := by rw [hb',hr]; ring
  by_contra! hn
  have sm := below_width hq hd hn hs
  have hw' := mul_le_mul_of_nonneg_left hw hpos.le
  have he : b*a = p*n := by
    by_contra hne
    have hlt := Nat.succ_le_of_lt (lt_of_le_of_ne ha hne)
    have hgap : (b:ℝ)*a + 1 ≤ p*(n:ℝ) := by exact_mod_cast hlt
    have big := one_le_mul_of_one_le_of_one_le
      (show 1 ≤ 1+(r-δ) by linarith) (show 1 ≤ (p:ℝ)*n-b*a by linarith)
    linarith
  have cp : Nat.Coprime b p := hb ▸ Nat.coprime_self_add_left.mpr hc.symm
  obtain ⟨m,hm⟩ := cp.dvd_of_dvd_mul_left (show b ∣ p*n from ⟨a,he.symm⟩)
  have he' : (p:ℝ)*n-b*a = 0 := sub_eq_zero.mpr (by exact_mod_cast he.symm)
  rw [he',mul_zero,add_zero,hm,Nat.cast_mul] at eq
  rw [hm,Nat.cast_mul] at hw'
  have enough : 1 ≤ (m:ℝ) * ((q:ℝ)*δ) := by
    apply le_of_mul_le_mul_left _ hpos
    linarith
  have bound : width q δ ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr enough)
  exact hn.not_ge (hm.symm ▸ Nat.mul_le_mul_left b bound)

variable [NeZero b]

def hits (p : ℕ) (z : Fin b → ℕ) (i : Fin b) := ∑ j, if (i+j).val < p then z j else 0

theorem cast_hits (z : Fin b → ℕ) (i : Fin b) :
    (hits p z i:ℝ) = ∑ j, (z j:ℝ) * ((table b p).reward i j:ℝ) := by
  simp [hits,table,mul_ite,apply_ite Rat.cast]

theorem small_row (hp : p ≤ b) (z : Fin b → ℕ) :
    ∃ i, b * hits p z i ≤ p * (∑ j, z j) := by
  have eq : (∑ i, (hits p z i:ℝ)) = p * ((∑ j,z j):ℕ) := by
    simp only [cast_hits]
    rw [sum_comm]
    simp only [← mul_sum,wins hp,Nat.cast_sum,mul_comm]
  by_contra! hn
  have strict (i : Fin b) (_ : i ∈ univ) :
      (p:ℝ)*((∑ j,z j):ℕ) < (b:ℝ)*hits p z i := by exact_mod_cast hn i
  have bad := sum_lt_sum_of_nonempty univ_nonempty strict
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,eq] at bad
  exact (lt_irrefl _) bad

theorem word_lower (hb : p+q = b) (hq : 0 < q) (hc : Nat.Coprime p q)
    (hr : (p:ℝ) = r*q) (hd : 0 < δ) (ht : δ ≤ r) (hs : (q:ℝ)*δ*b ≤ 1)
    {z : Fin b → ℕ} (hw : (table b p).word (r-δ) z) :
    b * width q δ ≤ ∑ j,z j := by
  obtain ⟨i,hi⟩ := small_row (show p ≤ b by omega) z
  refine count_lower hb hq hc hr hd ht hs hi ?_
  rw [cast_hits,Nat.cast_sum,mul_sum,mul_sum,← sum_sub_distrib]
  apply (hw i).trans
  refine sum_le_sum fun j _ => ?_
  simp only [Game.score,terminal,↓reduceIte]
  exact le_of_eq (by ring)

theorem uniform_word (hb : p+q = b) (hq : 0 < q)
    (hr : (p:ℝ) = r*q) (hd : 0 < δ) :
    (table b p).word (r-δ) (fun _ => width q δ) := by
  intro i
  rw [← mul_sum,row hb,hr]
  apply (width_lower hq hd).trans
  exact le_of_eq (by ring)

theorem exact_cost (hb : p+q = b) (hq : 0 < q) (hc : Nat.Coprime p q)
    (hr : (p:ℝ) = r*q) (hd : 0 < δ) (ht : δ ≤ r) (hs : (q:ℝ)*δ*b ≤ 1)
    {C} (model : Encodes C (table b p)) (k : ℕ) :
    Double.Guarantee C (r-δ) k ↔ b * width q δ ≤ k := by
  rw [model.2 _ (sub_nonneg.mpr ht)]
  constructor
  · rintro ⟨z,hz,hw⟩
    exact (word_lower hb hq hc hr hd ht hs hw).trans hz
  · intro h
    exact ⟨_,by simpa using h,uniform_word hb hq hr hd⟩

end Graviterra.Endpoint

module
public import TetraStereo.TransferSlot
@[expose] public section
/-! Graviterra · The first transfer from signed edge coordinates.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
namespace Graviterra.Transfer
open Graviterra.Simple Graviterra.Height
open scoped Classical
set_option maxHeartbeats 1200000

variable {L : AddSubgroup Point} {P H C : Finset Point} {q : Point}
  {g : Point → Point →ₗ[ℝ] ℝ} {p : ℕ} {a Q : V}



open Finset

theorem val_add (x y : V) (i) : val (Simple.add x y) i = val x i + val y i := by
  fin_cases i <;> rfl

theorem val_mul (m : ℕ) (x : V) (i) : val (Simple.mul m x) i = m*val x i := by
  fin_cases i <;> rfl

theorem wt_eq (s : V) : wt s = ∑ i, val s i := by
  simp [wt,Fin.sum_univ_four,val]

theorem pt_add (p : ℕ) (x y : V) : pt p (Simple.add x y) = pt p x + pt p y := by
  ext i; simp [pt,val_add,add_div]

theorem pt_mul (p m : ℕ) (x : V) :
    pt p (Simple.mul m x) = (m:ℝ) • pt p x := by
  ext i; simp [pt,val_mul,mul_div_assoc]

theorem scaled_span (ch : Chart L p a) (eq : pt p Q = q) {y v s : V} {n d : ℕ}
    (h : Span p Q v y n d s) (φ : Point →ₗ[ℝ] ℝ) :
    (d:ℝ)*φ (pt p y) = (n:ℝ)*φ (pt p v) + ∑ i, (val s i:ℝ)*φ (q-unit i) := by
  have e := congrArg (fun x => φ (pt p x)) h
  simp only [pt_add,pt_mul,eq,map_add,map_smul,smul_eq_mul] at e
  have et : (p:ℝ) * φ (pt p s) = ∑ i, (val s i:ℝ)*φ (unit i) := by
    rw [unit_sum (pt p s),mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc]
    exact congrArg (· * φ (unit i)) (mul_div_cancel₀ _ (pos_real ch).ne')
  rw [et] at e
  simp only [map_sub,mul_sub,sum_sub_distrib,← sum_mul,← Nat.cast_sum,← wt_eq]
  linarith

private theorem sum_pos_coeff (r : Geometry L P H C q g)
    {z : Point} (hz : z ∈ C) (s : V) :
    0 ≤ ∑ i, (val s i:ℝ)*g z (q-unit i) :=
  sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (weak r hz (contact (r.axes i))))

theorem sparse (r : Geometry L P H C q g) {z : Point} (hz : z ∈ C) {s : V}
    (sm : (∑ i, (val s i:ℝ)*g z (q-unit i)) ≤ 0)
    (i : Fin 4) (ne : q-unit i ≠ z) : val s i = 0 := by
  have low : (val s i:ℝ)*g z (q-unit i) ≤ 0 :=
    le_trans (single_le_sum (f := fun j => (val s j:ℝ)*g z (q-unit j))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (weak r hz (contact (r.axes j))))
      (mem_univ i)) sm
  by_contra hn
  exact (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    ((r.exposed _ hz).2.2 _ (r.axes i) ne)).not_ge low

theorem no_extreme (r : Geometry L P H C q g) (ch : Chart L p a) (eq : pt p Q = q)
    {v s : V} {d : ℕ} (hv : pt p v ∈ C)
    (ne : ∀ i, pt p v ≠ q - unit i) (hd : 0 < d) (h : Span p Q v v 0 d s) : False := by
  have e := scaled_span ch eq h (g (pt p v))
  rw [(r.exposed _ hv).1,mul_zero,mul_zero,zero_add] at e
  have zero (i) := sparse r hv e.ge i (ne i).symm
  have eh := scaled_span ch eq h (LinearMap.proj 0)
  simp only [zero,Nat.cast_zero,zero_mul,sum_const_zero,add_zero] at eh
  exact (mul_pos (Nat.cast_pos.mpr hd) (positive r hv 0)).ne' eh

theorem spread_iff (s : V) : Spread s ↔ ∀ i, val s i < wt s := by
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃⟩ i
    fin_cases i <;> assumption
  intro h
  exact ⟨h 0,h 1,h 2,h 3⟩

theorem span_win (r : Geometry L P H C q g) (ch : Chart L p a) (eq : pt p Q = q)
    {y v s : V} {n d : ℕ} (hv : pt p v ∈ C) (ne : ∀ i, pt p v ≠ q-unit i)
    (h : Span p Q v y n d s) (mix : Spread s ∨ (0 < n ∧ 0 < wt s)) :
    ∀ z ∈ C, 0 < g z (pt p y) := by
  intro z hz
  by_contra! low
  have e := scaled_span ch eq h (g z)
  have low' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) d) low
  rw [e] at low'
  have nv := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (weak r hz (contact hv))
  have sm := sum_pos_coeff r hz s
  have zc := sparse r hz (s := s) (by linarith)
  have sw : 0 < wt s := mix.elim
    (fun hs => lt_of_le_of_lt (Nat.zero_le _) ((spread_iff s).mp hs 0)) And.right
  obtain ⟨i,hi⟩ : ∃ i, q-unit i = z := by
    by_contra! none
    simp [wt_eq,fun i => zc i (none i)] at sw
  rcases mix with hs|hm
  · have ee : wt s = val s i := by
      rw [wt_eq]
      apply sum_eq_single_of_mem i (mem_univ i)
      intro j _ hj
      exact zc j (fun ej => hj (unit_inj (sub_right_inj.mp (ej.trans hi.symm))))
    exact ((spread_iff s).mp hs i).ne ee.symm
  have hpos := mul_pos (Nat.cast_pos.mpr hm.1)
    ((r.exposed _ hz).2.2 _ hv (by rw [← hi];exact ne i))
  linarith

end Graviterra.Transfer

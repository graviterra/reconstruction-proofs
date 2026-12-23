module
public import TetraStereo.Scale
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


theorem code_formula (p : ℕ) (a x : V) :
    code p a x = dig p a x 0 % 2 + 2*(dig p a x 1 % 2) + 4*(dig p a x 2 % 2)
      + 8*(dig p a x 3 % 2) := by simp [Simple.code,dig,val]

theorem same_code (p : ℕ) (a x y : V) :
    code p a x = code p a y ↔ ∀ i, dig p a x i % 2 = dig p a y i % 2 := by
  rw [code_formula,code_formula]
  constructor
  · intro h i; fin_cases i <;> simp only [Fin.reduceFinMk] <;> omega
  intro h
  simp only [h]

private theorem shift (p : ℕ) (a : V) (x y : Point) (i : Fin 4) :
    basis p a ((2:ℝ)⁻¹ • (x-y)) i = (basis p a x i - basis p a y i)/2 := by
  simp only [basis,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  split <;> ring

theorem eqv (ch : Chart L p a) {x y : V} (lx : pt p x ∈ L) (ly : pt p y ∈ L) :
    code p a x = code p a y ↔ (2:ℝ)⁻¹ • (pt p x - pt p y) ∈ L := by
  rw [same_code,ch.lattice]
  apply forall_congr'
  intro i
  rw [shift,dig_eq ch lx,dig_eq ch ly]
  constructor
  · intro h
    have e : (dig p a x i:ℤ) - dig p a y i =
        2 * ((dig p a x i / 2 : ℕ) - (dig p a y i / 2:ℕ) : ℤ) := by omega
    exact ⟨((dig p a x i / 2 : ℕ) - (dig p a y i / 2:ℕ) : ℤ),(div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
      (by rw [mul_comm]; exact_mod_cast e)⟩
  rintro ⟨z,hz⟩
  have e : (dig p a x i:ℤ) - dig p a y i = z * 2 := by
    exact_mod_cast (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mp hz
  omega

def Digit (L : AddSubgroup Point) (C : Finset Point) (p : ℕ) (q : Point) (x : V) :=
  pt p x ∈ L ∧ q - pt p x ∈ vertices C q

theorem represent (r : Geometry L P H C q g) (ch : Chart L p a) {v : Point}
    (hv : v ∈ vertices C q) : ∃ x, pt p x = q-v ∧ Digit L C p q x := by
  have lv := L.sub_mem (r.lattice _ (top_vertex _ _)) (r.lattice v hv)
  obtain ⟨x,hx⟩ := pt_exists ch lv (sub_nonneg.mpr (r.upper _ hv))
  exact ⟨x,hx,by simpa [Digit,hx] using And.intro lv hv⟩

theorem coverage (r : Geometry L P H C q g) (ch : Chart L p a)
    (k : ℕ) (hk : k < 16) : ∃ v, Digit L C p q v ∧ code p a v = k := by
  let t : Fin 4 → ℕ := ![k%2,k/2%2,k/4%2,k/8%2]
  let b := (t 1:ℝ) / p
  let x : Point := fun i => if i=1 then b else
    (t i:ℝ) - ((2*p - val a i : ℕ) : ℝ)*b
  have valx (i) : basis p a x i = (t i:ℝ) := by
    simp only [basis,x,ite_true]
    split
    · subst i;exact mul_div_cancel₀ _ (pos_real ch).ne'
    ring
  have lx := (ch.lattice x).mpr (fun i => ⟨t i,by rw [Int.cast_natCast,valx]⟩)
  obtain ⟨v,hv,y,ly,ey⟩ := r.parity _ (L.sub_mem lx (r.lattice _ (top_vertex _ _)))
  obtain ⟨w,hw,mw⟩ := represent r ch hv
  have eq : (2:ℝ)⁻¹ • (x - pt p w) = y := by
    rw [hw,show x-(q-v) = y+y by rw [ey];abel,← two_smul ℝ,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
  have digit (i : Fin 4) : dig p a w i % 2 = t i % 2 := by
    obtain ⟨z,hz⟩ := (ch.lattice _).mp (eq.symm ▸ ly) i
    rw [shift,valx,dig_eq ch mw.1] at hz
    have e : (t i:ℤ) - dig p a w i = z*2 := by
      exact_mod_cast (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mp hz
    omega
  refine ⟨w,mw,?_⟩
  rw [code_formula]
  simp only [digit]
  change k%2%2 + 2*(k/2%2%2) + 4*(k/4%2%2) + 8*(k/8%2%2) = k
  omega

end Graviterra.Transfer

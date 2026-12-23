module
public import TetraStereo.TransferFixed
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



private theorem mod_slot {x b u m : ℕ} (small : u ≤ 2*p)
    (e : x + (2*p-u)*b = m*p) :
    x % (2*p) = (u*b + p*(m%2)) % (2*p) := by
  have eq : x + (2*p)*b = u*b + p*(m%2) + (2*p)*(m/2) := by
    calc
      _ = x + ((2*p-u)+u)*b := by rw [Nat.sub_add_cancel small]
      _ = m*p + u*b := by rw [add_mul,← add_assoc,e]
      _ = (m%2+2*(m/2))*p + u*b := by rw [Nat.mod_add_div]
      _ = _ := by ring
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun z => z % (2*p)) eq

theorem digit_slot (ch : Chart L p a) {x : V} (lx : pt p x ∈ L)
    {i : Fin 4} (hi : i ≠ 1) :
    val x i % (2*p) = (val a i*x.b + p*(dig p a x i%2)) % (2*p) := by
  apply mod_slot (ch.small i)
  have h := dig_eq ch lx i
  simp only [basis,ite_eq_right hi,pt] at h
  change (val x i:ℝ)/p + ((2*p-val a i:ℕ):ℝ)*(x.b/(p:ℝ)) = _ at h
  have hp := pos_real ch
  field_simp at h
  exact_mod_cast (show (val x i:ℝ) + ((2*p-val a i:ℕ):ℝ)*x.b = dig p a x i * (p:ℝ) by linarith)

theorem bounded (r : Geometry L P H C q g) (ch : Chart L p a)
    (eq : pt p Q = q) {f} (good : Correct L C p q a f)
    {k : ℕ} (hk : free p a Q k) : slot p k a Q (f k) := by
  have b := digit_bounds r ch eq good hk
  obtain ⟨hd,hc⟩ := good k (by simp only [free,Bool.and_eq_true,decide_eq_true_eq] at hk;exact hk.1)
  rw [code_formula] at hc
  have e₀ : dig p a (f k) 0%2 = k%2 := by omega
  have e₁ : dig p a (f k) 1%2 = k/2%2 := by omega
  have e₂ : dig p a (f k) 2%2 = k/4%2 := by omega
  have e₃ : dig p a (f k) 3%2 = k/8%2 := by omega
  refine ⟨b 0,b 1,b 2,b 3,e₁,?_,?_,?_⟩
  · have h := digit_slot ch hd.1 (i := 0) (by decide);rw [e₀] at h;exact h
  · have h := digit_slot ch hd.1 (i := 2) (by decide);rw [e₂] at h;exact h
  have h := digit_slot ch hd.1 (i := 3) (by decide);rw [e₃] at h;exact h

private theorem mod_zero {x b u : ℕ} (small : u ≤ 2*p)
    (e : x%p = u*b%p) : p ∣ x + (2*p-u)*b := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod,e,Nat.mod_add_mod,← add_mul,Nat.add_sub_of_le small]
  rw [mul_comm 2,mul_assoc,Nat.mul_mod_right]

theorem on_lattice (ch : Chart L p a) {y : V} (hy : Simple.on p a y) :
    pt p y ∈ L := by
  simp only [Simple.on,Bool.and_eq_true,beq_iff_eq] at hy
  refine (ch.lattice _).mpr (fun i => ?_)
  by_cases e : i = 1
  · subst i
    refine ⟨y.b,?_⟩
    simp [basis,pt,val];exact mul_div_cancel₀ _ (pos_real ch).ne'
  have he : val y i%p = val a i*y.b%p := by
    fin_cases i
    · exact hy.1.1
    · exact (e rfl).elim
    · exact hy.1.2
    exact hy.2
  obtain ⟨z,hz⟩ := mod_zero (ch.small i) he
  refine ⟨z,?_⟩
  have h : (val y i:ℝ) + ((2*p-val a i:ℕ):ℝ)*y.b = (p:ℝ)*z := by exact_mod_cast hz
  simp only [basis,ite_eq_right e,pt,Int.cast_natCast]
  change (val y i:ℝ)/p + ((2*p-val a i:ℕ):ℝ)*(y.b/(p:ℝ)) = _
  have hp := pos_real ch
  field_simp
  linarith

end Graviterra.Transfer

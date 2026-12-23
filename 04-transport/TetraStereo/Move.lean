module
public import TetraStereo.Expose

@[expose] public section
/-!
# Graviterra · Moving a first appearance to every sufficiently large cost
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
namespace Graviterra.Cost

open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

/-- A bounded perturbation at the required residue. Its a and k entries
have no common prime, and j is zero, so shifts stay primitive. -/
theorem adjust (F : Finset (J → ℕ)) (L : ℕ) (pos : 0 < L)
    (level : ∀ x ∈ F, size x = L) (a j k : J) (ak : a ≠ k) (jk : j ≠ k)
    (q : J → ℕ) (hq : q ∈ F) (v : J → ℕ) (vj : v j = 0) (va : 0 < v a)
    (unitC : Nat.Coprime L (v a * val v q))
    (low : ∀ x ∈ F, x ≠ q → val v q < val v x) :
    ∃ B : ℕ, ∀ T : ℕ, L ≤ T → ∃ b : J → ℕ,
      val b q ≡ T [MOD L] ∧ (∀ x, val b x ≤ B * size x) ∧
      (∀ x ∈ F, x ≠ q → val b q < val b x) ∧
      ∀ H : ℕ, primitive (fun i => H + b i) := by
  let D := L * (L + 1)
  refine ⟨(L + D) * v a * size v + 1, fun T big => ?_⟩
  obtain ⟨t,ht,eq⟩ := residue L _ pos unitC (T-q k)
  let r := t + D
  let m := r * v a
  let b i := m * v i + unit k i
  have value (x) : val b x = m * val v x + x k := by
    unfold b
    rw [value_add,value_scale,value_unit]
  have bound := (part q k).trans_eq (level _ hq)
  refine ⟨b,?_,?_,?_,?_⟩
  · have modR : r ≡ t [MOD L] := by
      have d : D ≡ 0 [MOD L] := (dvd_mul_right L _).modEq_zero_nat
      simpa only [add_zero] using d.add_left t
    have step := ((modR.mul_left (v a * val v q)).trans eq).add_right (q k)
    rw [value,show m * val v q = v a * val v q * r by unfold m; ring]
    rwa [Nat.sub_add_cancel (bound.trans big)] at step
  · intro x
    rw [value,add_mul,one_mul,mul_assoc ((L + D) * v a)]
    have w : m ≤ (L+D)*v a := Nat.mul_le_mul_right _ (Nat.add_le_add_right ht.le D)
    exact Nat.add_le_add (Nat.mul_le_mul w (value_bound v x)) (part x k)
  · intro x hx ne
    have wide : L < D := by unfold D; nlinarith
    have gap : L < m := lt_of_lt_of_le (show L < r by unfold r; omega)
      (Nat.le_mul_of_pos_right _ va)
    have cut := Nat.mul_le_mul_left m (show val v q + 1 ≤ val v x from low _ hx ne)
    rw [mul_add,mul_one] at cut
    rw [value,value]
    omega
  intro H p prime all
  have d : p ∣ H := by simpa [b,unit,jk,vj] using all j
  have da : p ∣ m * v a := by
    simpa [b,unit,ak] using (Nat.dvd_add_iff_right d).mpr (all a)
  have dk : p ∣ m * v k + 1 := by
    simpa [b,unit] using (Nat.dvd_add_iff_right d).mpr (all k)
  have dm : p ∣ m := (prime.dvd_mul.mp da).elim id (fun h => dvd_mul_of_dvd_right h _)
  exact prime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left dm _)).mpr dk)

/-- The supporting level L becomes T, with strict control of everything
below it, above it and tied in the original first layer. -/
theorem move (F : Finset (J → ℕ)) (live : F.Nonempty) (L : ℕ) (pos : 0 < L)
    (level : ∀ x ∈ F, size x = L) (all : ∀ x ∈ F, primitive x)
    (a j k : J) (aj : a ≠ j) (ak : a ≠ k) (jk : j ≠ k) :
    ∃ q ∈ F, ∃ K : ℕ, ∀ T : ℕ, K ≤ T →
      ∃ w : J → ℕ, (∀ i, 0 < w i) ∧ primitive w ∧
      (∃ e, Realizes w e) ∧ val w q = T ∧
      (∀ x, size x < L → val w x < T) ∧
      (∀ x, L < size x → T < val w x) ∧
      ∀ x ∈ F, x ≠ q → T < val w x := by
  obtain ⟨q,hq,v,vj,va,cp,low⟩ := prime_exposure F live L pos level all a j aj
  obtain ⟨B,perturbation⟩ := adjust F L pos level a j k ak jk q hq v vj va cp low
  refine ⟨q,hq,L + B*L + (B*L + 1)*L,fun T big => ?_⟩
  obtain ⟨b,congr,lim,uniq,prim⟩ := perturbation T (by omega)
  have bq := lim q
  rw [level _ hq] at bq
  obtain ⟨H,d⟩ := congr.dvd'
  have ts : H*L + val b q = T := by rw [mul_comm H,←d]; omega
  have hp : B*L < H := by
    by_contra! small
    have bound := Nat.mul_le_mul_right L small
    rw [add_mul,one_mul] at big
    omega
  let w i := H + b i
  have positive (i) : 0 < w i := by unfold w; omega
  have value (x) : val w x = H*size x + val b x := by
    simp [val,w,add_mul,sum_add_distrib,mul_sum,size]
  refine ⟨w,positive,prim H,realize w positive (prim H),by rw [value,level _ hq,ts],?_,?_,?_⟩
  · intro x hx
    have bound := (lim x).trans (Nat.mul_le_mul_left B hx.le)
    have gap := Nat.mul_le_mul_left H (show size x + 1 ≤ L from hx)
    rw [mul_add,mul_one] at gap
    rw [value]
    omega
  · intro x hx
    have gap := Nat.mul_le_mul_left H (show L + 1 ≤ size x from hx)
    rw [mul_add,mul_one] at gap
    rw [value]
    omega
  intro x hx ne
  rw [value,level _ hx,←ts]
  exact Nat.add_lt_add_left (uniq _ hx ne) _

#print axioms move
end Graviterra.Cost

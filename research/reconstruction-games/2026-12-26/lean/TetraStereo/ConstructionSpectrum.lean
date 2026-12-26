module
public import TetraStereo.Construction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Vandermonde
/-! Graviterra • observability from a simple visible spectrum. -/
open Matrix
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ} {K : Type} [Field K]

theorem eigen_power {T : Mat n K} {x : Vec n K} {a : K} (hx : T *ᵥ x = a • x) (k : ℕ) :
    T^k *ᵥ x = a^k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,
      hx,smul_smul,mul_comm]

theorem observation_det {T U : Mat n K} (a : Vec n K) (ha : Function.Injective a)
    (hx : ∀ j, T *ᵥ Uᵀ j = a j • Uᵀ j) (hv : ∀ j, U 0 j ≠ 0) :
    (obs T).det ≠ 0 ∧ U.det ≠ 0 := by
  have hh : obs T * U = (Matrix.vandermonde a)ᵀ * diagonal (fun j => U 0 j) := by
    ext i j
    change (T^i.val *ᵥ Uᵀ j) 0 = _
    rw [eigen_power (hx j),Matrix.mul_diagonal]
    simp [Matrix.vandermonde_apply]
  have hdet : (obs T * U).det ≠ 0 := by
    rw [hh,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr ha)
      (Finset.prod_ne_zero_iff.mpr (fun j _ => hv j))
  simpa [Matrix.det_mul] using hdet

theorem eigen_relation {T U : Mat n K} (a c : Vec n K)
    (hx : ∀ j, T *ᵥ Uᵀ j = a j • Uᵀ j)
    (hr : ∀ j, (a j)^(n+1) = ∑ k, c k * (a j)^k.val)
    (hu : U.det ≠ 0) (y : Vec n K) :
    T^(n+1) *ᵥ y = fun i => ∑ k, ((T^k.val) *ᵥ y) i * c k := by
  obtain ⟨v,rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu))) y
  have hp (k : ℕ) (i : Fin (n+1)) :
      (T^k *ᵥ U *ᵥ v) i = ∑ j, a j ^ k * U i j * v j := by
    rw [Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec,dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (T^k *ᵥ Uᵀ j) i * v j = _
    rw [eigen_power (hx j)];rfl
  ext i
  simp only [hp,hr,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

def companion (c : Vec n K) : Mat n K := Matrix.of fun i =>
  Fin.lastCases (c i) (fun j => if i = j.succ then 1 else 0)

theorem companion_step (c : Vec n K) (j : Fin n) (i : Fin (n+1)) :
    companion c i j.castSucc = if i = j.succ then 1 else 0 := by simp [companion]

theorem recurrence_frame {T : Mat n ℝ} (c : Vec n ℚ)
    (hr : T^(n+1) *ᵥ start T = fun i => ∑ k, ((T^k.val) *ᵥ start T) i * castv c k) :
    T * frame T = frame T * cast (companion c) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change (T *ᵥ T^n *ᵥ start T) i = _
    rw [Matrix.mulVec_mulVec,← pow_succ',hr,Matrix.mul_apply]
    simp [frame, cast, companion, castv]
  · change (T *ᵥ (fun a => frame T a k.castSucc)) i = _
    rw [frame_step, Matrix.mul_apply]
    have eq : ∀ j, cast (companion c) j k.castSucc = if j = k.succ then 1 else 0 := by
      intro j;by_cases he : j=k.succ <;> simp [cast,companion_step,he]
    simp [eq]

abbrev cmplx (T : Mat n ℝ) : Mat n ℂ := T.map Complex.ofRealHom

theorem real_spectral_model (T : Mat n ℝ) (a : Vec n ℂ) (c : Vec n ℚ)
    (ha : Function.Injective a)
    (hp : ∀ j, (a j)^(n+1) = ∑ k, (c k : ℂ) * (a j)^k.val)
    (h : ∀ j, ∃ x : Vec n ℂ, cmplx T *ᵥ x = a j • x ∧ x 0 ≠ 0) :
    (obs T).det ≠ 0 ∧ T * frame T = frame T * cast (companion c) := by
  choose x hx hv using h
  let U : Mat n ℂ := Matrix.of fun i j => x j i
  have hu : ∀ j, cmplx T *ᵥ Uᵀ j = a j • Uᵀ j := hx
  obtain ⟨h1,h2⟩ := observation_det a ha hu hv
  refine ⟨?_,recurrence_frame c ?_⟩
  · have hobs : obs (cmplx T) = Complex.ofRealHom.mapMatrix (obs T) := by
      ext i j
      change ((T.map Complex.ofRealHom)^i.val) 0 j = _
      rw [← Matrix.map_pow];rfl
    rw [hobs, ← RingHom.map_det] at h1
    exact fun hdet => h1 (by rw [hdet,map_zero])
  · have hr := eigen_relation a (fun k => (c k : ℂ)) hu hp h2 (Complex.ofRealHom ∘ start T)
    ext i
    apply Complex.ofReal_injective
    have aux (k : ℕ) :
        (cmplx T ^ k *ᵥ (Complex.ofRealHom ∘ start T)) i = ((T^k *ᵥ start T) i : ℂ) := by
      unfold cmplx
      rw [← Matrix.map_pow,← RingHom.map_mulVec]
      rfl
    have hi := congrFun hr i
    simp only [aux] at hi
    simpa [castv] using hi

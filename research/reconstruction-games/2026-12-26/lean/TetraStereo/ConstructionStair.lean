module
public import TetraStereo.ConstructionFeedback
public import TetraStereo.ConstructionAffine
/-! Graviterra • observable staircase matrices for the additional-continuation construction. -/
open Matrix
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

def Stair (T : Mat n ℝ) : Prop :=
  ∀ j : Fin n, ∃ a b : ℝ, a ≠ 0 ∧ ∀ i, T i j.succ =
    (if i = j.castSucc then a else 0) + if i = j.succ then b else 0

theorem stair_observable {T : Mat n ℝ} (h : Stair T) : (obs T).det ≠ 0 := by
  have hp (k : ℕ) (j : Fin (n+1)) :
      (k < j.val → (T^k) 0 j = 0) ∧ (k = j.val → (T^k) 0 j ≠ 0) := by
    induction k generalizing j with
    | zero =>
      constructor
      · intro hj
        have : (0 : Fin (n+1)) ≠ j := Fin.ne_of_val_ne (by simp;omega)
        simp [this]
      · intro hj
        have : j = 0 := Fin.ext hj.symm
        simp [this]
    | succ k ih =>
      refine Fin.cases (by simp) (fun l => ?_) j
      obtain ⟨a,b,ha,he⟩ := h l
      rw [pow_succ, Matrix.mul_apply]
      simp only [he,mul_add, Finset.sum_add_distrib,mul_ite,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      constructor
      · intro hj
        rw [(ih l.succ).1 (by omega),(ih l.castSucc).1 (Nat.lt_of_succ_lt_succ hj)]
        simp
      · intro hj
        rw [(ih l.succ).1 (by omega),zero_mul,add_zero]
        exact mul_ne_zero ((ih l.castSucc).2 (Nat.succ.inj hj)) ha
  have ht : (obs T).IsLowerTriangular := fun i j hij => (hp _ _).1 hij
  rw [Matrix.det_of_isLowerTriangular _ ht]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (hp _ _).2 rfl

theorem stair_restore (c : Vec n ℝ) {T : Mat n ℝ} (h : Stair T) : Stair (restore c T) := by
  intro j
  obtain ⟨a,b,ha,he⟩ := h j
  refine ⟨a,b,ha,fun i => ?_⟩
  rw [restore_unchanged _ _ _ _ j.succ_ne_zero, he i]



theorem restore_fixed (c : Vec n ℝ) {T : Mat n ℝ} (h : Stair T) :
    restore c T * frame (restore c T) = frame (restore c T) * companion c := by
  let S := restore c T
  have ho := stair_observable h
  have hs := stair_observable (stair_restore c h)
  have hstep (j : Fin n) :
      S *ᵥ (frame T)ᵀ j.castSucc = (frame T)ᵀ j.succ := by
    rw [show S = _ from rfl,restore_mulVec,Matrix.transpose_apply,frame_head ho,
      Pi.single_eq_of_ne j.castSucc_ne_last,zero_smul,add_zero]
    exact frame_step T j
  have hcols (j : Fin (n+1)) : (frame T)ᵀ j = S^j.val *ᵥ start T := by
    induction j using Fin.induction with
    | zero =>
      funext i
      change (T^0 *ᵥ start T) i = (S^0 *ᵥ start T) i
      simp
    | succ j ih =>
      rw [←hstep,ih, Matrix.mulVec_mulVec,←pow_succ'];rfl
  have hstart : start S = start T := by
    have he : obs S *ᵥ start T = Pi.single (Fin.last n) 1 := by
      funext j
      change (S^j.val *ᵥ start T) 0 = _
      rw [← hcols, Matrix.transpose_apply, frame_head ho]
    rw [start,←he, Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hs),Matrix.one_mulVec]
  have hf : frame S = frame T := by
    ext i j
    change (S^j.val *ᵥ start S) i = ((frame T)ᵀ j) i
    rw [hcols,hstart]
  change S * frame S = frame S * companion c
  rw [hf]
  exact restore_conjugates c T (companion c) (companion_step c)
    (fun i => by simp [companion]) ho

def seed (n : ℕ) (a τ : ℝ) : Mat (n+1) ℝ := Matrix.of fun i j =>
  (if i.val+1 = j.val then (if j = Fin.last _ then -τ else a) else 0) +
    if i = j ∧ j = Fin.last _ then τ else 0

theorem seed_stair {a τ : ℝ} (ha : a ≠ 0) (ht : τ ≠ 0) : Stair (seed n a τ) := by
  intro j
  refine ⟨if j.succ = Fin.last _ then -τ else a,if j.succ = Fin.last _ then τ else 0,
    by split <;> simp [ha,ht],fun i => ?_⟩
  have he : i.val+1 = j.succ.val ↔ i = j.castSucc := by simp [Fin.ext_iff]
  simp only [seed, Matrix.of_apply,he]
  split_ifs <;> simp_all

theorem seed_trace (a τ : ℝ) : (seed n a τ).trace = τ := by
  simp [Matrix.trace,seed]

def trial (a : ℝ) (c : Vec (n+1) ℝ) (r : ℝ) :=
  let τ := (companion c).trace
  seed n a (τ+r) + (restore c (seed n a τ) - seed n a τ)

theorem trial_zero (a : ℝ) (c : Vec (n+1) ℝ) :
    trial a c 0 = restore c (seed n a (companion c).trace) := by simp [trial]

theorem trial_trace {a : ℝ} (ha : a ≠ 0) (c : Vec (n+1) ℝ)
    (ht : (companion c).trace ≠ 0) (r : ℝ) :
    (trial a c r).trace = (companion c).trace + r := by
  let h := stair_observable (seed_stair (n := n) ha ht)
  simp [trial,Matrix.trace_add,Matrix.trace_sub,seed_trace,← orbit_eq c h,orbit_trace c h]

theorem trial_head {a : ℝ} (ha : a ≠ 0) (c : Vec (n+1) ℝ)
    (ht : (companion c).trace ≠ 0) (r : ℝ) :
    trial a c r 0 0 = 0 := by
  have hd i (hi : i ≠ 0) : trial a c r i i = seed n a ((companion c).trace+r) i i := by
    simp [trial,restore_unchanged _ _ _ _ hi]
  have he : (trial a c r).trace = (seed n a ((companion c).trace+r)).trace :=
    (trial_trace ha c ht r).trans (seed_trace a _).symm
  simp only [Matrix.trace,Fin.sum_univ_succ,Matrix.diag_apply,fun i : Fin (n+1) => hd _ i.succ_ne_zero,
    add_left_inj] at he
  rw [he]
  simp [seed]


module
public import TetraStereo.ConstructionDense
public import TetraStereo.LawRecognition
/-! Graviterra • transfer the prescribed-law density statement to the physical game. -/
open Matrix Filter Topology
open Graviterra.Laws Graviterra.Absorption
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ} {K : Type} [Field K]

abbrev Index (n : ℕ) := Option (Fin (n+1))

def bonus (i : Index n) : K :=
  match i with
  | none => 1/2
  | some k => if k=0 then -1/2 else 0

def reward (q : Aux n K) (i j : Index n) : K :=
  q.1 (plain 0 i) (plain 0 j) + bonus j * q.2.1 (plain 0 i) +
    bonus i * q.2.2.1 (plain 0 j) + bonus i * bonus j * q.2.2.2

def unlift (x : Vec n ℝ) (χ : ℝ) : Index n → ℝ
  | none => x 0/2 + χ
  | some j => if j=0 then x 0/2 - χ else x j

theorem pack_unlift (x : Vec n ℝ) (χ : ℝ) : pack 0 (unlift x χ) = augment x χ := by
  funext i
  cases i with
  | none => simp [pack,unlift,augment]
  | some j => by_cases hj : j=0 <;> simp [pack,unlift,augment,hj]

theorem unlift_pack (x : Index n → ℝ) :
    unlift (agg (pack 0 x)) (pack 0 x none) = x := by
  apply (pack_equiv 0).1
  rw [pack_unlift]
  funext i;cases i <;> rfl

def compiled (q : Aux n ℚ) : Index n → Index n → ℚ :=
  let l := q.2.2.2
  reward (q.1 + adjust q.2.1 q.2.2.1 l,l • q.2.1,l • q.2.2.1,l)

theorem reward_cast (q : Aux n ℚ) (x y : Vec n ℝ) (i j : Index n) :
    reward (exposePoint (liftAux q,x,y)).1 i j = (compiled q i j : ℝ) := by
  have h (k : Index n) : ((bonus k : ℚ):ℝ) = bonus k := by
    cases k with
    | none => simp [bonus]
    | some k => by_cases he : k = 0 <;> simp [bonus,he]
  simp [compiled,reward,exposePoint,liftAux,cast,adjust,castv,h]

theorem transform_compiled (q : Aux n ℚ) :
    transform 0 (compiled q) = assemble q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  ext i j
  cases i <;> cases j <;>
    simp [transform,pull,compiled,reward,bonus,adjust,assemble,augment,extQ,plain] <;>
    (try split_ifs) <;> subst_vars <;> ring

theorem point_support {α : ℝ} (hd : (minpoly ℚ α).natDegree = n+1)
    (q : Aux n ℚ) (X Y : Vec n ℝ) (hl : q.2.2.2 ≠ 0)
    (hL : Legal (mask n ℚ) (q.1 + adjust q.2.1 q.2.2.1 q.2.2.2))
    (hr : cast q.1 *ᵥ Y = α • (mask n ℝ *ᵥ Y)) (he : X ᵥ* cast q.1 = α • (X ᵥ* mask n ℝ))
    (x y : Index n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hx' : x = unlift X (-(castv q.2.1 ⬝ᵥ X)))
    (hy' : y = unlift Y (-(castv q.2.2.1 ⬝ᵥ Y))) :
    (∀ j, j ≠ 0 → compiled q (some j) (some j) = 0) ∧
    whole α (compiled q) (physical 0) y ∧ whole α (tr (compiled q)) (physical 0) x ∧
    Single α (compiled q) (physical 0) y ∧ Single α (tr (compiled q)) (physical 0) x := by
  have heq : mask n ℝ = cast (mask n ℚ) := cast_mask.symm
  have ha : whole α (assemble q.1 q.2.1 q.2.2.1 q.2.2.2) (extQ (coarse 0)) (pack 0 y) := by
    erw [hy', pack_unlift,split_iff hl]
    rw [heq] at hr
    exact ⟨congrFun hr,by simp [coeff,agg,augment,dotProduct,castv]⟩
  have hb : whole α (tr (assemble q.1 q.2.1 q.2.2.1 q.2.2.2)) (extQ (coarse 0)) (pack 0 x) := by
    erw [hx',pack_unlift,assemble_tr,split_iff hl]
    rw [heq] at he
    refine ⟨fun i => ?_,by simp [coeff,agg,augment,dotProduct,castv]⟩
    have he' : X ᵥ* cast (mask n ℚ) = cast (mask n ℚ) *ᵥ X := by
      rw [←Matrix.mulVec_transpose]
      have hm : (cast (mask n ℚ))ᵀ = cast (mask n ℚ) := by
        ext i j
        by_cases h : i=j
        · subst j; rfl
        · simp [cast,mask,h,Ne.symm h]
      rw [hm]
    rw [he'] at he
    simpa [linQ,agg,augment,Matrix.vecMul,Matrix.mulVec,dotProduct,cast,tr,mask,coarse,mul_comm]
      using congrFun he i
  have hp : pair (extQ (coarse 0)) (pack 0 x) (pack 0 y) ≠ 0 := by
    rw [pair_ext]
    have h := mask_dot_pos (aggregate_pos 0 hx) (aggregate_pos 0 hy)
    rw [heq] at h
    exact h.ne'
  have hq := simple (show (minpoly ℚ α).natDegree = Fintype.card (Fin (n+1)) by simpa)
    ha (by rw [coarse_trans]; exact hb) hp (by simp [assemble,extQ,augment,hl])
  have hq' : Single α (tr (assemble q.1 q.2.1 q.2.2.1 q.2.2.2))
      (extQ (coarse 0)) (pack 0 x) := by
    refine simple (x:=pack 0 y) (by simpa) hb ?_ ?_ ?_
    · rw [coarse_trans]
      exact ha
    · unfold pair
      rw [swap_linQ]
      change pair (tr (extQ (coarse 0))) (pack 0 x) (pack 0 y) ≠ 0
      rw [tr_ext,coarse_trans];exact hp
    · simpa [tr,assemble,extQ,augment] using hl
  refine ⟨?_,(physical_whole 0 y).mp ?_,(physical_whole 0 x).mp ?_,
    (single_pack 0 y).mp ?_,(single_pack 0 x).mp ?_⟩
  · intro j hj
    simpa [compiled,reward,plain,bonus,hj] using hL j j (by simp [mask,hj])
  · rw [transform_compiled];exact ha
  · rw [← transform_tr,transform_compiled];exact hb
  · rw [transform_compiled];exact hq
  · rw [← transform_tr,transform_compiled];exact hq'


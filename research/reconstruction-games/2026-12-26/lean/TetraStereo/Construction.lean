module
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
/-!
Graviterra • matrix restoration for the deterministic game construction.
The first-column formula uses the orbit of a normalized cyclic vector.
-/
open Matrix Filter Topology
namespace Graviterra.Construction
@[expose] public noncomputable section
abbrev Mat (n : ℕ) (K : Type) := Matrix (Fin (n+1)) (Fin (n+1)) K
abbrev Vec (n : ℕ) (K : Type) := Fin (n+1) → K

variable {n : ℕ} {K : Type} [Field K]

def obs (T : Mat n K) : Mat n K := Matrix.of fun i j => (T ^ i.val) 0 j
def start (T : Mat n K) : Vec n K := (obs T)⁻¹ *ᵥ Pi.single (Fin.last n) 1
def frame (T : Mat n K) : Mat n K :=
  Matrix.of fun i j => ((T ^ j.val) *ᵥ start T) i

def applyError (c : Vec n K) (T : Mat n K) : Vec n K :=
  frame T *ᵥ c - T *ᵥ (fun j => frame T j (Fin.last n))

def restore (c : Vec n K) (T : Mat n K) : Mat n K :=
  T + Matrix.of fun i j => if j = 0 then applyError c T i else 0

theorem restore_unchanged (c : Vec n K) (T : Mat n K) (i j : Fin (n+1)) (hj : j ≠ 0) :
    restore c T i j = T i j := by simp [restore,hj]

theorem frame_head {T : Mat n K} (h : (obs T).det ≠ 0) (j : Fin (n+1)) :
    frame T 0 j = (Pi.single (Fin.last n) 1 : Vec n K) j := by
  have eq : (obs T) *ᵥ start T = Pi.single (Fin.last n) 1 := by
    rw [start, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  exact congrFun eq j

theorem frame_step (T : Mat n K) (j : Fin n) :
    T *ᵥ (fun i => frame T i j.castSucc) = (fun i => frame T i j.succ) := by
  change T *ᵥ ((T ^ j.val) *ᵥ start T) = (T ^ (j.val + 1)) *ᵥ start T
  rw [Matrix.mulVec_mulVec, pow_succ']

theorem restore_mulVec (c : Vec n K) (T : Mat n K) (x : Vec n K) :
    restore c T *ᵥ x = T *ᵥ x + x 0 • applyError c T := by
  rw [restore, Matrix.add_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Coordinates in the orbit basis are prescribed exactly, even over the rationals. -/
theorem restore_conjugates (c : Vec n K) (T C : Mat n K)
    (hs : ∀ (j : Fin n) i, C i j.castSucc = if i = j.succ then 1 else 0)
    (hl : ∀ i, C i (Fin.last n) = c i)
    (h : (obs T).det ≠ 0) :
    restore c T * frame T = frame T * C := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change (restore c T *ᵥ (fun a => frame T a (Fin.last n))) i = _
    rw [restore_mulVec, frame_head h, Pi.single_eq_same, one_smul, applyError,
      add_sub_cancel, Matrix.mul_apply]
    simp only [hl, Matrix.mulVec, dotProduct]
  · change (restore c T *ᵥ (fun a => frame T a k.castSucc)) i = _
    rw [restore_mulVec, frame_head h, Pi.single_eq_of_ne k.castSucc_ne_last,
      zero_smul, add_zero, frame_step, Matrix.mul_apply]
    simp [hs]


def cast (T : Mat n ℚ) : Mat n ℝ := T.map (Rat.castHom ℝ)
def castv (c : Vec n ℚ) : Vec n ℝ := (Rat.castHom ℝ) ∘ c

lemma inv_cast (T : Mat n ℚ) : cast T⁻¹ = (cast T)⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  unfold cast
  rw [← RingHom.mapMatrix_apply _ T, ← RingHom.map_det, ← RingHom.map_adjugate]
  ext
  simp

lemma obs_cast (T : Mat n ℚ) : cast (obs T) = obs (cast T) := by
  ext i j
  change ((T ^ i.val).map (Rat.castHom ℝ)) 0 j = _
  rw [Matrix.map_pow]
  rfl

lemma product_cast (T : Mat n ℚ) (x : Vec n ℚ) : castv (T *ᵥ x) = cast T *ᵥ castv x := by
  ext i
  exact RingHom.map_mulVec _ _ _ _

lemma start_cast (T : Mat n ℚ) : castv (start T) = start (cast T) := by
  unfold start
  rw [product_cast, inv_cast, obs_cast]
  congr 1
  ext i
  simp [castv, Pi.single_apply, apply_ite]

lemma frame_cast (T : Mat n ℚ) : cast (frame T) = frame (cast T) := by
  ext i j
  change castv ((T ^ j.val) *ᵥ start T) i = _
  rw [product_cast,start_cast]
  unfold cast frame
  rw [Matrix.map_pow]
  rfl

lemma restore_cast (c : Vec n ℚ) (T : Mat n ℚ) :
    cast (restore c T) = restore (castv c) (cast T) := by
  have he : castv (applyError c T) = applyError (castv c) (cast T) := by
    unfold applyError
    have sub : ∀ u v : Vec n ℚ, castv (u-v) = castv u - castv v := by
      intro u v; ext; simp [castv]
    rw [sub, product_cast, product_cast, ← frame_cast]
    rfl
  ext i j
  by_cases h : j = 0
  · subst j
    simp only [restore, ← he]
    simp [cast, castv]
  · simp [cast, restore,h]

def impose (T : Mat n K) : Mat n K :=
  Matrix.of fun i j => T i j - if i = 0 ∧ j ≠ 0 then (∑ k, T k j) - T j j else 0

def Masked (T : Mat n K) := ∀ j, j ≠ 0 → ∑ k, T k j = T j j

lemma impose_mask (T : Mat n K) : Masked (impose T) := by
  intro j hj
  simp [impose, hj, Finset.sum_sub_distrib]

lemma impose_fixed {T : Mat n K} (h : Masked T) : impose T = T := by
  ext i j
  by_cases hj : j = 0
  · simp [impose,hj]
  · simp [impose,hj,h j hj]

lemma impose_cast (T : Mat n ℚ) : cast (impose T) = impose (cast T) := by
  ext i j
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [impose,cast,hi,hj]

lemma restore_mask (c : Vec n K) {T : Mat n K} (h : Masked T) : Masked (restore c T) := by
  intro j hj
  simp only [restore_unchanged _ _ _ _ hj, h j hj]

lemma obs_cont : Continuous (obs : Mat n ℝ → _) :=
  continuous_matrix fun i j => (continuous_id.pow i.val).matrix_elem 0 j

lemma impose_cont : Continuous (impose : Mat n ℝ → _) := by
  refine continuous_matrix fun i j => ?_
  simp only [impose, Matrix.of_apply]
  split <;> fun_prop

set_option maxHeartbeats 500000 in
lemma frame_cont {T : Mat n ℝ} (h : (obs T).det ≠ 0) : ContinuousAt frame T := by
  have hinv : ContinuousAt Inv.inv (obs T) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)
  have hcomp : ContinuousAt (fun A => (A, (obs A)⁻¹)) T :=
    continuousAt_id.prodMk (hinv.comp obs_cont.continuousAt)
  have aux : Continuous fun p : Mat n ℝ × Mat n ℝ =>
      Matrix.of fun (i j : Fin (n+1)) =>
       ((p.1 ^ j.val) *ᵥ (p.2 *ᵥ Pi.single (Fin.last n) 1)) i := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.of_apply]
    exact (continuous_apply i).comp
      ((continuous_fst.pow j.val).matrix_mulVec (continuous_snd.matrix_mulVec continuous_const))
  exact aux.continuousAt.comp (f := fun A => (A, (obs A)⁻¹)) hcomp


lemma dense_cast : DenseRange (cast : Mat n ℚ → Mat n ℝ) := by
  change DenseRange (Pi.map (fun _ : Fin (n+1) => Pi.map (fun _ : Fin (n+1) =>
      (fun x : ℚ => (x : ℝ)))))
  exact DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => Rat.denseRange_cast))

lemma frame_det {T : Mat n K} (h : (obs T).det ≠ 0) : (frame T).det ≠ 0 := by
  let R : Mat n K := Matrix.of fun i j => obs T i.rev j
  have hankel (i j : Fin (n+1)) (hj : j ≤ i) :
      (R * frame T) i j = if j = i then 1 else 0 := by
    let k : Fin (n+1) := ⟨i.rev.val + j.val,by simp [Fin.rev];omega⟩
    change ((T ^ i.rev.val) *ᵥ ((T ^ j.val) *ᵥ start T)) 0 = _
    rw [Matrix.mulVec_mulVec, ← pow_add]
    change frame T 0 k = _
    rw [frame_head h, Pi.single_apply]
    have hk : k = Fin.last n ↔ j = i := by simp [k, Fin.ext_iff, Fin.rev];omega
    simp only [hk]
  have hu : (R * frame T).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    rw [hankel i j (le_of_lt hji), ite_eq_right (ne_of_lt hji)]
  have hone : (R * frame T).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    simp [fun i => hankel i i le_rfl]
  intro he
  rw [Matrix.det_mul,he,mul_zero] at hone
  exact zero_ne_one hone


/-- A rational masked realization of any prescribed rational companion, whose
    change of basis lies in the chosen neighborhood of the original frame. -/
theorem rational_frame {T : Mat n ℝ} (hm : Masked T) (ho : (obs T).det ≠ 0)
    (C : Mat n ℚ) (hs : ∀ (j : Fin n) i, C i j.castSucc = if i = j.succ then 1 else 0)
    (V : Set (Mat n ℝ)) (hv : V ∈ 𝓝 (frame T)) :
    ∃ (S : Mat n ℚ) (F : Mat n ℝ),
      Masked (cast S) ∧ F ∈ V ∧ F.det ≠ 0 ∧ cast S * F = F * cast C := by
  have h1 : ∀ᶠ A in 𝓝 T, frame A ∈ V :=
    (frame_cont ho).tendsto hv
  have h2 : ∀ᶠ A in 𝓝 T, (obs A).det ≠ 0 :=
    obs_cont.matrix_det.continuousAt.eventually_ne ho
  have hc : Tendsto impose (𝓝 T) (𝓝 T) := by
    simpa only [impose_fixed hm] using (impose_cont.tendsto T)
  obtain ⟨U,hU,hopen,hmem⟩ := mem_nhds_iff.mp (hc (h1.and h2))
  obtain ⟨A,hA⟩ := dense_cast.exists_mem_open hopen ⟨T,hmem⟩
  have ha := hU hA
  change frame (impose (cast A)) ∈ V ∧ (obs (impose (cast A))).det ≠ 0 at ha
  let c : Vec n ℚ := fun i => C i (Fin.last n)
  refine ⟨restore c (impose A), frame (impose (cast A)), ?_⟩
  rw [restore_cast, impose_cast]
  refine ⟨restore_mask _ (impose_mask _),ha.1,frame_det ha.2,
    restore_conjugates _ _ _ ?_ (fun _ => rfl) ha.2⟩
  intro j i
  by_cases h : i = j.succ <;> simp [cast, hs,h]


/-- The complement of the partial identity, with one universally absorbing action. -/
def mask (n : ℕ) (K : Type) [Field K] : Mat n K :=
  Matrix.of fun i j => if i = j ∧ j ≠ 0 then 0 else 1

theorem mask_entries (i j : Fin (n+1)) :
    mask n K i j = 0 ∨ mask n K i j = 1 := by unfold mask; rw [Matrix.of_apply]; split <;> simp

theorem mask_zero_iff (i j : Fin (n+1)) :
    mask n K i j = 0 ↔ i = j ∧ j ≠ 0 := by simp [mask]

theorem masked_zero {T : Mat n K} (h : Masked T)
    (i j : Fin (n+1)) (hz : mask n K i j = 0) : (mask n K * T) i j = 0 := by
  obtain ⟨rfl,hj⟩ := (mask_zero_iff i j).mp hz
  have eq : ∀ k : Fin (n+1), mask n K i k * T k i = T k i - if k=i then T k i else 0 := by
    intro k
    by_cases hk : k = i
    · simp [hk,mask,hj]
    · simp [mask,hk,Ne.symm hk]
  rw [Matrix.mul_apply]
  simp [eq, Finset.sum_sub_distrib,h i hj]

theorem mask_row (v : Vec n K) (j : Fin (n+1)) :
    (v ᵥ* mask n K) j = (∑ i, v i) - if j=0 then 0 else v j := by
  have eq : ∀ i, v i * mask n K i j = v i - if i=j then (if j=0 then 0 else v j) else 0 := by
    intro i
    by_cases h : i=j <;> by_cases h' : j=0 <;> simp_all [mask]
  simp only [Matrix.vecMul, dotProduct, eq, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def unrow (v : Vec n K) : Vec n K := fun j =>
  if j=0 then v 0 - ∑ i : Fin n, (v 0 - v i.succ) else v 0 - v j

theorem unrow_mask (v : Vec n K) : unrow (v ᵥ* mask n K) = v := by
  ext j
  simp only [unrow,mask_row]
  by_cases hj : j=0
  · simp [hj, Fin.sum_univ_succ]
  · simp [hj]

theorem mask_unrow (v : Vec n K) : unrow v ᵥ* mask n K = v := by
  ext j
  rw [mask_row]
  have hs : ∑ k, unrow v k = v 0 := by simp [unrow,Fin.sum_univ_succ]
  rw [hs]
  by_cases hj : j=0 <;> simp [hj,unrow]

def Eligible (x : Vec n ℝ) (η : ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ i : Fin n, x i.succ < η * (∑ j, x j))

theorem open_eligible (η : ℝ) : IsOpen {x : Vec n ℝ | Eligible x η} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  change ∀ᶠ x : Vec n ℝ in 𝓝 y, Eligible x η
  simp only [Eligible, Filter.eventually_and, Filter.eventually_all]
  refine ⟨fun i => continuousAt_const.eventually_lt (continuous_apply i).continuousAt (hy.1 i),
    fun i => ?_⟩
  have hc : Continuous (fun x : Vec n ℝ => η * ∑ j, x j) := by fun_prop
  exact (continuous_apply i.succ).continuousAt.eventually_lt hc.continuousAt (hy.2 i)

theorem approx_equalizers {T : Mat n ℝ} (hm : Masked T) (ho : (obs T).det ≠ 0)
    (C : Mat n ℚ) (hs : ∀ (j : Fin n) i, C i j.castSucc = if i = j.succ then 1 else 0)
    (hc : T * frame T = frame T * cast C)
    (α η : ℝ) (v z : Vec n ℝ) (hv : Eligible v η) (hz : Eligible z η)
    (hr : T *ᵥ v = α • v)
    (hl : (z ᵥ* mask n ℝ) ᵥ* T = α • (z ᵥ* mask n ℝ)) :
    ∃ (B : Mat n ℚ) (x y : Vec n ℝ),
      (∀ i j, mask n ℝ i j = 0 → B i j = 0) ∧ Eligible x η ∧ Eligible y η ∧
        cast B *ᵥ y = α • (mask n ℝ *ᵥ y) ∧
        x ᵥ* cast B = α • (x ᵥ* mask n ℝ) := by
  let F := frame T
  have hF : IsUnit F.det := isUnit_iff_ne_zero.mpr (frame_det ho)
  let u := F⁻¹ *ᵥ v
  let l := z ᵥ* mask n ℝ
  let w := l ᵥ* F
  have hvr : F *ᵥ u = v := by
    rw [show u = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hF, Matrix.one_mulVec]
  have hwl : w ᵥ* F⁻¹ = l := by
    dsimp only [w]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hF, Matrix.vecMul_one]
  have huv : cast C *ᵥ u = α • u := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det F).mpr hF)
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hvr,hr]
  have huw : w ᵥ* cast C = α • w := by
    dsimp only [w,l,F]
    rw [Matrix.vecMul_vecMul,hc.symm, ← Matrix.vecMul_vecMul,hl,Matrix.smul_vecMul]
  let V : Set (Mat n ℝ) := {A | Eligible (A *ᵥ u) η ∧ Eligible (unrow (w ᵥ* A⁻¹)) η}
  have hvN : V ∈ 𝓝 F := by
    have hrC : Continuous (fun A : Mat n ℝ => A *ᵥ u) :=
      continuous_id.matrix_mulVec continuous_const
    have hlC : Continuous (fun A : Mat n ℝ => unrow (w ᵥ* A)) := by
      refine continuous_pi fun i => ?_
      simp only [unrow]
      split <;> fun_prop
    have hI : ContinuousAt Inv.inv F :=
      continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hF))
    have huN : {x : Vec n ℝ | Eligible x η} ∈ 𝓝 (F *ᵥ u) :=
      (open_eligible _).mem_nhds (by rw [hvr];exact hv)
    have hwN : {x : Vec n ℝ | Eligible x η} ∈ 𝓝 (unrow (w ᵥ* F⁻¹)) :=
      (open_eligible _).mem_nhds (by rw [hwl,unrow_mask];exact hz)
    have h₁ : {A : Mat n ℝ | Eligible (A *ᵥ u) η} ∈ 𝓝 F := hrC.continuousAt.tendsto huN
    have h₂ : {A : Mat n ℝ | Eligible (unrow (w ᵥ* A⁻¹)) η} ∈ 𝓝 F :=
      (hlC.continuousAt.comp (f := Inv.inv) hI).tendsto hwN
    exact inter_mem h₁ h₂
  obtain ⟨S,A,hS,hAV,hAd,hAS⟩ := rational_frame hm ho C hs V hvN
  refine ⟨mask n ℚ * S, unrow (w ᵥ* A⁻¹), A *ᵥ u, ?_, hAV.2, hAV.1, ?_, ?_⟩
  · intro i j h
    apply masked_zero
    · intro j hj
      exact_mod_cast (show ∑ k, (S k j : ℝ) = (S j j : ℝ) by simpa [cast] using hS j hj)
    · exact (mask_zero_iff _ _).mpr ((mask_zero_iff _ _).mp h)
  all_goals
    have he : cast (mask n ℚ * S) = mask n ℝ * cast S := by
      unfold cast
      rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
      congr 1
      ext i j
      by_cases hi : i=j <;> by_cases hj : j=0 <;> simp [mask,hi,hj]
    rw [he]
  · rw [← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ (cast S) A,hAS,
      ← Matrix.mulVec_mulVec,huv,Matrix.mulVec_smul, Matrix.mulVec_smul]
  · have hd := isUnit_iff_ne_zero.mpr hAd
    have ha : A⁻¹ * cast S = cast C * A⁻¹ := by
      calc
        _ = A⁻¹ * (cast S * A) * A⁻¹ := by simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hd]
        _ = _ := by rw [hAS,Matrix.nonsing_inv_mul_cancel_left _ _ hd]
    rw [← Matrix.vecMul_vecMul,mask_unrow,Matrix.vecMul_vecMul,ha,
      ← Matrix.vecMul_vecMul,huw,Matrix.smul_vecMul]


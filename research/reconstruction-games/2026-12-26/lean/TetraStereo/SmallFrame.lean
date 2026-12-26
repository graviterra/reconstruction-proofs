module
public import TetraStereo.SmallMatrix

@[expose] public section
/-! Graviterra · Quantitative control of the observation frame. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n m k l : ℕ} {ε : ℝ}

theorem frame_unit {T : Mat n ℝ} (h : (obs T).det ≠ 0) :
    ∃ R : Mat n ℝ, (∀ i j, R i j = obs T i.rev j) ∧ R.det*(frame T).det = 1 := by
  let R : Mat n ℝ := Matrix.of fun i j => obs T i.rev j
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
  refine ⟨R,fun _ _ => rfl,?_⟩
  rw [← Matrix.det_mul,Matrix.det_of_isUpperTriangular hu]
  simp [fun i => hankel i i le_rfl]

theorem Scale.small {B : Scale m} (h : ε * B.w k ≤ 1) (he : 0 ≤ ε)
    (hl : l ≤ k) : ε*B.w l ≤ 1 :=
  (mul_le_mul_of_nonneg_left (B.mono hl) he).trans h

namespace Close
variable {B : Scale m} {A D : Sq m ℝ}

def Law (ε : ℝ) (B : Scale m) (k : ℕ) (x y : Fin m → ℝ) : Prop :=
  ∀ i, Track ε (B.w k) (x i) (y i)

theorem mv (h : Close ε B k A D) {v w : Fin m → ℝ}
    (ht : Law ε B k v w) (he : 0 ≤ ε) :
    Law ε B (k+2) (A *ᵥ v) (D *ᵥ w) :=
  fun i => Track.aggregate (fun j => (h i j).times (ht j) he) he

theorem vm (h : Close ε B k A D) {v w : Fin m → ℝ}
    (ht : Law ε B k v w) (he : 0 ≤ ε) :
    Law ε B (k+2) (v ᵥ* A) (w ᵥ* D) :=
  fun j => Track.aggregate (fun i => (ht i).times (h i j) he) he

variable {X Y : Mat n ℝ} {S : Scale (n+1)}

theorem frames (h : Close ε S k X Y) (he : 0 ≤ ε)
    (hs : 1 ≤ S.w (k+2)*|(obs X).det|) (hsmall : ε*S.w (k+10) ≤ 1) :
    (obs Y).det ≠ 0 ∧ Close ε S (k+8) (frame X) (frame Y) ∧
      Close ε S (k+11) (frame X)⁻¹ (frame Y)⁻¹ := by
  have ho : Close ε S (k+1) (obs X) (obs Y) :=
    fun i j => (h.powers he i.val (by omega)) 0 j
  obtain ⟨hy,hi⟩ := ho.inverse he hs (Scale.small hsmall he (by omega))
  have hv : Law ε S (k+4) (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1) :=
    fun i => Track.fixed he (by simp [Pi.single_apply];split <;>
      simp [S.one _,(S.pos _).le])
  have hx : Law ε S (k+6) (start X) (start Y) := hi.mv hv he
  have hf : Close ε S (k+8) (frame X) (frame Y) :=
    fun i j => ((h.powers he j.val (by omega)).bump he (show k+1 ≤ k+6 by omega)).mv hx he i
  refine ⟨hy,hf,(hf.inverse he ?_ hsmall).2⟩
  obtain ⟨R,hr,hd⟩ := frame_unit (T := X) (fun e => by norm_num [e] at hs)
  have hc : Close ε S (k+1) R R :=
    fun i j => Track.fixed he (by rw [hr];exact (ho i.rev j).a)
  have hl := (hc.determinant he).a.trans (S.mono (show k+2 ≤ k+9 by omega))
  simpa only [← abs_mul,hd,abs_one] using
    mul_le_mul_of_nonneg_right hl (abs_nonneg (frame X).det)

end Close
end Graviterra.Absorption.Small

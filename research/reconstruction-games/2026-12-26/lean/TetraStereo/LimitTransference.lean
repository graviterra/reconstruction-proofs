module
public import TetraStereo.LimitProjection
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! Graviterra · A finite-dimensional transference bound by projection. -/
@[expose] public noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace Graviterra.Transfer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X : Type} [AddCommGroup X]

def certificate (F : X →+ E) (b : X →+ ℝ) (γ : ℝ) :=
  ∀ x, ∃ n : ℤ, |b x - n| ≤ γ*‖F x‖

def remove (F : X →+ E) (u : E) : X →+ E :=
  AddMonoidHom.mk' (fun x => F x - (⟪F x,u⟫/‖u‖^2) • u) (by
    intro x y
    rw [map_add,inner_add_left,add_div,add_smul,add_sub_add_comm])

def residual (F : X →+ E) (b : X →+ ℝ) (e : E) : X →+ ℝ :=
  AddMonoidHom.mk' (fun x => b x - ⟪e,F x⟫) (by
    intro x y;rw [map_add,map_add,inner_add_right,add_sub_add_comm])

theorem perp (F : X →+ E) {u : E} (hne : u ≠ 0) (x : X) :
    ⟪remove F u x,u⟫ = 0 := by
  change ⟪F x - (⟪F x,u⟫/‖u‖^2) • u,u⟫ = 0
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).symm

theorem reduce_cert (F : X →+ E) (b : X →+ ℝ) {γ : ℝ} (hg : 0 ≤ γ)
    (hc : certificate F b γ) (k : X) {u e : E} (hu : F k = u)
    (short : ∀ z ∈ F.range, z ≠ 0 → 2 * ‖u‖ ≤ 3 * ‖z‖)
    (he : ‖e‖ ≤ γ) (n : ℤ) (en : b k - ⟪e,u⟫ = n) :
    certificate (remove F u) (residual F b e) (8*γ) := by
  intro x
  let t := ⟪F x,u⟫/‖u‖^2
  let m := round t
  let z := x - m • k
  have eq : F z = remove F u x + (t-(m:ℝ)) • u := by
    dsimp only [z]
    rw [map_sub,map_zsmul,hu,← Int.cast_smul_eq_zsmul ℝ]
    change F x - _ = F x - t • u + _
    rw [sub_smul,← add_sub_assoc,sub_add_cancel]
  have h4 : ‖F z‖ ≤ 4*‖remove F u x‖ := by
    by_cases hz : F z = 0
    · rw [hz,norm_zero];positivity
    have h := short (F z) ⟨z,rfl⟩ hz
    have hh := norm_add_le (remove F u x) ((t-(m:ℝ)) • u)
    rw [← eq,norm_smul,Real.norm_eq_abs] at hh
    linarith [mul_le_mul_of_nonneg_right (abs_sub_round t) (norm_nonneg u)]
  obtain ⟨j,hj⟩ := hc z
  have bound := (abs_real_inner_le_norm e (F z)).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  refine ⟨j + m*n,?_⟩
  have rel : residual F b e x - ((j+m*n:ℤ):ℝ) =
      b z - (j:ℝ) - ⟪e,F z⟫ := by
    have h : residual F b e z = residual F b e x - (m:ℝ)*n := by
      rw [show z = x - m • k from rfl,map_sub,map_zsmul,zsmul_eq_mul]
      rw [show residual F b e k = (n:ℝ) from by change b k-⟪e,F k⟫ = _;rwa [hu]]
    change b z-⟪e,F z⟫ = _ at h
    push_cast
    linarith
  rw [rel]
  refine (abs_sub _ _).trans ?_
  linarith [mul_le_mul_of_nonneg_left h4 hg]


theorem transfer (F : X →+ E) (b : X →+ ℝ) {γ : ℝ}
    (hg : 0 ≤ γ) (hs : separated F.range) (hc : certificate F b γ)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (hV : ∀ x, F x ∈ V) :
    ∃ w ∈ V, ‖w‖ ≤ 9^(finrank ℝ V)*γ ∧ ∀ x, ∃ n : ℤ, b x - ⟪w,F x⟫ = n := by
  by_cases h : ∃ u ∈ F.range, u ≠ 0
  case neg =>
    refine ⟨0,V.zero_mem,by rw [norm_zero];positivity,fun x => ?_⟩
    have e : F x = 0 := by_contra fun hn => h ⟨F x,⟨x,rfl⟩,hn⟩
    obtain ⟨n,hn⟩ := hc x
    simp [e] at hn
    exact ⟨n,by simpa [sub_eq_zero] using hn⟩
  obtain ⟨u,hu,hne,sh⟩ := shortest hs h
  have hnu := norm_pos_iff.mpr hne
  obtain ⟨k,hk⟩ := hu
  have hu' : u ∈ V := hk ▸ hV k
  have hlt : plane V u < V := by
    refine lt_of_le_not_ge (fun _ hx => hx.1) fun he => ?_
    exact (pow_ne_zero 2 hnu.ne') ((real_inner_self_eq_norm_sq u).symm.trans (he hu').2)
  let := Submodule.finiteDimensional_of_le hlt.le
  have lt := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨n,hn⟩ := hc k
  rw [hk] at hn
  let a := (b k - n)/‖u‖^2
  let e := a • u
  have he : ‖e‖ ≤ γ := by
    dsimp only [e,a]
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hnu _),sq,
      div_mul_eq_div_div,div_mul_cancel₀ _ hnu.ne']
    exact (div_le_iff₀ hnu).mpr hn
  have en : b k - ⟪e,u⟫ = n := by
    dsimp only [e,a]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero 2 hnu.ne')]
    ring
  have hV' (x) : remove F u x ∈ plane V u :=
    ⟨V.sub_mem (hV _) (V.smul_mem _ hu'),perp _ hne x⟩
  have hs' : separated (remove F u).range := by
    obtain ⟨s,hp,hb⟩ := sep_proj (H := F.range) (u := u) ⟨k,hk⟩ hs sh
    refine ⟨s,hp,?_⟩
    rintro _ ⟨x,rfl⟩ hne'
    refine hb _ ⟨perp _ hne x,⟪F x,u⟫/‖u‖^2,?_⟩ hne'
    exact ⟨x,(sub_add_cancel _ _).symm⟩
  obtain ⟨w,hw,hb,sol⟩ := transfer _ _ (by positivity) hs'
    (reduce_cert F b hg hc k hk sh he n en) (plane V u) hV'
  refine ⟨e+w,V.add_mem (V.smul_mem a hu') hw.1,?_,?_⟩
  · have p : (9:ℝ)^(finrank ℝ (plane V u)+1) ≤ 9^finrank ℝ V :=
      pow_le_pow_right₀ (by norm_num) lt
    rw [pow_succ] at p
    linarith [norm_add_le e w,mul_le_mul_of_nonneg_right p hg,
      mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 9 by norm_num)
        (n := finrank ℝ (plane V u))) hg]
  · intro x
    obtain ⟨j,hj⟩ := sol x
    change b x-⟪e,F x⟫-⟪w,F x - (⟪F x,u⟫/‖u‖^2) • u⟫ = j at hj
    rw [inner_sub_right,real_inner_smul_right,hw.2] at hj
    exact ⟨j,by rw [inner_add_left];linarith⟩
termination_by finrank ℝ V

end Graviterra.Transfer


module
public import TetraStereo.Gaussian.Part02
public import Mathlib.NumberTheory.Padics.RingHoms

/-! # Graviterra · Binary residues and the conventional 2-adic field -/
@[expose] public section
noncomputable section
namespace Graviterra.Dyadic

theorem compatibility (m n : ℕ) (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow 2 h) _).comp (ev n) = ev m := by
  apply RingHom.ext
  exact fun x => x.property m n h

theorem padic_coordinates :
    ∃ (i : Int2 ≃+* ℤ_[2]) (f : Field2 ≃+* ℚ_[2]),
      (∀ x n, PadicInt.toZModPow n (i x) = ev n x) ∧
      ∀ x, f (algebraMap Int2 Field2 x) = algebraMap ℤ_[2] ℚ_[2] (i x) := by
  let g : Int2 →+* ℤ_[2] := PadicInt.lift (p := 2) (f := ev) compatibility
  have spec (x n) : PadicInt.toZModPow n (g x) = ev n x :=
    DFunLike.congr_fun (PadicInt.lift_spec (p := 2) (f := ev) compatibility n) x
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      apply Graviterra.Dyadic.ext
      intro n
      rw [← spec,← spec,e]
    intro y
    let x : Int2 := ⟨fun n => PadicInt.toZModPow n y,
      fun m n h => DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := 2) m n h) y⟩
    refine ⟨x,PadicInt.ext_of_toZModPow.mp ?_⟩
    exact fun n => spec x n
  let i := RingEquiv.ofBijective g bij
  exact ⟨i, IsFractionRing.ringEquivOfRingEquiv i, spec,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap i⟩

#print axioms padic_coordinates
end Graviterra.Dyadic
end

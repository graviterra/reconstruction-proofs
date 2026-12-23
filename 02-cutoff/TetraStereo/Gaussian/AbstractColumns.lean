module
public import TetraStereo.Gaussian.AbstractSystem

/-!
# Graviterra · Consecutive trajectory projections
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Every column hypothesis now follows from the coordinate maps and
the existence of a distinguished graph for each marked difference.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {S : System W} {X : W →+ W}

lemma Linear.injective {E V : Type} [AddCommGroup E] [AddCommGroup V] {M : Rank E}
    {N : Rank V} {f : E →+ V} {P : AddSubgroup E} (a : Linear M N f)
    (p : M.good P) (b : Set.InjOn f (P : Set E)) : M.r P = N.r (P.map f) := by
  have h : P ⊓ f.ker = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact AddSubgroup.mem_bot.mpr (b hx.1 P.zero_mem
      ((show f x = 0 from hx.2).trans f.map_zero.symm))
  rw [a.nullity p,h,M.zero,add_zero]

def Mark.columns (h : Mark S X) : Columns W X where
  L := h.layer
  view n := (S.R (Fin (n+2))).view
  meet _ _ _ := rfl
  traj n := tracks X n
  kernel n := endpoint W n
  keep _ p v hv := h.preserve p.property v hv
  project _ p := ⟨⟨_, (S.coord Fin.castSucc).project p.property⟩,rfl⟩
  glue n p := ⟨⟨_, (S.D (Fin (n+3))).meet ((S.coord Fin.castSucc).pull p.property)
    ((S.coord Fin.succ).pull p.property)⟩,rfl⟩
  nullity _ a := ⟨⟨_,(S.coord Fin.castSucc).image a.property⟩,rfl,
    (S.coord Fin.castSucc).nullity a.property⟩
  injective _ a inj := ⟨⟨_,(S.coord Fin.succ).image a.property⟩,rfl,
    (S.coord Fin.succ).toLinear.injective a.property inj⟩

theorem Mark.unit (h : Mark S X) : (h.columns.L 0).r (h.columns.L 0).T = 1 :=
  h.one 0

#print axioms Mark.columns
end Graviterra.General.Reach
end

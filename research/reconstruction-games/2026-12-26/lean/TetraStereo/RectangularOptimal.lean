module
public import TetraStereo.RectangularLower
public import TetraStereo.GameCharacterization
public import TetraStereo.LawUnique

/-! Graviterra • exact simultaneous localization costs, including behavioral uniqueness. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Graviterra.Construction Graviterra.Spectral
namespace Graviterra.Absorption.Game
variable {n : ℕ}

theorem localized_count (B : Construction.Table n) :
    Fintype.card (localGame B).continuations = n := by
  let f : Fin n → (localGame B).continuations :=
    fun i => ⟨(some i.succ,some i.succ),rfl,i.succ_ne_zero⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j e
      have h : some i.succ = some j.succ :=
        congrArg (fun z : (localGame B).continuations => z.val.1) e
      exact Fin.succ_injective _ (Option.some.inj h)
    · rintro ⟨⟨i,j⟩,h⟩
      change i=j ∧ Laws.plain 0 j ≠ 0 at h
      obtain ⟨rfl,hj⟩ := h
      cases i with
      | none => exact False.elim (hj rfl)
      | some k =>
        change k ≠ 0 at hj
        exact ⟨k.pred hj,Subtype.ext (by simp [f])⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans (Fintype.card_fin _)

/-- The upper witness simultaneously has exactly one extra action per side, the minimum
number of continuations, unique optimal laws, and conditional wait probability below η. -/
theorem localized_optimal (α : ℝ) (ha : Irrational α)
    (hd : (minpoly ℚ α).natDegree = n+1+1) {η ρ : ℝ} (he : 0 < η) (hp : 0 < ρ) :
    ∃ (G : Game (Index (n+1)) (Index (n+1))) (x y : Mix (Index (n+1))),
      G.Limit α ∧ G.StrongValue α ∧ Fintype.card (Index (n+1)) = (minpoly ℚ α).natDegree + 1 ∧
      Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree ∧
      (∀ i j, ¬ G.loop i j → |(G.reward i j:ℝ) - α| < ρ) ∧
      (∀ i, 0 < x.p i) ∧ (∀ j, 0 < y.p j) ∧
      (∀ c, joint x c G.waiting < η) ∧ (∀ r, joint r y G.waiting < η) ∧
      (MaxSecure G α (fun _ => x) ∧ MinSecure G α (fun _ => y)) ∧
      (∀ r, MaxSecure G α r → ∀ h, Live G h → (r h).p = x.p) ∧
      (∀ c, MinSecure G α c → ∀ h, Live G h → (c h).p = y.p) := by
  let q := η/2
  have hq : 0 < q := half_pos he
  have hq' : q < η := half_lt_self he
  obtain ⟨u,hu,hus,hsmall⟩ := small_law (n+1) hq
  obtain ⟨B,x,y,hs,hx,hy,hw,_,hboth,hrow,hcol⟩ :=
    prescribed_unique α ha hd hu hu hus hus (half_pos hq) hp
  refine ⟨localGame B,x,y,has_limit hs,hs,by simp [Index,hd],by rw [localized_count,hd],
    fun i j hij => ?_,fun i => (hx i).1,fun i => (hy i).1,
    fun c => lt_of_le_of_lt (local_wait B x c hq ?_) hq',
    fun r => lt_of_le_of_lt (local_wait' B r y hq ?_) hq',hboth,hrow,hcol⟩
  · simpa only [Game.gap,ite_eq_right hij] using hw i j
  · intro i _
    linarith [(abs_lt.mp (hx (some i)).2).2,hsmall i]
  · intro i _
    linarith [(abs_lt.mp (hy (some i)).2).2,hsmall i]

/-- For a small enough fixed window, every realization reaches both lower bounds. -/
theorem localization_minima (α : ℝ) (ha : Irrational α) (halg : IsAlgebraic ℚ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K L : Type} [Fintype K] [Fintype L] (G : Game K L),
      G.Limit α → (∀ i j, ¬G.loop i j → |(G.reward i j:ℝ) - α| < c) →
      (minpoly ℚ α).natDegree + 1 ≤ min (Fintype.card K) (Fintype.card L) ∧
      (minpoly ℚ α).natDegree ≤ Fintype.card G.continuations + 1 := by
  obtain ⟨c,hc,h⟩ := localization_cost α ha halg
  refine ⟨c,hc,?_⟩
  intro K L _ _ G hlim hG
  exact ⟨h G hlim hG,(LowerBounds ha hlim).2.2⟩

end Graviterra.Absorption.Game


module
public import TetraStereo.LawHistory
/-! Graviterra · Behavioral uniqueness for prescribed approximate probability laws. -/
open Finset Graviterra.Laws Graviterra.Absorption Graviterra.Spectral
open scoped Classical
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem single_normalize {A Q : Table n} {α : ℝ} {x : Index n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : Single α A Q x) (u : Mix (Index n))
    (hu : whole α A Q u.p) : u.p = (Game.normalize x hx).p := by
  obtain ⟨c,hc⟩ := hs _ hu
  have e := u.prob
  rw [hc] at e
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum] at e
  have he : 0 < ∑ i,x i := sum_pos (fun i _ => hx i) univ_nonempty
  rw [hc]
  ext i
  change c*x i = x i / ∑ i,x i
  rw [eq_div_iff he.ne',mul_right_comm,e,one_mul]

theorem prescribed_unique (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {u v : Index (n+1) → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hus : ∑ i, u i = 1) (hvs : ∑ i, v i = 1)
    {ε ρ : ℝ} (he : 0 < ε) (hp : 0 < ρ) :
    ∃ (B : Table (n+1)) (x y : Mix (Index (n+1))),
    (localGame B).StrongValue α ∧
    (∀ i, 0 < x.p i ∧ |x.p i - u i| < ε) ∧ (∀ i, 0 < y.p i ∧ |y.p i - v i| < ε) ∧
    (∀ i j, |(localGame B).gap α i j| < ρ) ∧
    0 < B none none - B none (some 0) - B (some 0) none + B (some 0) (some 0) ∧
    (MaxSecure (localGame B) α (fun _ => x) ∧ MinSecure (localGame B) α (fun _ => y)) ∧
    (∀ r, MaxSecure (localGame B) α r → ∀ h, Live (localGame B) h → (r h).p = x.p) ∧
    (∀ c, MinSecure (localGame B) α c → ∀ h, Live (localGame B) h → (c h).p = y.p) := by
  obtain ⟨B,x,y,hz,hs,hx,hy,sy,sx,hw,ht,hg,hb⟩ := prescribed_game α ha hd hu hv hus hvs he hp
  refine ⟨B,Game.normalize x hx.1,Game.normalize y hy.1,hs,
    fun i => ⟨Game.norm_pos _ _ _,hw i⟩,fun i => ⟨Game.norm_pos _ _ _,ht i⟩,hg,hb,
    law_unique hx hy ?_ ?_⟩
  · intro r hr
    apply single_normalize hx.1 sx
    intro j
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hr j]
    refine sum_congr rfl fun i _ => ?_
    have e : physical 0 j i = physical 0 i j := by
      by_cases h : plain 0 j = plain 0 i
      · simp [physical,coarse,h]
      · simp [physical,coarse,h,Ne.symm h]
    rw [local_entry hz,e]
    unfold tr
    ring
  · intro c hc
    apply single_normalize hy.1 sy
    intro i
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hc i]
    exact sum_congr rfl fun j _ => by rw [local_entry hz];ring
end
end Graviterra.Construction

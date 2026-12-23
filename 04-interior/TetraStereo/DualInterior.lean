module
public import TetraStereo.Lift
@[expose] public section
/-! Graviterra · The first win lies inside the contact cone.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
open Set
namespace Graviterra.FirstWin
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
set_option maxHeartbeats 1000000


omit [FiniteDimensional ℝ E] in
private theorem double_mid (f : E →ₗ[ℝ] ℝ) (x p : E) :
    f (midpoint ℝ x p) + f (midpoint ℝ x p) = f x + f p := by
  rw [← map_add,← two_smul ℝ,midpoint_eq_smul_add,smul_smul,
    mul_invOf_self,one_smul,map_add]

/-- A strict integral solution lies on the opposite side of every
supporting hyperplane at the first win from all the digits. -/
theorem support_order (a : Configuration L V q c h) (ne : V.Nonempty)
    (f : E →ₗ[ℝ] ℝ) (low : ∀ p ∈ digits V q, f q ≤ f p) (x : E) (lx : x ∈ L)
    (win : ∀ v ∈ V, 0 < h v x) : f x ≤ f q := by
  let bad := fun x => (∀ v ∈ V, 0 < h v x) ∧ f q < f x
  have step : ∀ x ∈ L, bad x → ∃ p ∈ digits V q,
      midpoint ℝ x p ∈ L ∧ bad (midpoint ℝ x p) := by
    rintro x lx ⟨win,gt⟩
    obtain ⟨p,hp,lm⟩ := a.parity x lx
    have lb := low p hp
    exact ⟨p,hp,lm,fun v hv => by
      linarith [win v hv,a.nn hp hv,double_mid (h v) x p],by
      linarith [double_mid f x p]⟩
  by_contra! high
  obtain ⟨z,lz,⟨wz,gt⟩,hz⟩ := parity_descent (digits V q)
    ((a.finite.insert q).insert 0) bad step ⟨x,lx,win,high⟩
  rcases a.empty z lz hz with rfl|rfl|hz
  · obtain ⟨v,hv⟩ := ne
    simpa using wz v hv
  · exact (lt_irrefl _ gt)
  exact (wz _ hz).ne' (a.support _ hz).1

/-- A single contact is impossible. Its cost form adjusted by the
support would violate the support order at the top plus this contact. -/
theorem contacts_many (a : Configuration L V q c h) (ne : V.Nonempty) :
    V.Nontrivial := by
  obtain ⟨v,hv⟩ := ne
  by_contra few
  have only (u) (hu : u ∈ V) : u = v := by
    by_contra e
    exact few ⟨u,hu,v,hv,e⟩
  let f := c - c q • h v
  have fq : f q = 0 := by simp [f,(a.support v hv).2.1]
  have fv : f v = c v := by simp [f,(a.support v hv).1]
  have low : ∀ p ∈ digits V q, f q ≤ f p := by
    rintro p (rfl|rfl|hp)
    · simp [fq]
    · exact le_rfl
    rw [only _ hp,fq,fv]
    exact (a.level v hv).1.le
  have lq : q ∈ L := a.integral (Or.inr (Or.inl rfl))
  have lv : v ∈ L := a.integral (Or.inr (Or.inr hv))
  have gt : ∀ u ∈ V, 0 < h u (q+v) := by
    intro u hu
    rw [only _ hu,map_add,(a.support v hv).2.1,(a.support v hv).1]
    norm_num
  have t := support_order a ⟨v,hv⟩ f low _ (L.add_mem lq lv) gt
  rw [map_add,fv] at t
  linarith [(a.level v hv).1]

/-- A form nonnegative on all contacts and nonpositive at the top
must vanish on every digit. This does not require full span. -/
theorem dual_digits (a : Configuration L V q c h) (many : V.Nontrivial)
    (f : E →ₗ[ℝ] ℝ) (nn : ∀ v ∈ V, 0 ≤ f v) (lo : f q ≤ 0) :
    ∀ p ∈ digits V q, f p = 0 := by
  have low : ∀ p ∈ digits V q, f q ≤ f p := by
    rintro p (rfl|rfl|hp)
    · simpa using lo
    · exact le_rfl
    exact lo.trans (nn p hp)
  have weak := support_order a many.nonempty f low
  have pair (v) (hv : v ∈ V) : f v ≤ f q := by
    obtain ⟨w,hw,ne⟩ := many.exists_ne v
    have lv := a.integral (show v ∈ digits V q from Or.inr (Or.inr hv))
    have lw := a.integral (show w ∈ digits V q from Or.inr (Or.inr hw))
    have win : ∀ z ∈ V, 0 < h z (v+w) := by
      intro z hz
      rw [map_add]
      by_cases zv : v = z
      · subst z
        rw [(a.support v hv).1,zero_add]
        exact (a.support _ hv).2.2 w hw ne
      exact add_pos_of_pos_of_nonneg ((a.support _ hz).2.2 v hv zv)
        (a.nn (Or.inr (Or.inr hw)) hz)
    have e := weak _ (L.add_mem lv lw) win
    rw [map_add] at e
    linarith [nn w hw]
  rintro p (rfl|rfl|hp)
  · exact map_zero f
  · obtain ⟨v,hv⟩ := many.nonempty
    exact le_antisymm lo ((nn v hv).trans (pair v hv))
  exact le_antisymm ((pair p hp).trans lo) (nn p hp)

/-- A parity-complete empty digit set spans the same real subspace
as the whole lattice, expressed here by its vanishing forms. -/
theorem lattice_vanish (a : Configuration L V q c h) (f : E →ₗ[ℝ] ℝ)
    (zero : ∀ p ∈ digits V q, f p = 0) : ∀ x ∈ L, f x = 0 := by
  let bad := fun x => f x ≠ 0
  have step : ∀ x ∈ L, bad x → ∃ p ∈ digits V q,
      midpoint ℝ x p ∈ L ∧ bad (midpoint ℝ x p) := by
    intro x lx hx
    obtain ⟨p,hp,lm⟩ := a.parity x lx
    refine ⟨p,hp,lm,fun e => hx ?_⟩
    have h := double_mid f x p
    rw [e,zero p hp] at h
    linarith
  intro x lx
  by_contra hx
  obtain ⟨z,lz,bz,hz⟩ := parity_descent (digits V q)
    ((a.finite.insert q).insert 0) bad step ⟨x,lx,hx⟩
  exact bz (zero z (a.empty z lz hz))

/-- Every nonzero form nonnegative on contacts is strictly positive
at the first win. -/
theorem dual_positive (a : Configuration L V q c h) (many : V.Nontrivial)
    (full : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0)
    (f : E →ₗ[ℝ] ℝ) (ne : f ≠ 0) (nn : ∀ v ∈ V, 0 ≤ f v) : 0 < f q := by
  by_contra! lo
  exact ne (full f (lattice_vanish a f (dual_digits a many f nn lo)))

end Graviterra.FirstWin

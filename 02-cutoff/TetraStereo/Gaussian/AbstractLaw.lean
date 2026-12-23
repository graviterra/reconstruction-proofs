module
public import TetraStereo.Gaussian.AbstractCurve

/-!
# Graviterra · Convexity and the unique fractional degree law

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

An affine upper bound propagates through successive layers. This yields
a single argument for the unit Lipschitz bound and for convexity, including
through integer lengths where the available trajectories change.
-/

@[expose] public section
noncomputable section
namespace Graviterra.General.Ladder

open Set MeasureTheory

variable (D : Ladder)

lemma propagate {x z : ℝ} (f : ℝ → ℝ)
    (start : D.curve x ≤ f x)
    (small : ∀ y, x ≤ y → y ≤ z → y ≤ 1 → D.curve y ≤ f y)
    (step : ∀ (n : ℕ) (p : (D.L n).X) (a b : ℝ), (n:ℝ)+1 ≤ a → a ≤ b → b ≤ z →
      (D.L n).gain n a p ≤ f a → (D.L n).gain n b p ≤ f b)
    (y : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) : D.curve y ≤ f y := by
  rcases le_total y 1 with h|h
  · exact small y hxy hyz h
  obtain ⟨n,left,right⟩ := length h
  clear h
  induction n generalizing y with
  | zero =>
    obtain ⟨p,hp,_⟩ := D.optimum left right
    rw [← hp]
    rcases le_total 1 x with e|e
    · have t : ((0:ℕ):ℝ)+1 ≤ x := by simpa using e
      exact step _ p _ _ t hxy hyz ((D.upper t p).trans start)
    have t : ((0:ℕ):ℝ)+1 ≤ 1 := by simp
    have lt : 1 ≤ y := by simpa using left
    exact step _ p _ _ t lt hyz ((D.upper t p).trans (small 1 e (lt.trans hyz) le_rfl))
  | succ n ih =>
    obtain ⟨p,hp,_⟩ := D.optimum left right
    rw [← hp]
    rcases le_total ((n+1:ℕ)+1:ℝ) x with e|e
    · exact step _ p _ _ e hxy hyz ((D.upper e p).trans start)
    have t := ih _ e (left.trans hyz) (by rw [Nat.cast_succ]; linarith)
      (by rw [Nat.cast_succ]; linarith)
    exact step _ p _ _ le_rfl left hyz ((D.upper le_rfl p).trans t)

theorem lip (x y : ℝ) (h : x ≤ y) : D.curve y - D.curve x ≤ y-x := by
  have aux : D.curve y ≤ D.curve x + (y-x) := by
    refine D.propagate (z := y) (fun t => D.curve x + (t-x)) (by simp) ?_ ?_ y h le_rfl
    · intro t a _ b
      rw [D.flat b]
      exact add_nonneg (D.nonnegative _) (sub_nonneg.mpr a)
    intro n p a b _ h _ h'
    linarith only [h',(D.L n).slope n p h]
  linarith only [aux]

lemma chord {x z : ℝ} (h : x < z) (y : ℝ) (hx : x ≤ y) (hz : y ≤ z) :
    D.curve y ≤ ((z-y) * D.curve x + (y-x) * D.curve z) / (z-x) := by
  have pos := sub_pos.mpr h
  refine D.propagate (z := z) (fun t => ((z-t) * D.curve x + (t-x) * D.curve z) / (z-x))
    ?_ ?_ ?_ y hx hz
  · rw [le_div_iff₀ pos]
    exact le_of_eq (by ring)
  · intro t a b c
    rw [D.flat c]
    exact div_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr b) (D.nonnegative _))
      (mul_nonneg (sub_nonneg.mpr a) (D.nonnegative _))) pos.le
  intro n p a b ha hab hb left
  rcases hab.eq_or_lt with rfl|lt
  · exact left
  have H := (le_div_iff₀ pos).mp left
  have J := D.upper (ha.trans (hab.trans hb)) p
  apply (le_div_iff₀ pos).mpr
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (lt.trans_le hb))
  have r := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hb)
  have s := mul_le_mul_of_nonneg_left J (mul_nonneg (sub_nonneg.mpr hab) pos.le)
  unfold Layer.gain at r s ⊢
  linarith only [r,s]

theorem convex : ConvexOn ℝ univ D.curve := by
  apply convexOn_of_slope_mono_adjacent convex_univ
  intro x y z _ _ a b
  have h := (le_div_iff₀ (sub_pos.mpr (a.trans b))).mp (D.chord (a.trans b) y a.le b.le)
  rw [div_le_div_iff₀ (sub_pos.mpr a) (sub_pos.mpr b)]
  linarith only [h]

theorem increasing : Monotone D.curve := by
  intro x y h
  rcases le_or_gt x 1 with a|a
  · rw [D.flat a]
    exact D.nonnegative _
  have e := (le_div_iff₀ (sub_pos.mpr (a.trans_le h))).mp
    (D.chord (a.trans_le h) x a.le h)
  rw [D.flat le_rfl] at e
  apply le_of_mul_le_mul_left _ (sub_pos.mpr a)
  linarith only [e,mul_nonneg (sub_nonneg.mpr h) (D.nonnegative x)]

theorem profile : RealDegree.Profile D.curve :=
  ⟨D.convex,D.increasing,D.lip,fun _ h => D.flat h⟩

/-- The normalized real gains have one unique representing subprobability
on the degree half-line. At every length an actual greatest test attains
its hinge integral. -/
theorem degree_law :
    ∃! μ : Measure ℝ, μ (Iio 1) = 0 ∧ μ univ ≤ 1 ∧
      (∀ x, D.curve x = ∫ t, max (x-t) 0 ∂μ) ∧
      ∀ (n : ℕ) (x : ℝ), (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 →
        ∃ p : (D.L n).X,
          (D.L n).gain n x p = ∫ t, max (x-t) 0 ∂μ ∧
          (∀ q, (D.L n).gain n x q ≤ (D.L n).gain n x p) ∧
          ∀ q, (D.L n).gain n x p ≤ (D.L n).gain n x q → q ≤ p := by
  obtain ⟨μ,h,unique⟩ := D.profile.representation
  refine ⟨μ,⟨h.support,h.total,h.formula,?_⟩,fun _ e => unique _ ⟨e.1,e.2.1,e.2.2.1⟩⟩
  intro n x a b
  obtain ⟨p,hp,_,best⟩ := D.optimum a b
  exact ⟨p,hp.trans (h.formula x),fun q => (D.upper a q).trans_eq hp.symm,
    fun q e => best q (hp.symm.trans_le e)⟩

#print axioms degree_law

end Graviterra.General.Ladder
end

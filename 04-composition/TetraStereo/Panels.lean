module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Decoding a fixed list of alternatives from maxima
Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The observations below are equalities of real maxima. The points may
belong to any type, and the scores can be nonlinear in the points.
The pairing theorem needs additivity only on the pairs being measured.
-/

noncomputable section
namespace Graviterra.Panels
open Finset
variable {X W I J : Type*}

/-- For a nonempty panel a point is forced exactly when some observed face is contained in {a}.
For realizable data the face is nonempty, hence is the singleton {a}.
An empty observed face precludes every matching list. In this case
both universal conditions hold vacuously for every a. -/
theorem forced_iff (s : X → W → ℝ) (E : Finset W) (H : W → ℝ)
    (ne : E.Nonempty) (a : X) :
    let feasible (x : X) := ∀ w ∈ E, s x w ≤ H w
    (∀ B : Finset X, B.Nonempty → (∀ x ∈ B, feasible x) →
      (∀ w ∈ E, ∃ x ∈ B, s x w = H w) → a ∈ B) ↔
    ∃ w ∈ E, ∀ x, feasible x → s x w = H w → x = a := by
  classical
  intro feasible
  constructor
  · intro h
    by_contra! hbad
    have choice (w : E) : ∃ x, feasible x ∧ s x w = H w ∧ x ≠ a :=
      hbad w w.property
    choose f hf using choice
    have hn : (univ.image f).Nonempty := by
      obtain ⟨w, hw⟩ := ne
      exact ⟨f ⟨w, hw⟩, mem_image_of_mem _ (mem_univ _)⟩
    have hit := h (univ.image f) hn (by
      intro x hx
      obtain ⟨w, _, rfl⟩ := mem_image.mp hx
      exact (hf w).1) (by
      intro w hw
      exact ⟨f ⟨w, hw⟩, mem_image_of_mem _ (mem_univ _), (hf ⟨w, hw⟩).2.1⟩)
    obtain ⟨w, _, eq⟩ := mem_image.mp hit
    exact (hf w).2.2 eq
  · rintro ⟨w, hw, only⟩ B _ good touch
    obtain ⟨x,hx,eq⟩ := touch w hw
    exact only x (good x hx) eq ▸ hx

/-- A positive combination of tight inequalities forces every equality.
Injectivity of the basic measurements turns this into a point certificate. -/
theorem positive_certificate [Fintype I] (s : X → I → ℝ) (a : X)
    (c : I → ℝ) (pos : ∀ i, 0 < c i) (sep : Function.Injective s)
    (B : Finset X) (cap : ∀ x ∈ B, ∀ i, s x i ≤ s a i)
    (attains : ∃ x ∈ B, ∑ i, c i * s x i = ∑ i, c i * s a i) :
    a ∈ B := by
  obtain ⟨x, hx, eq⟩ := attains
  have same : s x = s a := by
    funext i
    apply (cap x hx i).eq_of_not_lt
    intro lt
    exact (ne_of_lt (sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (cap x hx j) (pos j).le)
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left lt (pos i)⟩)) eq
  exact sep same ▸ hx

/-- A competitor of at most the true size can be decoded from the
panel and the sums of its words with the strict exposing words. -/
theorem doubled [Fintype I] [Fintype J] [Add W] (s : X → W → ℝ)
    (A : I → X) (B : J → X) (E : Set W) (p : I → W)
    (cover : ∀ i, p i ∈ E)
    (strict : ∀ i k, k ≠ i → s (A k) (p i) < s (A i) (p i))
    (sep : ∀ i x, (∀ w ∈ E, (∀ k, s (A k) w ≤ s (A i) w) →
      s x w = s (A i) w) → x = A i)
    (add : ∀ x i w, w ∈ E → s x (p i + w) = s x (p i) + s x w)
    (size : Fintype.card J ≤ Fintype.card I)
    (matchData : ∀ w, w ∈ E ∨ (∃ i, ∃ v ∈ E, p i + v = w) →
      (∀ i, ∃ j, s (A i) w ≤ s (B j) w) ∧ (∀ j, ∃ i, s (B j) w ≤ s (A i) w)) :
    ∃ e : I ≃ J, ∀ i, B (e i) = A i := by
  classical
  have top (i k) : s (A k) (p i) ≤ s (A i) (p i) := by
    by_cases h : k = i
    · exact h ▸ le_rfl
    exact (strict i k h).le
  have high (i) : ∃ j, s (A i) (p i) ≤ s (B j) (p i) :=
    (matchData _ (.inl (cover i))).1 i
  choose e he using high
  have unique (i k) (h : s (A i) (p i) ≤ s (B (e k)) (p i)) : i = k := by
    obtain ⟨t,ht⟩ := (matchData (p i + p k) (.inr ⟨i,p k,cover k,rfl⟩)).2 (e k)
    rw [add _ i _ (cover k),add _ i _ (cover k)] at ht
    have ti : t = i := by
      by_contra ne
      exact (add_lt_add_of_lt_of_le ((strict i t ne).trans_le h)
        ((top k t).trans (he k))).not_ge ht
    subst t
    by_contra ne
    exact (add_lt_add_of_le_of_lt h ((strict k i ne).trans_le (he k))).not_ge ht
  have inj : Function.Injective e := fun i k eq => unique i k (eq ▸ he i)
  have bij := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨inj, le_antisymm (Fintype.card_le_of_injective e inj) size⟩
  refine ⟨Equiv.ofBijective e bij, fun i => sep i (B (e i)) ?_⟩
  intro w hw won
  obtain ⟨j,hj⟩ := (matchData _ (.inr ⟨i,w,hw,rfl⟩)).1 i
  obtain ⟨k,rfl⟩ := bij.2 j
  rw [add _ i w hw,add _ i w hw] at hj
  obtain ⟨l,hl⟩ := (matchData _ (.inl hw)).2 (e k)
  have le := hl.trans (won l)
  have ik : i = k := unique i k (by linarith)
  subst k
  obtain ⟨m,hm⟩ := (matchData _ (.inl (cover i))).2 (e i)
  exact le_antisymm le (by linarith [hm.trans (top i m)])

end Graviterra.Panels

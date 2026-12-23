module
public import TetraStereo.Gaussian.Exchange

/-! # Graviterra · Implementing every finite diagram correspondence on vectors
The hypotheses allow a relation between arithmetic predicates. They therefore
apply to the graph of an isomorphism without requiring a separately named
syntax, model or set of generators.
-/
@[expose] public section
noncomputable section
namespace Graviterra.Reconstruction.ExchangeData
open Function Filter Shear Gaussian

abbrev Rank (W : Type) := (K : Type) → Set (K → W) → ℝ

def calibrated {W : Type} [AddCommGroup W] (u : Ultrafilter ℕ) (q : Raw →+ W) (R : Rank W) :=
  ∀ (K : Type) [Fintype K] (L : (n : ℕ) → AddSubgroup (K → E n)),
    R K {z | ∃ f : (n : ℕ) → Inputs n → K → E n,
      (∀ n w, f n w ∈ L n) ∧ (fun k => q (fun n w => f n w k)) = z} =
    limUnder (u : Filter ℕ) (fun n => Real.log (Nat.card (L n)) / Real.log (Nat.card (E n)))

def put {I W : Type} (u : I → W) (t : W) : Option I → W
  | none => t
  | some i => u i

def addition (W : Type) [AddCommGroup W] : Set (Option Bool → W) :=
  {u | u (some false) + u (some true) = u none}

abbrev Pairing (W : Type) := (I : Type) → Set (I → W) → Set (I → W) → Prop

structure Correspondence {W : Type} [AddCommGroup W] [Module ℚ W]
    (q : Raw →+ W) (R : Rank W) (τ : Pairing W) : Prop where
  labels : ∀ {I : Type} [Fintype I] {P Q}, τ I P Q →
    arithmetic q P ∧ arithmetic q Q ∧ R I P = R I Q
  full : ∀ {I : Type} [Fintype I], τ I Set.univ Set.univ
  cap : ∀ {I : Type} [Fintype I] {P Q P' Q'}, τ I P Q → τ I P' Q' →
    τ I (P ∩ P') (Q ∩ Q')
  sub : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → Option J) {P Q}, τ I P Q →
    τ J {v | put v 0 ∘ f ∈ P} {v | put v 0 ∘ f ∈ Q}
  drop : ∀ {I : Type} [Fintype I] {P Q}, τ (Option I) P Q →
    τ I {u | ∃ v, put u v ∈ P} {u | ∃ v, put u v ∈ Q}
  scalar : ∀ c : ℚ, τ Bool (graph (c • ·)) (graph (c • ·))
  add : τ (Option Bool) (addition W) (addition W)

/-- Paper 1, Lemma 7. One rational bijection transports every paired label. -/
theorem lift_correspondence (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (R : Rank W), Surjective q ∧
      (∀ x, q x = 0 ↔ negligible u x) ∧ calibrated u q R ∧
      ∀ τ : Pairing W, Correspondence q R τ → ∃ g : W ≃ₗ[ℚ] W,
        ∀ {I : Type} [Fintype I] {P Q : Set (I → W)}, τ I P Q → (fun x => g ∘ x) '' P = Q := by
  let _ := scalars Index u hu
  let S := model Index u hu
  let q := Hat.realize S
  let H := Hat.ambient S
  let R : Rank (V Index u hu) := fun _ P => Hat.rank (S := S) P
  refine ⟨V Index u hu,inferInstance,scalars Index u hu,q,R,Hat.onto S,
    Hat.realizes_zero S,fun _ [_] L => Hat.rank_hat (S := S) L,?_⟩
  intro τ h
  let W := V Index u hu
  let paired : {I : Type} → ScalarPairs.Pair W I → Prop := fun {I} P => τ I (P false) (P true)
  have named {I : Type} [Fintype I] {P : ScalarPairs.Pair W I} (hp : paired P)
      (b : Bool) : H.alg.has (P b) := by
    cases b
    · exact (h.labels hp).1
    exact (h.labels hp).2.1
  let basis : ScalarMeets.Basis (Hat.ranked S) := {
    test := fun P => paired (ScalarTerms.one P)
    unary := fun hp b => ScalarTerms.read_unary H (named hp b)
    rank := by
      intro P hp i j
      cases i <;> cases j
      · rfl
      · exact (h.labels hp).2.2
      · exact (h.labels hp).2.2.symm
      rfl
    full := h.full
    conj := fun hp hq => h.cap hp hq }
  let D : ScalarPairs.System (Hat.ranked S) := {
    basis := basis
    term := paired
    full := h.full
    conj := fun hp hq => h.cap hp hq
    pull := by
      intro I J _ _ f P hp
      exact h.sub (some ∘ f) hp
    drop := fun hp => h.drop hp
    direction := by
      intro I _ P hp
      let f : Option I → Option Unit := fun i => if i.isSome then none else some ()
      have he (v : Unit → W) : put v 0 ∘ f = put (0 : I → W) (v ()) := by
        ext i
        cases i <;> rfl
      have hh := h.sub f hp
      simp only [he] at hh
      exact hh
    label := fun hp b => H.label (named hp b)
    zero := fun hp b => H.zero (named hp b)
    diff := fun hp b => H.diff (named hp b)
    add := by
      intro I _ P hp b x y hx hy
      have ht := named hp b
      simpa only [zero_sub, sub_neg_eq_add] using H.diff ht hx (H.diff ht (H.zero ht) hy) }
  obtain ⟨g,hg⟩ := ScalarPairs.implement D ℚ ⟨h.scalar,h.add⟩ Cardinal.aleph0_lt_continuum
    (Hat.space_sum S)
  refine ⟨g,?_⟩
  intro I _ P Q hp
  have equiv : ∀ x : I → W, x ∈ P ↔ g ∘ x ∈ Q :=
    hg (P := fun b => if b then Q else P) hp
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (equiv x).mp hx
  intro hy
  have e : g ∘ (g.symm ∘ y) = y := by ext i; simp
  exact ⟨g.symm ∘ y,(equiv _).mpr (by rw [e]; exact hy),e⟩

#print axioms lift_correspondence
end Graviterra.Reconstruction.ExchangeData
end

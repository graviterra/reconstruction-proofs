module
public import TetraStereo.Gaussian.AbstractPhysical
/-!
# Graviterra · Universal fractional prediction on complete ranked systems

Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
open Filter Topology Set MeasureTheory

def scalarValue {W : Type} [AddCommGroup W] (S : System W) (X : W →+ W) (n : ℕ)
    (x : ℝ) (P : AddSubgroup (Fin (n+2) → W)) :=
  x * (S.R _).r (P ⊓ track X n) + ((n:ℝ)+(1+1)-x) * (S.R _).r (P ⊓ (front W n).ker)
    - (S.R _).r P

def Observes {W : Type} [AddCommGroup W] (S : System W) (X : W →+ W) :=
  (S.R _).good (track X 0) ∧
    ∀ {I : Type} [Fintype I] {P}, (S.D I).old P → ∀ v ∈ P, diag X I v ∈ P

/-- The degree law on any complete rank diagram of finite powers.
The width maximum uses the successful inputs and the prefix cost.
Prediction is the genuine infimum over all observed quotient tests.
The avoiding reference is needed only for the final two conclusions. -/
theorem degree_law {W : Type} [AddCommGroup W] (S : System W)
    (s : Contrast S) (X : W →+ W) (h : Observes S X) :
    (∀ v : Fin 2 → W, v ∈ track X 0 ↔ v 1 = X (v 0)) ∧
    (∀ (J : Type) (n : ℕ) (P : AddSubgroup (J × Fin (n+2) → W)) (x : J → W),
      x ∈ accepted X n P ↔ (fun p => X^[p.2.val] (x p.1)) ∈ P) ∧
    (∀ q : Probe S, (∀ x, x ∈ q.inputs ↔ ∃ y, duo x y ∈ q.R) ∧
      (∀ x, x ∈ q.correct X ↔ duo x (diag X _ x) ∈ q.R) ∧
      0 ≤ q.wins X ∧ q.wins X ≤ q.budget) ∧
    IsLeast (admissible S X) (prediction S X) ∧ prediction S X ≤ 1 ∧
    ∃ G : ℝ → ℝ, (∀ x ≤ 1, G x = 0) ∧ ConvexOn ℝ univ G ∧ Monotone G ∧
      (∀ x y, x ≤ y → G y - G x ≤ y-x) ∧
      (∀ (n : ℕ) (x : ℝ), (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 →
        ∃ P, (S.D (Fin (n+2))).old P ∧ scalarValue S X n x P = G x ∧
          (∀ Q, (S.D _).old Q → scalarValue S X n x Q ≤ G x) ∧
          ∀ Q, (S.D _).old Q → G x ≤ scalarValue S X n x Q → Q ≤ P) ∧
      (∀ (n : ℕ) (x : ℝ), (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 →
        ∀ (J : Type) [Fintype J],
          IsGreatest {y : ℝ | ∃ P, (S.D (J × Fin (n+2))).old P ∧ value S X n x P = y}
            (Fintype.card J * G x)) ∧
      (∃ μ : Measure ℝ, μ (Iio 1) = 0 ∧ μ univ ≤ 1 ∧
        (∀ x, G x = ∫ t, max (x-t) 0 ∂μ) ∧
        (∀ ν : Measure ℝ, ν (Iio 1) = 0 → ν univ ≤ 1 →
          (∀ x, G x = ∫ t, max (x-t) 0 ∂ν) → ν = μ) ∧
        ((S.D _).old (track X 0) ↔ μ = Measure.dirac 1)) ∧
      IsLeast {d : ℝ | ∃ P, (S.D _).old P ∧ distance (S.R _) P (track X 0) = d}
        (1 - G 2) ∧
      ∀ U : W →+ W, Observes S U → prediction S U = 0 →
        (∀ x, G x = 0 ↔ x * prediction S X ≤ 1) ∧
        ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
          (P : AddSubgroup (I → W)), (S.D I).old P →
          ∀ (b a : J → I) (l : K → I) (x : ℝ), 1 ≤ x →
            x * |record S P b a l X - record S P b a l U| ≤
              (S.R J).r (P.map (select W b)) + Fintype.card J * G x := by
  have t := from_graph s h.1 h.2
  let D := t.columns.ladder
  obtain ⟨μ,m,uniq⟩ := D.profile.representation
  refine ⟨track_pair,fun _ => accepted_iff X,fun q => ⟨q.inputs_iff,q.correct_iff,q.bounds t⟩,
    t.best.1,t.best.2,optimum t.columns,fun _ h => D.flat h,D.convex,D.increasing,D.lip,?_,
    t.width_max,⟨μ,m.support,m.total,m.formula,fun ν a b f => uniq ν ⟨a,b,f⟩,?_⟩,?_,?_⟩
  · intro n x hl hr
    obtain ⟨P,e,_,best⟩ := D.optimum hl hr
    have v (Q : (D.L n).X) : scalarValue S X n x Q.val = (D.L n).gain n x Q := by
      unfold scalarValue
      rw [one_add_one_eq_two]
      rfl
    exact ⟨P.val,P.property,(v P).trans e,fun Q q => (v ⟨Q,q⟩).le.trans (D.upper hl ⟨Q,q⟩),
      fun Q q l => best ⟨Q,q⟩ (l.trans (v ⟨Q,q⟩).le)⟩
  · rw [← D.graph_iff t.unit m]
    constructor
    · exact fun z => ⟨⟨_,z⟩,rfl⟩
    rintro ⟨P,e⟩
    have eq : P.val = track X 0 := congrArg (fun p : (D.L 0).A => p.val) e
    exact eq ▸ P.property
  · obtain ⟨⟨P,e⟩,best⟩ := D.nearest t.unit
    refine ⟨⟨P.val,P.property,e⟩,?_⟩
    rintro d ⟨Q,q,k⟩
    exact best ⟨⟨Q,q⟩,k⟩
  intro U k zero
  have u := from_graph s k.1 k.2
  exact ⟨t.onset u zero,fun _ _ _ _ _ _ _ p => t.score u zero p⟩

#print axioms degree_law
end Graviterra.General.Reach
end

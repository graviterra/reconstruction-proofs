module
public import TetraStereo.Gaussian.AbstractSignal
/-! # Graviterra · Realizing arbitrary rational experiments with coordinate selections
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
open Filter Topology
variable {W I J K : Type} [AddCommGroup W] [Module ℚ W]

/-- A rational matrix acts on an arbitrary rational vector space. -/
def rationalRows (W : Type) [AddCommGroup W] [Module ℚ W] [Fintype I]
    (A : J → I → ℚ) : (I → W) →+ (J → W) where
  toFun v j := ∑ i, A j i • v i
  map_zero' := by funext j; simp
  map_add' v w := by funext j; simp [smul_add, Finset.sum_add_distrib]

/-- Only the indicated instances of matrix closure are needed. -/
structure MatrixClosure (S : System W) : Prop where
  project : ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℚ)
    {P : AddSubgroup (I → W)}, (S.D _).old P → (S.D _).old (P.map (rationalRows W A))
  pull : ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℚ)
    {P : AddSubgroup (J → W)}, (S.R _).good P → (S.R _).good (P.comap (rationalRows W A))

/-- Decreasing limits in the ambient arithmetic metric are literal intersections. -/
def LiteralLimits (S : System W) :=
  ∀ {I : Type} [Fintype I] (Y : ℕ → AddSubgroup (I → W))
    (Z : AddSubgroup (I → W)), (∀ n, (S.R _).good (Y n)) →
    (S.R _).good Z → Antitone Y →
    Tendsto (fun n => distance (S.R I) (Y n) Z) atTop (𝓝 0) → Z = ⨅ n, Y n

variable {S : System W}

def tested [Fintype I] (P : AddSubgroup (I → W)) (B A : J → I → ℚ) (L : K → I → ℚ)
    (T : W →+ W) : AddSubgroup (K → W) :=
  (success P (rationalRows W B) (rationalRows W A) (diag T J)).map (rationalRows W L)

theorem matrix_rules (mat : MatrixClosure S) (lim : LiteralLimits S) :
    Contrast S ∧ Signal.Decreasing S := by
  constructor
  · intro I _ i j k P hP
    classical
    let M : Fin 2 → I → ℚ := fun t r =>
      if t = 0 then (if r = i then 1 else 0)
      else (if r = j then 1 else 0) - (if r = k then 1 else 0)
    have eq : rationalRows W M = contrast W i j k := by
      apply AddMonoidHom.ext
      intro v
      funext t
      by_cases h : t = 0
      · simp [rationalRows, M, contrast, h, ite_smul]
      simp [rationalRows, M, contrast, h, sub_smul, ite_smul, Finset.sum_sub_distrib]
    rw [← eq]
    exact mat.pull M hP
  intro I _ Y old dec
  let D := S.D I
  let N := S.R I
  have good (n) := D.named (old n)
  have m : Antitone (fun n => N.r (Y n)) := fun i j u => N.mono (good j) (good i) (dec u)
  have bd : BddBelow (Set.range fun n => N.r (Y n)) :=
    ⟨N.r ⊥,by rintro _ ⟨n,rfl⟩; exact N.mono N.base (good n) bot_le⟩
  obtain ⟨Z,z,t⟩ := D.chains old
    (fun i j => (le_total j i).imp (fun u => dec u) (fun u => dec u)) (tendsto_atTop_ciInf m bd)
  exact (lim Y Z good (D.named z) dec t) ▸ z

theorem matrix_experiment (mat : MatrixClosure S)
    [Fintype I] [Fintype J] [Fintype K]
    (P : AddSubgroup (I → W)) (old : (S.D _).old P)
    (B A : J → I → ℚ) (L : K → I → ℚ) :
    Signal.Presents S (tested P B A L) ∧
    ∃ (Q : AddSubgroup ((J ⊕ J ⊕ K) → W)) (b a : J → (J ⊕ J ⊕ K))
      (l : K → (J ⊕ J ⊕ K)), (S.D _).old Q ∧
      Q.map (select W b) = P.map (rationalRows W B) ∧
      ∀ T, Signal.response Q b a l T = tested P B A L T := by
  let M : (J ⊕ J ⊕ K) → I → ℚ := Sum.elim B (Sum.elim A L)
  let b : J → (J ⊕ J ⊕ K) := Sum.inl
  let a : J → (J ⊕ J ⊕ K) := Sum.inr ∘ Sum.inl
  let l : K → (J ⊕ J ⊕ K) := Sum.inr ∘ Sum.inr
  let Q := P.map (rationalRows W M)
  have hQ : (S.D _).old Q := mat.project M old
  have equal (T : W →+ W) : Signal.response Q b a l T = tested P B A L T := by
    ext y
    constructor
    · rintro ⟨_, ⟨⟨x,hx,rfl⟩, e⟩,rfl⟩
      exact ⟨x,⟨hx,e⟩,rfl⟩
    rintro ⟨x,⟨hx,e⟩,rfl⟩
    exact ⟨rationalRows W M x, ⟨⟨x,hx,rfl⟩, e⟩,rfl⟩
  refine ⟨⟨_,_,inferInstance,inferInstance,Q,b,a,l,hQ,funext equal⟩,Q,b,a,l,hQ,?_,equal⟩
  ext y
  constructor
  · rintro ⟨_, ⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨rationalRows W M x,⟨x,hx,rfl⟩,rfl⟩

/-- The same optimizing curve bounds all projected rational tests. -/
theorem matrix_bound (mat : MatrixClosure S) (lim : LiteralLimits S)
    (X U : W →+ W) (hX : Observes S X) (hU : Observes S U)
    (avoid : prediction S U = 0) :
    ∃ G : ℝ → ℝ, (∀ (n : ℕ) (x : ℝ), (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 →
      ∀ (J : Type) [Fintype J],
        IsGreatest {y : ℝ | ∃ P, (S.D (J × Fin (n+2))).old P ∧ value S X n x P = y}
          (Fintype.card J * G x)) ∧
      (∀ x, G x = 0 ↔ x * prediction S X ≤ 1) ∧
      ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
        (P : AddSubgroup (I → W)), (S.D I).old P →
        ∀ (B A : J → I → ℚ) (L : K → I → ℚ) (x : ℝ), 1 ≤ x →
          x * |(S.R K).r (tested P B A L X) - (S.R K).r (tested P B A L U)| ≤
            (S.R J).r (P.map (rationalRows W B)) + Fintype.card J * G x := by
  obtain ⟨_,_,_,_,_,G,_,_,_,_,_,maximum,_,_,last⟩ :=
    degree_law S (matrix_rules mat lim).1 X hX
  obtain ⟨zeros,bound⟩ := last U hU avoid
  refine ⟨G,maximum,zeros,?_⟩
  intro I J K _ _ _ P old B A L x hx
  obtain ⟨Q,b,a,l,hQ,hB,h⟩ := (matrix_experiment mat P old B A L).2
  rw [← hB, ← h X, ← h U]
  exact bound _ _ _ Q hQ b a l x hx

#print axioms matrix_rules
#print axioms matrix_experiment
#print axioms matrix_bound

end Graviterra.General.Reach
end

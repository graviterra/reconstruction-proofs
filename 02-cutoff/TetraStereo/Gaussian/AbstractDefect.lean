module
public import TetraStereo.Gaussian.AbstractTransport

/-!
# Graviterra · Distinguished marked differences from the graph
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Only one additional family of rational matrices is needed. Their two
outputs are vᵢ and vⱼ − vₖ. Coordinate projections of the graph already
supply the full rank-nullity identity on each distinguished domain.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {S : System W} {X : W →+ W} {I J : Type}

def contrast (W : Type) [AddCommGroup W] (i j k : I) : (I → W) →+ (Fin 2 → W) where
  toFun v := fun t => if t = 0 then v i else v j - v k
  map_zero' := by funext a; simp
  map_add' v w := by
    funext a
    change (if a = 0 then v i + w i else (v j + w j) - (v k + w k)) = _
    by_cases h : a = 0
    · simp [h]
    simp [h,add_sub_add_comm]

def Contrast (S : System W) := ∀ {I : Type} [Fintype I] (i j k : I)
  {P : AddSubgroup (Fin 2 → W)}, (S.R _).good P → (S.R I).good (P.comap (contrast W i j k))

def graph (f : (I → W) →+ (J → W)) :=
  (select W (Sum.inr (α := I)) - f.comp (select W Sum.inl)).ker

lemma graph_iff (f : (I → W) →+ (J → W)) (v : I ⊕ J → W) :
    v ∈ graph f ↔ select W Sum.inr v = f (select W Sum.inl v) :=
  sub_eq_zero

lemma track_pair (v : Fin 2 → W) : v ∈ track X 0 ↔ v 1 = X (v 0) := by
  change (back W 0 - (diag X _).comp (front W 0)) v = 0 ↔ _
  rw [AddMonoidHom.sub_apply, sub_eq_zero]
  refine ⟨fun h => congrFun h 0,fun h => ?_⟩
  funext i
  obtain rfl : i = 0 := by omega
  exact h

variable [Fintype I] [Fintype J]

lemma graph_defect (s : Contrast S) (t : (S.R _).good (track X 0)) (b a : J → I) :
    (S.R _).good (graph (select W a - (diag X J).comp (select W b))) := by
  let c := fun j : J => contrast W (Sum.inl (b j)) (Sum.inl (a j)) (Sum.inr j)
  have eq : graph (select W a - (diag X J).comp (select W b)) =
      allOf fun j => (track X 0).comap (c j) := by
    ext v
    rw [graph_iff]
    constructor
    · intro h j
      apply (track_pair (c j v)).mpr
      change v (.inl (a j)) - v (.inr j) = X (v (.inl (b j)))
      have e : v (.inr j) = v (.inl (a j)) - X (v (.inl (b j))) := congrFun h j
      rw [e,sub_sub_cancel]
    intro h
    funext j
    have z : v (.inl (a j)) - v (.inr j) = X (v (.inl (b j))) :=
      (track_pair (c j v)).mp (h j)
    change v (.inr j) = v (.inl (a j)) - X (v (.inl (b j)))
    rw [← z,sub_sub_cancel]
  rw [eq]
  exact closed_all _ ((S.D _).named (S.D _).top) (S.R _).meet _
    fun j => s _ _ _ t

lemma graph_linear (f : (I → W) →+ (J → W)) (g : (S.R _).good (graph f)) :
    Linear (S.R I) (S.R J) f := by
  let M := S.R (I ⊕ J)
  let B := select W (Sum.inl (β := J) (α := I))
  let A := select W (Sum.inr (α := I) (β := J))
  have b : Linear M (S.R I) B := (S.coord _).toLinear
  have a : Linear M (S.R J) A := (S.coord _).toLinear
  have inj : Set.InjOn B (graph f : Set (I ⊕ J → W)) := by
    intro v hv w hw e
    funext i
    cases i with
    | inl i => exact congrFun e i
    | inr j =>
      have t : A v = A w := ((graph_iff f v).mp hv).trans
        ((congrArg f e).trans ((graph_iff f w).mp hw).symm)
      exact congrFun t j
  have lift (x : I → W) : ∃ v ∈ graph f, B v = x ∧ A v = f x :=
    ⟨Sum.elim x (f x),(graph_iff f _).mpr rfl,rfl,rfl⟩
  have pre {Q} (q : (S.R J).good Q) : (S.R I).good (Q.comap f) := by
    have e : Q.comap f = (graph f ⊓ Q.comap A).map B := by
      ext x
      constructor
      · intro hx
        obtain ⟨v,hv,eq,t⟩ := lift x
        exact ⟨v,⟨hv,show A v ∈ Q from t.symm ▸ (show f x ∈ Q from hx)⟩,eq⟩
      rintro ⟨v,hv,rfl⟩
      have t : A v = f (B v) := (graph_iff f v).mp hv.1
      exact show f (B v) ∈ Q from t ▸ (show A v ∈ Q from hv.2)
    rw [e]
    exact b.image (M.meet g (a.pre q))
  have statement {P} (p : (S.R I).good P) :
      (S.R J).good (P.map f) ∧
        (S.R I).r P = (S.R J).r (P.map f) + (S.R I).r (P ⊓ f.ker) := by
    let D := graph f ⊓ P.comap B
    have h : M.good D := M.meet g (b.pre p)
    have eb : D.map B = P := by
      ext x
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact hv.2
      intro hx
      obtain ⟨v,hv,e,_⟩ := lift x
      exact ⟨v,⟨hv,show B v ∈ P from e.symm ▸ hx⟩,e⟩
    have ea : D.map A = P.map f := by
      ext y
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨B v,hv.2,((graph_iff f v).mp hv.1).symm⟩
      rintro ⟨x,hx,rfl⟩
      obtain ⟨v,hv,e,t⟩ := lift x
      exact ⟨v,⟨hv,show B v ∈ P from e.symm ▸ hx⟩,t⟩
    have ek : (D ⊓ A.ker).map B = P ⊓ f.ker := by
      ext x
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨hv.1.2,((graph_iff f v).mp hv.1.1).symm.trans hv.2⟩
      rintro ⟨hx,k⟩
      obtain ⟨v,hv,e,t⟩ := lift x
      exact ⟨v,⟨⟨hv,show B v ∈ P from e.symm ▸ hx⟩,t.trans k⟩,e⟩
    have r := a.nullity h
    have r₁ := b.injective h (inj.mono fun _ z => z.1)
    have r₂ := b.injective (M.meet h a.kernel) (inj.mono fun _ z => z.1.1)
    rw [r₁,r₂,eb,ea,ek] at r
    exact ⟨ea ▸ a.image h,r⟩
  exact ⟨pre (S.R J).base,fun h => (statement h).1,pre,fun h => (statement h).2⟩

theorem from_graph (s : Contrast S) (t : (S.R _).good (track X 0))
    (keep : ∀ {I : Type} [Fintype I] {P}, (S.D I).old P → ∀ v ∈ P, diag X I v ∈ P) :
    Mark S X := ⟨keep,fun b a => graph_linear _ (graph_defect s t b a)⟩

#print axioms from_graph
end Graviterra.General.Reach
end

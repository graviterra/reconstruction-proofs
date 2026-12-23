module
public import TetraStereo.Gaussian.LeastDiagram

/-! # Graviterra · Specialization with arbitrary adjoined ordinary graphs
Each arithmetic operator commuting with the ordinary multipliers and
preserving the original observations preserves the entire enlarged diagram.
This includes the orbit operators and conjugators simultaneously.
-/
@[expose] public section
noncomputable section
namespace Graviterra.Reconstruction.ExchangeData
open Function Filter Shear Gaussian Graviterra.Dyadic

variable {W : Type} [AddCommGroup W] [Module ℚ W]

/-- The intersection of all closed extensions containing all fixed ordinary graphs. -/
def WithOrdinary {C : Type} (q : Raw →+ W) (R : Rank W) (D : Labels W)
    (M : C → AddMonoid.End W) : Labels W :=
  fun I P => ∀ A, Laws q R A → Includes D A →
    (∀ c, A Bool (graph (M c))) → A I P

def readout {I J K : Type} (R : Rank W) (P : Set (I → W))
    (i o : J → I) (k : K → I) (X : W →+ W) : ℝ :=
  R K ((fun v : I → W => v ∘ k) '' {v ∈ P | v ∘ o - X ∘ (v ∘ i) = 0})

section Preservation

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) [Module ℚ (V Index u hu)]

theorem extension_preserves {I : Type} [Fintype I] {P : Set (I → V Index u hu)}
    (hp : WithOrdinary (Hat.realize (model Index u hu)) (fun _ P => Hat.rank (S := model Index u hu) P)
      (fun _ P => (observed Index u hu).has P) (action Index u hu) I P)
    (X : V Index u hu →+ V Index u hu)
    (hx : (Hat.ambient (model Index u hu)).alg.has (graph X))
    (keep : ScalarTable.Preserves (observed Index u hu) X)
    (comm : ∀ c x, X (action Index u hu c x) = action Index u hu c (X x)) :
    (Hat.ambient (model Index u hu)).alg.has P ∧ ∀ v ∈ P, X ∘ v ∈ P := by
  let S := model Index u hu
  let H := Hat.ambient S
  let T := experiment Index u hu
  let inv := ScalarClosed.invariant X
  let A : ScalarTerms.Old (V Index u hu) := {
    has := fun P => H.alg.has P ∧ inv.has P
    full := ⟨H.alg.full,inv.full⟩
    cap := fun h k => ⟨H.alg.cap h.1 k.1,inv.cap h.2 k.2⟩
    sub := by
      intro I J _ _ f P h
      exact ⟨H.alg.sub f h.1,inv.sub f h.2⟩
    drop := fun h => ⟨H.alg.drop h.1,inv.drop h.2⟩
    diag := ⟨H.alg.diag,inv.diag⟩ }
  have incl : ScalarTerms.InAmbient H A := fun {_} [_] {_} h => h.1
  have hd : Includes (fun _ P => (observed Index u hu).has P) (fun _ P => A.has P) :=
    fun {_} [_] {_} h => ⟨T.old h,keep h⟩
  have l := (minimal u hu).1
  have rules : Laws (Hat.realize S) (fun _ P => Hat.rank (S := S) P) (fun _ P => A.has P) := by
    refine ⟨incl,A.full,A.cap,A.sub,A.drop,A.diag,fun c => hd (l.scalar c),hd l.add,?_⟩
    intro J _ Q ha lim
    exact ⟨ha,ScalarClosed.keeps T.ranks incl hx (fun {_} [_] {_} h => h.2)
      (show (ScalarClosed.closure T.ranks incl).has Q from ⟨ha,lim⟩)⟩
  exact hp _ rules hd (fun c => ⟨T.ordinary.has c,fun v hv =>
    (comm c (v false)).symm.trans (congrArg X hv)⟩)

end Preservation

/-- Paper 1, Theorem 5. The domain may belong to the rank-closed extension
by the entire family of ordinary graphs. The constant one is attained. -/
theorem parameter_budget (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (q : Raw →+ W) (R : Rank W) (D : Labels W) (F : Selectors W)
      (U : W →+ W) (M : Field2 →+* AddMonoid.End W),
      Surjective q ∧ (∀ x, q x = 0 ↔ negligible u x) ∧ calibrated u q R ∧
      (∀ e x, F e (q x) = q (fun n w h => (e h).elim 0 (x n w))) ∧
      LeastDiagram q R F D ∧
      (∀ x, U (q x) = q (applyShear x)) ∧
      (∀ a : Int2, ∀ x, M (algebraMap Int2 Field2 a) (q x) = q (applyScalar a x)) ∧
      (∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P},
        WithOrdinary q R D M I P → ∀ (i o : J → I) (k : K → I) (s : Finset Field2),
        (∑ c ∈ s, |readout R P i o k (M c) - readout R P i o k U|) ≤
          R J ((fun v : I → W => v ∘ i) '' P)) ∧
      ∃ (P : Set (Bool → W)) (i o : Unit → Bool), D Bool P ∧
        R Unit ((fun v : Bool → W => v ∘ i) '' P) = 1 ∧
        |readout R P i o i (M 0) - readout R P i o i U| = 1 := by
  let _ := scalars Index u hu
  let S := model Index u hu
  let W := V Index u hu
  let q := Hat.realize S
  let R : Rank W := fun _ P => Hat.rank (S := S) P
  let D : Labels W := fun _ P => (observed Index u hu).has P
  let U := shear Index u hu
  let M := action Index u hu
  let T := experiment Index u hu
  refine ⟨W,inferInstance,scalars Index u hu,q,R,D,fun e => frame u hu e,U,M,Hat.onto S,
    Hat.realizes_zero S,fun _ [_] L => Hat.rank_hat (S := S) L,fun _ _ => rfl,minimal u hu,
    fun _ => rfl,?_,?_,?_⟩
  · intro a x
    have e : M (algebraMap Int2 Field2 a) = integral (dyadic Index u hu) a := ordinary_base _ _
    rw [e]
    rfl
  · intro I J K _ _ _ P hp i o k s
    have ha := (extension_preserves u hu hp _ (T.ordinary.has 0) (T.keepC 0)
      (T.ordinary.commute 0)).1
    have hs : ScalarTable.Stable (Sum.elim (fun c => M c) (Cubic.orbit U)) P := by
      intro y
      refine (extension_preserves u hu hp _ (T.full.has y) ?_
        (fun c => T.full.commute y (.inl c))).2
      cases y with
      | inl c => exact T.keepC c
      | inr j => exact T.keepU j
    have ht : ScalarTable.OrbitFixed (Hat.ambient S) (fun c => M c) (Cubic.orbit U) P := by
      intro j
      obtain ⟨L,hL,keep,h,f⟩ := T.orbit j
      exact ⟨L,hL,(extension_preserves u hu hp L.toAddMonoidHom hL keep f).2,h,f⟩
    have bound := T.budget i o k ha hs ht s
    rw [show Cubic.orbit (shear Index u hu) 0 = U by simp only [Cubic.orbit,pow_zero,pow_one,U]] at bound
    exact bound
  let i : Unit → Bool := fun _ => false
  let o : Unit → Bool := fun _ => true
  let P : Set (Bool → W) := graph (0 : W →+ W)
  have old : D Bool P := by
    have h := (minimal u hu).1.scalar 0
    have e : (fun x : W => (0 : ℚ) • x) = (0 : W →+ W) := funext fun x => zero_smul ℚ x
    change D Bool (graph (fun x : W => (0 : ℚ) • x)) at h
    rw [e] at h
    exact h
  have all : (fun v : Bool → W => v ∘ i) '' P = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    exact ⟨fun b => if b then 0 else v (),rfl,funext fun _ => rfl⟩
  have full : R Unit Set.univ = 1 := T.ranks.whole.trans (by simp)
  have zero : R Unit {0} = 0 := T.ranks.empty
  refine ⟨P,i,o,old,all ▸ ?_,?_⟩
  · exact full
  have left : readout R P i o i (M 0) = 1 := by
    rw [map_zero]
    have h : {v ∈ P | v ∘ o - (0 : W →+ W) ∘ (v ∘ i) = 0} = P := by
      ext v
      refine ⟨fun t => t.1, fun t => ⟨t,sub_eq_zero.mpr ?_⟩⟩
      exact funext fun _ => Eq.symm t
    exact (congrArg (R Unit) ((congrArg (fun Z => (fun v : Bool → W => v ∘ i) '' Z) h).trans all)).trans full
  have inj : Injective U := by
    have g := ((Seven.main u hu).2.1 0).invertible.1
    intro x y e
    apply g
    change M 0 x - U x = M 0 y - U y
    rw [e,map_zero]
    rfl
  have right : readout R P i o i U = 0 := by
    have h : (fun v : Bool → W => v ∘ i) '' {v ∈ P | v ∘ o - U ∘ (v ∘ i) = 0} = {0} := by
      ext v
      constructor
      · rintro ⟨w,⟨hw,he⟩,rfl⟩
        exact funext fun j => inj ((congrFun (sub_eq_zero.mp he) j).symm.trans
          ((Eq.symm hw).trans (map_zero U).symm))
      rintro rfl
      exact ⟨0,⟨rfl,sub_eq_zero.mpr (funext fun _ => (map_zero U).symm)⟩,rfl⟩
    exact (congrArg (R Unit) h).trans zero
  rw [left,right,sub_zero,abs_one]

#print axioms parameter_budget
end Graviterra.Reconstruction.ExchangeData
end

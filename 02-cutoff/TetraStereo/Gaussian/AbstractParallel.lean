module
public import TetraStereo.Gaussian.AbstractColumns

/-!
# Graviterra · Additivity of rank across independent lanes
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The finite product law is a consequence of coordinate rank-nullity.
The proof also covers the empty product.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {I J : Type}

def allOf {V : Type} [AddCommGroup V] (A : J → AddSubgroup V) : AddSubgroup V where
  carrier := {v | ∀ j, v ∈ A j}
  zero_mem' j := (A j).zero_mem
  add_mem' h g j := (A j).add_mem (h j) (g j)
  neg_mem' h j := (A j).neg_mem (h j)

variable [Fintype I] [Fintype J]

lemma closed_all {V : Type} [AddCommGroup V] (H : AddSubgroup V → Prop) (top : H ⊤)
    (meet : ∀ {P Q}, H P → H Q → H (P ⊓ Q))
    (A : J → AddSubgroup V) (h : ∀ j, H (A j)) : H (allOf A) := by
  classical
  let B : Finset J → AddSubgroup V := fun s => allOf fun j => if j ∈ s then A j else ⊤
  suffices t : ∀ s, H (B s) by simpa only [B,Finset.mem_univ,ite_true] using t Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have e : B ∅ = ⊤ := by
      apply top_le_iff.mp
      intro v _ j
      simp
    exact e.symm ▸ top
  | @insert j s hj ih =>
    have e : B (insert j s) = A j ⊓ B s := by
      ext v
      change (∀ i, v ∈ if i ∈ insert j s then A i else ⊤) ↔
        v ∈ A j ∧ ∀ i, v ∈ if i ∈ s then A i else ⊤
      constructor
      · intro a
        refine ⟨by simpa using a j,fun i => ?_⟩
        by_cases u : i ∈ s
        · simpa [u] using a i
        simp [u]
      rintro ⟨a,b⟩ i
      by_cases u : i = j
      · subst i
        simpa using a
      simpa [u] using b i
    rw [e]
    exact meet (h j) ih

def slice (W : Type) [AddCommGroup W] (j : J) : (J × I → W) →+ (I → W) :=
  select W (Prod.mk j)

def parallel (J : Type) (P : AddSubgroup (I → W)) :=
  allOf fun j : J => P.comap (slice W j)

variable (S : System W) {P : AddSubgroup (I → W)}

lemma System.parallel_old (J : Type) [Fintype J] (p : (S.D I).old P) :
    (S.D (J × I)).old (parallel J P) :=
  closed_all _ (S.D _).top (S.D _).meet _ fun _ => (S.coord _).pull p

lemma System.parallel_rank (J : Type) [Fintype J] (p : (S.R I).good P) :
    (S.R (J × I)).good (parallel J P) ∧
    (S.R (J × I)).r (parallel J P) = Fintype.card J * (S.R I).r P := by
  classical
  let N := S.R (J × I)
  let B (s : Finset J) := allOf fun j => (if j ∈ s then P else ⊥).comap (slice W j)
  have h (s) : N.good (B s) := by
    apply closed_all _ ((S.D _).named (S.D _).top) N.meet
    intro j
    apply (S.coord _).pre
    split
    · exact p
    exact (S.R _).base
  have t (s : Finset J) : N.r (B s) = s.card * (S.R I).r P := by
    induction s using Finset.induction_on with
    | empty =>
      have e : B ∅ = ⊥ := by
        apply le_bot_iff.mp
        intro v hv
        apply AddSubgroup.mem_bot.mpr
        funext ⟨j,i⟩
        have b : slice W j v = 0 := by
          have a : slice W j v ∈ if j ∈ (∅ : Finset J) then P else ⊥ := hv j
          simpa using a
        exact congrFun b i
      simp [e,N.zero]
    | @insert j s hj ih =>
      have f : (B (insert j s)).map (slice W j) = P := by
        ext v
        constructor
        · rintro ⟨w,hw,rfl⟩
          have a : slice W j w ∈ if j ∈ insert j s then P else ⊥ := hw j
          simpa using a
        intro hv
        let w : J × I → W := fun z => if z.1 = j then v z.2 else 0
        have e : slice W j w = v := by funext i; simp [slice,select,w]
        refine ⟨w,?_,e⟩
        intro i
        change slice W i w ∈ if i ∈ insert j s then P else ⊥
        by_cases z : i = j
        · subst i
          simpa [e] using hv
        have q : slice W i w = 0 := by funext k; simp [slice,select,w,z]
        rw [q]
        exact AddSubgroup.zero_mem _
      have k : B (insert j s) ⊓ (slice W j).ker = B s := by
        ext v
        change ((∀ i, slice W i v ∈ if i ∈ insert j s then P else ⊥) ∧ slice W j v = 0) ↔
          (∀ i, slice W i v ∈ if i ∈ s then P else ⊥)
        constructor
        · rintro ⟨a,b⟩ i
          by_cases z : i = j
          · subst i
            rw [b]
            exact AddSubgroup.zero_mem _
          simpa [z] using a i
        intro a
        refine ⟨fun i => ?_,by simpa [hj] using a j⟩
        by_cases z : i = j
        · subst i
          have e : slice W j v = 0 := by simpa [hj] using a j
          rw [e]
          exact AddSubgroup.zero_mem _
        simpa [z] using a i
      have r : N.r (B (insert j s)) = _ := (S.coord (Prod.mk j)).nullity (h (insert j s))
      change N.r _ = (S.R I).r ((B _).map (slice W j)) + N.r (B _ ⊓ (slice W j).ker) at r
      rw [r,f,k,ih,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
      ring
  simpa only [B,Finset.mem_univ,ite_true,Finset.card_univ,parallel] using
    And.intro (h Finset.univ) (t Finset.univ)

end Graviterra.General.Reach
end

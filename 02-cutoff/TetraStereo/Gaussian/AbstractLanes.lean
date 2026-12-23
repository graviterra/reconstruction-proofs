module
public import TetraStereo.Gaussian.AbstractParallel

/-!
# Graviterra · From finite powers to width-indexed trajectories
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {S : System W} {X : W →+ W} {I J : Type}

def rows (P : AddSubgroup (J × I → W)) : Set (J → I → W) :=
  {v | Function.uncurry v ∈ P}

lemma rows_inj : Function.Injective (rows (J := J) (I := I) (W := W)) := by
  intro P Q e
  ext v
  change Function.curry v ∈ rows P ↔ Function.curry v ∈ rows Q
  rw [e]

def flat (V : Set (J → I → W)) : AddSubgroup (J × I → W) := by
  classical
  exact if h : ∃ P, rows P = V then h.choose else ⊥

lemma flat_rows (P : AddSubgroup (J × I → W)) : flat (rows P) = P := by
  have h : ∃ Q, rows Q = rows P := ⟨_,rfl⟩
  rw [flat,dite_eq_left h]
  exact rows_inj h.choose_spec

lemma rows_zero : rows (⊥ : AddSubgroup (J × I → W)) = {0} := by
  ext v
  constructor
  · intro h
    have a : Function.uncurry v = 0 := AddSubgroup.mem_bot.mp h
    exact Set.mem_singleton_iff.mpr (funext fun i => funext fun j => congrFun a (i,j))
  rintro (rfl : v = 0)
  exact (⊥ : AddSubgroup (J × I → W)).zero_mem

lemma rows_column (j : J) (P : AddSubgroup (J × I → W)) :
    (P.map (slice W j) : Set (I → W)) = column j (rows P) := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨Function.curry w,hw,rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨Function.uncurry w,hw,rfl⟩

lemma rows_fibre (j : J) (P : AddSubgroup (J × I → W)) :
    rows (P ⊓ (slice W j).ker) = fibre j (rows P) := rfl

lemma rows_box (P : AddSubgroup (I → W)) (J : Type) :
    rows (parallel J P) = box J (P : Set (I → W)) := rfl

lemma Map.ker_old {E V : Type} [AddCommGroup E] [AddCommGroup V] {M : Rank E}
    {N : Rank V} {C : Catalogue M} {D : Catalogue N} {f : E →+ V}
    (b : Map C D f) : C.old f.ker := b.pull D.zero

def Mark.width (h : Mark S X) (n : ℕ) (J : Type) [Fintype J] :
    Width (h.columns.L n) (Word W n) J (h.columns.view n) where
  meet _ _ := rfl
  old P := ∃ Q, (S.D (J × Fin (n+2))).old Q ∧ rows Q = P
  named P := ∃ Q, (S.R (J × Fin (n+2))).good Q ∧ rows Q = P
  r P := (S.R (J × Fin (n+2))).r (flat P)
  inside := by
    rintro _ ⟨Q,q,rfl⟩
    exact ⟨Q,(S.D _).named q,rfl⟩
  cap := by
    rintro _ _ ⟨Q,q,rfl⟩ ⟨R,r,rfl⟩
    exact ⟨_,(S.R _).meet q r,rfl⟩
  zero := by
    rintro _ ⟨Q,_,rfl⟩
    exact Q.zero_mem
  base := by rw [← rows_zero,flat_rows,(S.R _).zero]
  project := by
    rintro j _ ⟨Q,q,rfl⟩
    exact ⟨⟨_,(S.coord (Prod.mk j)).project q⟩,rows_column j Q⟩
  restrict := by
    rintro j _ ⟨Q,q,rfl⟩
    exact ⟨_,(S.D _).meet q (S.coord (Prod.mk j)).ker_old,rows_fibre j Q⟩
  copies p := ⟨_,S.parallel_old J p.property,rfl⟩
  product := by
    intro a
    obtain ⟨u,v⟩ := S.parallel_rank J a.property
    exact ⟨⟨_,u,rfl⟩,(congrArg (S.R _).r (flat_rows (parallel J a.val))).trans v⟩
  nullity := by
    rintro j _ ⟨Q,q,rfl⟩
    refine ⟨⟨_,(S.coord (Prod.mk j)).image q⟩,rows_column j Q,?_⟩
    rw [← rows_fibre,flat_rows,flat_rows,add_comm (G := ℝ)]
    exact (S.coord (Prod.mk j)).nullity q

#print axioms Mark.width
end Graviterra.General.Reach
end

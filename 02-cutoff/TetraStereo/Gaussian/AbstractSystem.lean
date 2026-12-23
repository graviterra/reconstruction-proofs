module
public import TetraStereo.Gaussian.AbstractLayer

/-!
# Graviterra · Ranked systems of finite powers
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

This formulation only uses additive subgroups, coordinate selections,
and the instances of arithmetic linearity for the marked differences.
It requires no scalar multiplication in the ambient group.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {I J : Type}

def select (W : Type) [AddCommGroup W] (f : J → I) : (I → W) →+ (J → W) where
  toFun v := v ∘ f
  map_zero' := rfl
  map_add' _ _ := rfl

def diag (X : W →+ W) (I : Type) : (I → W) →+ (I → W) where
  toFun v := X ∘ v
  map_zero' := by funext i; exact X.map_zero
  map_add' v w := by funext i; exact X.map_add (v i) (w i)

structure System (W : Type) [AddCommGroup W] where
  R : ∀ I : Type, [Fintype I] → Rank (I → W)
  D : ∀ I : Type, [Fintype I] → Catalogue (R I)
  coord : ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → I), Map (D I) (D J) (select W f)
  unit : ∀ (I : Type) [Fintype I], (R I).r ⊤ = Fintype.card I

structure Mark (S : System W) (X : W →+ W) : Prop where
  preserve : ∀ {I : Type} [Fintype I] {P}, (S.D I).old P → ∀ v ∈ P, diag X I v ∈ P
  linear : ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → I),
    Linear (S.R I) (S.R J) (select W g - (diag X J).comp (select W f))

abbrev front (W : Type) [AddCommGroup W] (n : ℕ) : Word W n →+ (Fin (n+1) → W) :=
  select W Fin.castSucc

abbrev back (W : Type) [AddCommGroup W] (n : ℕ) : Word W n →+ (Fin (n+1) → W) :=
  select W Fin.succ

def track (X : W →+ W) (n : ℕ) := (back W n - (diag X _).comp (front W n)).ker

lemma tracks (X : W →+ W) (n : ℕ) : (track X n : Set (Word W n)) = Set.range (path X n) := by
  ext v
  change (back W n - (diag X _).comp (front W n)) v = 0 ↔ _
  rw [AddMonoidHom.sub_apply, sub_eq_zero]
  constructor
  · intro h
    refine ⟨v 0,?_⟩
    funext i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      change X^[i.val+1] (v 0) = v i.succ
      rw [Function.iterate_succ_apply']
      exact (congrArg X ih).trans (congrFun h i).symm
  rintro ⟨x,rfl⟩
  funext i
  exact Function.iterate_succ_apply' X i.val x

lemma endpoint (W : Type) [AddCommGroup W] (n : ℕ) :
    ((front W n).ker : Set (Word W n)) = terminal n := by
  ext v
  exact ⟨fun h i => congrFun (show front W n v = 0 from h) i,
    fun h => (show front W n v = 0 from funext h)⟩

lemma path_start (X : W →+ W) (n : ℕ) (v : Word W n) (h : v ∈ track X n) (e : v 0 = 0) :
    v = 0 := by
  obtain ⟨x,rfl⟩ := show v ∈ Set.range (path X n) from (tracks X n) ▸
    (show v ∈ (track X n : Set (Word W n)) from h)
  change x = 0 at e
  subst x
  funext i
  exact Function.iterate_fixed X.map_zero i.val

lemma track_disjoint (X : W →+ W) (n : ℕ) :
    track X n ⊓ (front W n).ker = ⊥ := by
  apply le_bot_iff.mp
  intro v h
  exact AddSubgroup.mem_bot.mpr (path_start X n v h.1 (congrFun
    (show front W n v = 0 from h.2) 0))

variable {S : System W} {X : W →+ W}

lemma Mark.named (h : Mark S X) (n : ℕ) : (S.R _).good (track X n) :=
  (h.linear Fin.castSucc Fin.succ).kernel

lemma Mark.one (h : Mark S X) (n : ℕ) : (S.R _).r (track X n) = 1 := by
  let f := fun _ : Fin 1 => (0 : Fin (n+2))
  have t := (S.coord f).nullity (h.named n)
  have full : (track X n).map (select W f) = ⊤ := by
    apply top_le_iff.mp
    intro v _
    refine ⟨path X n (v 0),?_,?_⟩
    · change path X n (v 0) ∈ (track X n : Set (Word W n))
      rw [tracks]
      exact ⟨_,rfl⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  have zero : track X n ⊓ (select W f).ker = ⊥ := by
    apply le_bot_iff.mp
    intro v a
    exact AddSubgroup.mem_bot.mpr (path_start X n v a.1 (congrFun
      (show select W f v = 0 from a.2) 0))
  rw [full,zero,S.unit,(S.R _).zero,Fintype.card_fin,Nat.cast_one,add_zero] at t
  exact t

def Mark.layer (h : Mark S X) (n : ℕ) : Layer :=
  (S.D _).layer (track X n) (front W n).ker (h.named n) (S.coord _).kernel
    (h.one n).le (track_disjoint X n)
end Graviterra.General.Reach
end

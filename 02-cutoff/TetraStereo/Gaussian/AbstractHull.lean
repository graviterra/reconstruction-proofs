module
public import TetraStereo.Gaussian.AbstractUniversal

/-!
# Graviterra · Least observed hulls of arbitrary sets
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Literal intersections are needed here because a preserver need not
have a distinguished graph. A sequence of almost minimal observed
superspaces suffices to realize any set-theoretic observed hull.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach.Signal
open Filter Topology
variable {W : Type} [AddCommGroup W] {S : System W} {I : Type} [Fintype I]

def Decreasing (S : System W) :=
  ∀ {I : Type} [Fintype I] (Y : ℕ → AddSubgroup (I → W)),
    (∀ n, (S.D I).old (Y n)) → Antitone Y → (S.D I).old (⨅ n, Y n)

def close (S : System W) (A : Set (I → W)) :=
  sInf {P : AddSubgroup (I → W) | (S.D I).old P ∧ A ⊆ P}

lemma include_set (S : System W) (A : Set (I → W)) : A ⊆ close S A := by
  intro v h
  exact AddSubgroup.mem_sInf.mpr fun _ p => p.2 h

lemma least {A : Set (I → W)} {P : AddSubgroup (I → W)}
    (p : (S.D I).old P) (h : A ⊆ P) : close S A ≤ P := sInf_le ⟨p,h⟩

lemma observed (c : Decreasing S) (A : Set (I → W)) : (S.D _).old (close S A) := by
  let D := S.D I
  let N := S.R I
  let R := N.r '' {P | D.old P ∧ A ⊆ P}
  have ne : R.Nonempty := ⟨_,⊤,⟨D.top,fun _ _ => AddSubgroup.mem_top _⟩,rfl⟩
  have bd : BddBelow R := by
    refine ⟨N.r ⊥,?_⟩
    rintro _ ⟨P,p,rfl⟩
    exact N.mono N.base (D.named p.1) bot_le
  obtain ⟨t,_,lim,r⟩ := exists_seq_tendsto_sInf ne bd
  choose Y h e using r
  let Z : ℕ → AddSubgroup (I → W) := Nat.rec (motive := fun _ => AddSubgroup (I → W)) (Y 0) (fun n Q => Q ⊓ Y (n+1))
  have hz (n) : D.old (Z n) ∧ ∀ ⦃v⦄, v ∈ A → v ∈ Z n := by
    induction n with
    | zero => exact h 0
    | succ n ih =>
      exact ⟨D.meet ih.1 (h _).1,fun _ a => ⟨ih.2 a,(h _).2 a⟩⟩
  have dec : Antitone Z := antitone_nat_of_succ_le fun _ => inf_le_left
  have old : D.old (iInf Z) := c Z (fun n => (hz n).1) dec
  have cover : ∀ ⦃v⦄, v ∈ A → v ∈ iInf Z := fun _ a => AddSubgroup.mem_iInf.mpr fun n => (hz n).2 a
  have low : N.r (iInf Z) ≤ sInf R := by
    apply ge_of_tendsto lim
    apply Eventually.of_forall
    intro n
    rw [← e n]
    apply N.mono (D.named old) (D.named (h n).1)
    apply le_trans (iInf_le Z n)
    cases n with
    | zero => exact le_rfl
    | succ _ => exact inf_le_right
  have eq : close S A = iInf Z := by
    refine le_antisymm (least old cover) (le_sInf ?_)
    intro P p
    have b : N.r (iInf Z) ≤ N.r (iInf Z ⊓ P) :=
      low.trans (csInf_le bd ⟨_,⟨D.meet old p.1,fun _ a => ⟨cover a,p.2 a⟩⟩,rfl⟩)
    exact (N.identify (D.named (D.meet old p.1)) (D.named old) inf_le_left b).ge.trans inf_le_right
  rw [eq]
  exact old

#print axioms observed
end Graviterra.General.Reach.Signal
end

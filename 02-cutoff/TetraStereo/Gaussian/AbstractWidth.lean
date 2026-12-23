module
public import TetraStereo.Gaussian.AbstractWords

/-!
# Graviterra · Finite widths in the abstract degree law

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The proof cuts off one lane at a time. For an observed relation the
rank-nullity decomposition is exact. For a trajectory or final-kernel
intersection its projected part can only be smaller than the corresponding
unary intersection. Products of the unary maximizing relation realize the
bound, including at empty width.
-/

@[expose] public section
noncomputable section
namespace Graviterra.General

open Set

variable {V J : Type} [Zero V]

def box (J : Type) (A : Set V) : Set (J → V) := {v | ∀ j, v j ∈ A}
def fibre (j : J) (P : Set (J → V)) := {v ∈ P | v j = 0}
def column (j : J) (P : Set (J → V)) := (fun v => v j) '' P

/-- Finite-width relations over a single layer, with the coordinate instances
of rank-nullity and product additivity stated explicitly. -/
structure Width (S : Layer) (V J : Type) [Zero V] [Fintype J] (view : S.A ↪o Set V) where
  meet : ∀ a b, view (a ⊓ b) = view a ∩ view b
  old : Set (J → V) → Prop
  named : Set (J → V) → Prop
  r : Set (J → V) → ℝ
  inside : ∀ P, old P → named P
  cap : ∀ P Q, named P → named Q → named (P ∩ Q)
  zero : ∀ P, named P → 0 ∈ P
  base : r {0} = 0
  project : ∀ j P, old P → ∃ p, view (S.e p) = column j P
  restrict : ∀ j P, old P → old (fibre j P)
  copies : ∀ p, old (box J (view (S.e p)))
  product : ∀ a, named (box J (view a)) ∧ r (box J (view a)) = Fintype.card J * S.r a
  nullity : ∀ j P, named P → ∃ a, view a = column j P ∧ r P = r (fibre j P) + S.r a

namespace Width
variable {S : Layer} [Fintype J] {view : S.A ↪o Set V} (H : Width S V J view)

def hits (a : S.A) (P : Set (J → V)) := H.r (P ∩ box J (view a))

def gain (n : ℕ) (x : ℝ) (P : Set (J → V)) :=
  x * H.hits S.T P + ((n:ℝ)+1+1-x) * H.hits S.K P - H.r P

lemma hits_le (a : S.A) (j : J) {P : Set (J → V)} (hp : H.old P)
    (p : S.X) (e : view (S.e p) = column j P) :
    H.hits a P ≤ H.hits a (fibre j P) + S.contact a p := by
  obtain ⟨b,hb,r⟩ := H.nullity j _ (H.cap _ _ (H.inside _ hp) (H.product a).1)
  have eq : fibre j (P ∩ box J (view a)) = fibre j P ∩ box J (view a) := by
    ext v
    exact and_right_comm
  rw [eq] at r
  refine r.trans_le (add_le_add le_rfl (S.strict.monotone (view.le_iff_le.mp ?_)))
  rw [H.meet,e,hb]
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨⟨v,hv.1,rfl⟩,hv.2 j⟩

lemma split (j : J) {P : Set (J → V)} (hp : H.old P)
    (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hs : x ≤ (n:ℝ)+2) :
    ∃ p, H.gain n x P ≤ H.gain n x (fibre j P) + S.gain n x p := by
  obtain ⟨p,e⟩ := H.project j _ hp
  obtain ⟨a,ha,r⟩ := H.nullity j _ (H.inside _ hp)
  rw [view.injective (ha.trans e.symm)] at r
  refine ⟨p,?_⟩
  unfold gain Layer.gain Layer.mass Layer.hits Layer.last
  linarith only [r,mul_le_mul_of_nonneg_left (H.hits_le S.T j hp p e) hx,
    mul_le_mul_of_nonneg_left (H.hits_le S.K j hp p e) (sub_nonneg.mpr hs)]

lemma trivial_gain (n : ℕ) (x : ℝ) : H.gain n x {0} = 0 := by
  have h (a : S.A) : H.hits a {0} = 0 := by
    have sub : ({0} : Set (J → V)) ⊆ box J (view a) :=
      singleton_subset_iff.mpr (H.zero _ (H.product a).1)
    unfold hits
    rw [inter_eq_self_of_subset_left sub,H.base]
  rw [gain,h,h,H.base]
  ring

lemma bound {n : ℕ} {x c : ℝ} (hx : 0 ≤ x) (hs : x ≤ (n:ℝ)+2)
    (u : ∀ p, S.gain n x p ≤ c) {P : Set (J → V)} (hp : H.old P) :
    H.gain n x P ≤ Fintype.card J * c := by
  classical
  suffices f : ∀ s : Finset J, ∀ Q, H.old Q → (∀ v ∈ Q, ∀ i ∉ s, v i = 0) →
      H.gain n x Q ≤ s.card * c by
    exact f Finset.univ P hp (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Q hq z
    have eq : Q = {0} := by
      apply Set.Subset.antisymm
      · intro v hv
        exact Set.mem_singleton_iff.mpr (funext fun i => z v hv i (by simp))
      exact singleton_subset_iff.mpr (H.zero _ (H.inside _ hq))
    simp [eq,H.trivial_gain]
  | @insert j s hj ih =>
    intro Q hq z
    obtain ⟨p,hp⟩ := H.split j hq n x hx hs
    have rest : ∀ v ∈ fibre j Q, ∀ i ∉ s, v i = 0 := by
      intro v hv i hi
      by_cases h : i = j
      · exact h.symm ▸ hv.2
      exact z v hv.1 i (by simp [h,hi])
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact hp.trans (add_le_add (ih _ (H.restrict j _ hq) rest) (u p))

lemma copies_gain (n : ℕ) (x : ℝ) (p : S.X) :
    H.gain n x (box J (view (S.e p))) = Fintype.card J * S.gain n x p := by
  have h (a : S.A) : H.hits a (box J (view (S.e p))) = Fintype.card J * S.contact a p := by
    have eq : box J (view (S.e p)) ∩ box J (view a) = box J (view (S.e p ⊓ a)) := by
      rw [H.meet]
      ext v
      exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
    unfold hits
    rw [eq]
    exact (H.product _).2
  rw [gain,h,h,(H.product _).2]
  unfold Layer.gain Layer.mass Layer.hits Layer.last
  ring

end Width

theorem Columns.optimal_width {W : Type} [Zero W] {X : W → W} (C : Columns W X)
    (n : ℕ) (x : ℝ) (hl : (n:ℝ)+1 ≤ x) (hr : x ≤ (n:ℝ)+2)
    (J : Type) [Fintype J] (H : Width (C.L n) (Word W n) J (C.view n)) :
    IsGreatest {y : ℝ | ∃ P, H.old P ∧ H.gain n x P = y}
      (Fintype.card J * C.ladder.curve x) := by
  obtain ⟨p,hp,_⟩ := C.ladder.optimum hl hr
  constructor
  · exact ⟨_,H.copies p,(H.copies_gain n x p).trans (congrArg _ hp)⟩
  rintro _ ⟨P,hP,rfl⟩
  have hx : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact H.bound hx hr (C.ladder.upper hl) hP

#print axioms Columns.optimal_width

end Graviterra.General
end

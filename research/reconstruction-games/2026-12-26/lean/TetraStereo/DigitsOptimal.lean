module
public import TetraStereo.DigitsBox
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]


variable {I J : Type} [Fintype J] {t : ℕ}

def succeeds (P N : J → Set I) (z : Pack J t) :=
  valid z ∧ ∀ i, 1 ≤ ∑ j, (value z j : ℝ) * rowGap P N z.1 i j
def best (P N : J → Set I) (z : Pack J t) := succeeds P N z ∧
  ¬∃ y : Pack J t, (valid z ∧ valid y ∧ z.1=y.1) ∧ cost y < cost z ∧ succeeds P N y

theorem contest [Fintype I] (P N : J → Set I) :
    Semi (succeeds (t:=t) P N) := by
  have test (i : I) : Semi (fun z : Pack J t => valid z ∧
      1 ≤ ∑ j, (value z j : ℝ) * rowGap P N z.1 i j) := by
    let gap (j : J) (z : Pack J t) : ℤ := if i ∈ P j then value z j else
      if i ∈ N j then -((z.1:ℤ) * value z j) else 0
    have w (j : J) : Word (domain J t) (gap j) := by
      unfold gap
      by_cases hj : i ∈ P j
      · simpa [hj] using value_word j
      by_cases hk : i ∈ N j
      · simpa [hj,hk,domain] using (value_word j).shift.neg
      simpa [hj,hk] using (Word.empty (S:=domain J t))
    apply ((Word.sum univ w).test 1).change
    intro z
    have e : ((∑ j, gap j z:ℤ):ℝ) = ∑ j, (value z j:ℝ)*rowGap P N z.1 i j := by
      rw [Int.cast_sum]
      apply sum_congr rfl
      intro j _
      simp only [gap,rowGap]
      split_ifs <;> push_cast <;> ring
    rw [←e]
    exact and_congr Iff.rfl (by exact_mod_cast (Iff.rfl : (1 ≤ ∑ j, gap j z) ↔ _))
  apply ((domain J t).semi.both (Semi.all test)).change
  intro z
  change (valid z ∧ ∀ i, valid z ∧ _) ↔ _
  unfold succeeds
  exact ⟨fun ⟨v,h⟩ => ⟨v,fun i => (h i).2⟩,fun ⟨v,h⟩ => ⟨v,fun i => ⟨v,h i⟩⟩⟩

def pair (J : Type) [Fintype J] (t : ℕ) : Domain (Pack J t × Pack J t) where
  base z := z.1.1
  valid z := valid z.1 ∧ valid z.2 ∧ z.1.1=z.2.1
  add := by intro x y;simp
  pos z hz := by exact_mod_cast hz.1.1
  semi := by
    have l : Lin (fun z : Pack J t × Pack J t => (z.1.1:ℤ)) := by intro x y;simp
    have r : Lin (fun z : Pack J t × Pack J t => (z.2.1:ℤ)) := by intro x y;simp
    have e := ((l.minus r).lower 0).both ((r.minus l).lower 0)
    have g := (domain J t).semi
    apply ((g.pull (AddMonoidHom.fst _ _)).both ((g.pull (AddMonoidHom.snd _ _)).both e)).change
    intro z
    exact and_congr Iff.rfl (and_congr Iff.rfl (by omega))

theorem Word.move {S : Domain M} {T : Domain N} (p : N →+ M)
    (u : ∀ x, T.valid x → S.valid (p x)) (e : ∀ x, T.valid x → S.base (p x)=T.base x)
    {f : M → ℤ} (hf : Word S f) :
    ∃ g, Word T g ∧ ∀ x, T.valid x → f (p x) = g x := by
  induction hf with
  | empty => exact ⟨_,.empty,fun _ _ => rfl⟩
  | @push a b ha hb _ ih =>
    obtain ⟨C,hC⟩ := hb
    obtain ⟨g,hg,eq⟩ := ih
    have H : Lin (fun x => a (p x)) := by intro x y;simp only [map_add,ha _ _]
    exact ⟨_,.push H ⟨C,fun x h => by rw [←e x h]; exact hC _ (u x h)⟩ hg,
      fun x h => by dsimp;rw [eq x h,e x h]⟩

theorem optimal [Fintype I] (P N : J → Set I) : Semi (best (t:=t) P N) := by
  obtain ⟨f,hf,ef⟩ := Word.move (T:=pair J t) (AddMonoidHom.fst _ _)
    (fun z h => h.1) (fun z _ => rfl) (cost_word (J:=J) (t:=t))
  obtain ⟨g,hg,eg⟩ := Word.move (T:=pair J t) (AddMonoidHom.snd _ _)
    (fun z h => h.2.1) (fun z h => by change (z.2.1:ℤ) = z.1.1;exact_mod_cast h.2.2.symm) (cost_word (J:=J) (t:=t))
  have s := contest (t:=t) P N
  apply s.remove
  apply Semi.exists_right
  apply (((hf.diff hg).test 1).both (s.pull (AddMonoidHom.snd _ _))).change
  intro z
  change (((pair J t).valid z ∧ 1 ≤ f z-g z) ∧ succeeds P N z.2) ↔
    ((pair J t).valid z ∧ cost z.2 < cost z.1 ∧ succeeds P N z.2)
  by_cases hv : (pair J t).valid z
  · rw [←ef z hv,←eg z hv]
    simp only [hv, true_and,AddMonoidHom.fst_apply,AddMonoidHom.snd_apply]
    exact and_congr (by omega) Iff.rfl
  simp [hv]

end Graviterra.Capped.Digits

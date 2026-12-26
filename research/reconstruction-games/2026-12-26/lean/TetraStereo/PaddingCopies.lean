module
public import TetraStereo.GameUniform

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI).

SMALL §8. Split each equalizer weight among all copies of the action.
If only everywhere absorbing actions are repeated, the continuing pairs
of the two games are in bijection. -/
noncomputable section
namespace Graviterra.Absorption.Game
open scoped Classical
open Finset
variable {I J R C : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype C]
variable {G : Game I J} {α : ℝ}

def copies (G : Game I J) (f : R → I) (g : C → J) : Game R C where
  loop r c := G.loop (f r) (g c)
  reward r c := G.reward (f r) (g c)

omit [Fintype I] in
private theorem multiplicity_pos {f : R → I} (hf : Function.Surjective f) (i : I) :
    0 < ((univ.filter fun r => f r = i).card : ℝ) := by
  obtain ⟨r,hr⟩ := hf i
  exact_mod_cast card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩⟩

private def share (f : R → I) (x : I → ℝ) (r : R) : ℝ :=
  x (f r) / (univ.filter fun t => f t = f r).card

private theorem share_sum {f : R → I} (hf : Function.Surjective f) (x w : I → ℝ) :
    ∑ r, share f x r * w (f r) = ∑ i, x i * w i := by
  unfold share
  rw [← sum_fiberwise' univ f
    (fun i => x i / (univ.filter fun t => f t = i).card * w i)]
  apply sum_congr rfl
  intro i _
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ (multiplicity_pos hf i).ne']

/-- A surjection on either side may duplicate any actions while preserving
full-support equalizers. -/
theorem copy_equalizers (H : G.Equalizers α) {f : R → I} {g : C → J}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (G.copies f g).Equalizers α := by
  obtain ⟨x,y,hx,hy⟩ := H
  refine ⟨share f x,share g y,
    ⟨fun r => div_pos (hx.1 _) (multiplicity_pos hf _),?_,?_⟩,
    ⟨fun c => div_pos (hy.1 _) (multiplicity_pos hg _),?_,?_⟩⟩
  · intro c
    obtain ⟨i,hi⟩ := hx.2.1 (g c)
    obtain ⟨r,rfl⟩ := hf i
    exact ⟨r,hi⟩
  · intro c
    exact (share_sum hf x (fun i => G.gap α i (g c))).trans (hx.2.2 _)
  · intro r
    obtain ⟨j,hj⟩ := hy.2.1 (f r)
    obtain ⟨c,rfl⟩ := hg j
    exact ⟨c,hj⟩
  · intro r
    exact (share_sum hg y (G.gap α (f r))).trans (hy.2.2 _)

omit [Fintype I] [Fintype R] in
private theorem projection (e : I ↪ R) (i : I) :
    ∃ f : R → I, Function.LeftInverse f e ∧ ∀ r, f r ≠ i → e (f r) = r := by
  let f := Function.extend e id (fun _ => i)
  have hs : Function.LeftInverse f e := e.injective.extend_apply id (fun _ => i)
  refine ⟨f,hs,fun r h => ?_⟩
  by_cases he : ∃ a, e a = r
  · obtain ⟨a,rfl⟩ := he
    rw [hs a]
  · exact (h (Function.extend_apply' _ _ _ he)).elim

/-- At each target size, keep one copy of every original action.
All extra rows and columns duplicate the selected absorbing actions. -/
theorem pad_absorbing (H : G.Equalizers α) {i : I} {j : J}
    (hi : ∀ l, ¬G.loop i l) (hj : ∀ k, ¬G.loop k j)
    (hr : Fintype.card I ≤ Fintype.card R) (hc : Fintype.card J ≤ Fintype.card C) :
    ∃ (f : R → I) (g : C → J), Function.Surjective f ∧ Function.Surjective g ∧
      (G.copies f g).Equalizers α ∧
      Fintype.card (G.copies f g).continuations = Fintype.card G.continuations := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hr
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨f,hf,uf⟩ := projection a i
  obtain ⟨g,hg,ug⟩ := projection b j
  refine ⟨f,g,hf.surjective,hg.surjective,copy_equalizers H hf.surjective hg.surjective,?_⟩
  let p (z : (G.copies f g).continuations) : G.continuations :=
    ⟨(f z.val.1,g z.val.2),z.property⟩
  let q (z : G.continuations) : (G.copies f g).continuations :=
    ⟨(a z.val.1,b z.val.2),by
      change G.loop (f (a _)) (g (b _))
      rw [hf _,hg _]
      exact z.property⟩
  have left : Function.LeftInverse q p := by
    intro z
    have hz : G.loop (f z.val.1) (g z.val.2) := z.property
    exact Subtype.ext (Prod.ext (uf _ (fun e => hi _ (e ▸ hz))) (ug _ (fun e => hj _ (e ▸ hz))))
  have right : Function.LeftInverse p q := fun z =>
    Subtype.ext (Prod.ext (hf z.val.1) (hg z.val.2))
  exact Fintype.card_of_bijective ⟨left.injective,right.surjective⟩

end Graviterra.Absorption.Game

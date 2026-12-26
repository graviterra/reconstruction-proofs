module
public import TetraStereo.GameLimit
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sequences

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

namespace Game
variable {G : Game I J} {α : ℝ}

def restrict (G : Game I J) (p : I → Prop) (q : J → Prop) :
    Game (Subtype p) (Subtype q) where
  loop i j := G.loop i.val j.val
  reward i j := G.reward i.val j.val

def Core (G : Game I J) (α : ℝ) : Prop :=
  ∃ (p : I → Prop) (q : J → Prop), Nonempty (Subtype p) ∧ Nonempty (Subtype q) ∧
    (G.restrict p q).Equalizers α

theorem extract_pos (ha : 0 < α) (H : G.Limit α) : G.Core α := by
  obtain ⟨a,b,hit,hr,hc⟩ := positive_limit ha H
  let p (i : I) := 0 < a.p i
  let q (j : J) := 0 < b.p j ∧ ∃ i, p i ∧ ¬G.loop i j
  let : DecidablePred q := fun j => Classical.propDecidable (q j)
  have h₁ (j) : 0 ≤ b.p j * ∑ i, a.p i * G.gap α i j := by
    rcases (b.nonneg j).eq_or_lt with he|he
    · rw [← he,zero_mul]
    · exact mul_nonneg he.le (hr j he)
  have h₂ (i) : a.p i * ∑ j, b.p j * G.gap α i j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (a.nonneg _) (hc i)
  have eq : (∑ i, a.p i * ∑ j, b.p j * G.gap α i j) =
      ∑ j, b.p j * ∑ i, a.p i * G.gap α i j := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have zero₁ := (sum_nonpos (fun i _ => h₂ i)).antisymm
    (eq.symm ▸ sum_nonneg (s := univ) (fun j _ => h₁ j))
  have zero₂ := eq.symm.trans zero₁
  obtain ⟨i,hi⟩ := pos_mass a
  obtain ⟨j,hj,he⟩ := hit i hi
  refine ⟨p,q,⟨i,hi⟩,⟨j,hj,i,hi,he⟩,fun i => a.p i,fun j => b.p j,
    ⟨fun i => i.property,?_,?_⟩,⟨fun j => j.property.1,?_,?_⟩⟩
  · intro j
    obtain ⟨k,hk,hp⟩ := j.property.2
    exact ⟨⟨k,hk⟩,hp⟩
  · intro j
    have z := (sum_eq_zero_iff_of_nonneg (fun k _ => h₁ k)).mp zero₂ j.val (mem_univ _)
    have hh := (mul_eq_zero.mp z).resolve_left j.property.1.ne'
    refine Eq.trans ?_ hh
    refine @Fintype.sum_of_injective _ _ _ _ _ _ Subtype.val Subtype.val_injective _ _ ?_ (fun _ => ?_)
    case refine_2 => rfl
    intro k hk
    have he : a.p k = 0 := (a.nonneg k).eq_or_lt.resolve_right
      (fun hp => hk ⟨⟨k,hp⟩,rfl⟩) |>.symm
    rw [he,zero_mul]
  · intro k
    obtain ⟨l,hl,hs⟩ := hit k k.property
    exact ⟨⟨l,hl,k,k.property,hs⟩,hs⟩
  · intro k
    have z := (sum_eq_zero_iff_of_nonpos (fun i _ => h₂ i)).mp zero₁ k.val (mem_univ _)
    have hh := (mul_eq_zero.mp z).resolve_left (show 0 < a.p k from k.property).ne'
    refine Eq.trans ?_ hh
    refine @Fintype.sum_of_injective _ _ _ _ _ _ Subtype.val Subtype.val_injective _ _ ?_ (fun _ => ?_)
    case refine_2 => rfl
    intro l hl
    rcases (b.nonneg l).eq_or_lt with h|h
    · rw [← h,zero_mul]
    · have he : G.loop k l := by
        by_contra hn
        exact hl ⟨⟨l,h,k,k.property,hn⟩,rfl⟩
      simp [gap,he]

def reverse (G : Game I J) : Game J I where
  loop j i := G.loop i j
  reward j i := -G.reward i j

omit [Fintype I] [Fintype J] in
theorem rev (G : Game I J) (α : ℝ) (i : I) (j : J) :
    G.reverse.gap (-α) j i = -G.gap α i j := by
  simp [gap,reverse]
  split <;> ring

theorem extract (ha : α ≠ 0) (H : G.Limit α) : G.Core α := by
  rcases ha.lt_or_gt with hn|hp
  · have HH : G.reverse.Limit (-α) := by
      obtain ⟨δ,v,x,y,hδ,hd,hv,hs⟩ := H
      refine ⟨δ,fun n => -v n,y,x,hδ,hd,hv.neg,fun n => ⟨fun i => ?_,fun j => ?_⟩⟩
      · simpa only [mul_neg,rev,sum_neg_distrib,neg_le_neg_iff] using (hs n).col i
      · simpa only [mul_neg,rev,sum_neg_distrib,neg_le_neg_iff] using (hs n).row j
    obtain ⟨q,p,hq,hp,x,y,hx,hy⟩ := extract_pos (neg_pos.mpr hn) HH
    refine ⟨p,q,hp,hq,y,x,⟨hy.1,hy.2.1,fun j => ?_⟩,⟨hx.1,hx.2.1,fun i => ?_⟩⟩
    · have u := hy.2.2 j
      change (∑ i, y i * G.reverse.gap (-α) j i) = 0 at u
      simp only [rev,mul_neg,sum_neg_distrib,neg_eq_zero] at u
      exact u
    · have u := hx.2.2 i
      change (∑ j, x j * G.reverse.gap (-α) j i) = 0 at u
      simp only [rev,mul_neg,sum_neg_distrib,neg_eq_zero] at u
      exact u
  · exact extract_pos hp H

end Game
end Graviterra.Absorption


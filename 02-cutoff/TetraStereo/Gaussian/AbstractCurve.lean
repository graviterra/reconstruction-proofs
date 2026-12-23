module
public import TetraStereo.Gaussian.AbstractRank

/-!
# Graviterra · The degree law from prefix and extension inequalities

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The active lines at length q come from layers n ≤ q−1. Adding a shifted
copy of a test extends its gain line to the right. Deleting the last
entry compares the two layers meeting at an integer. Neither construction
uses an ultrafilter, a special field action, or a distinguished shear.
-/

@[expose] public section
noncomputable section
namespace Graviterra.General

open Set MeasureTheory

/-- One complete observed layer for each test length. The projection and
extension clauses concern only the ranks of tests, their trajectories
and their final kernels. -/
structure Ladder where
  L : ℕ → Layer
  trim : ∀ n (p : (L (n+1)).X), ∃ q : (L n).X,
    (L n).mass q ≤ (L (n+1)).mass p - (L (n+1)).last p ∧
    (L (n+1)).hits p ≤ (L n).hits q
  extend : ∀ n (p : (L n).X), ∃ q : (L (n+1)).X,
    (L (n+1)).mass q - (L (n+1)).last q ≤ (L n).mass p ∧
    (L (n+1)).last q ≤ (L n).last p ∧
    (L n).hits p ≤ (L (n+1)).hits q

namespace Ladder

variable (D : Ladder)

def values (x : ℝ) := insert 0 {a : ℝ | ∃ n : ℕ, (n:ℝ)+1 ≤ x ∧ ∃ p,
  (D.L n).gain n x p = a}

def curve (x : ℝ) := sSup (D.values x)

lemma flat {x : ℝ} (hx : x ≤ 1) : D.curve x = 0 := by
  have h : IsGreatest (D.values x) 0 := by
    refine ⟨mem_insert _ _,?_⟩
    rintro a (rfl|⟨n,hn,p,rfl⟩)
    · exact le_rfl
    have t : (n:ℝ) = 0 := by linarith only [hn,hx,Nat.cast_nonneg (α := ℝ) n]
    have e : x = 1 := by linarith only [t,hn,hx]
    rw [Layer.gain,t,e]
    linarith only [(D.L n).budget p]
  exact h.csSup_eq

lemma advance {n : ℕ} {x : ℝ} (hx : (n:ℝ)+2 ≤ x) (p : (D.L n).X) :
    ∃ q : (D.L (n+1)).X, (D.L n).gain n x p ≤ (D.L (n+1)).gain (n+1) x q := by
  obtain ⟨q,hm,hl,ht⟩ := D.extend n p
  refine ⟨q,?_⟩
  rw [Layer.gain,Layer.gain,Nat.cast_succ]
  have h0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith only [hm,mul_le_mul_of_nonneg_left ht h0,
    mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr hx)]

lemma promote {m n : ℕ} {x : ℝ} (h : m ≤ n) (hx : (n:ℝ)+1 ≤ x) (p : (D.L m).X) :
    ∃ q : (D.L n).X, (D.L m).gain m x p ≤ (D.L n).gain n x q := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨p,le_rfl⟩
  | succ k _ ih =>
    rw [Nat.cast_succ] at hx
    obtain ⟨q,hq⟩ := ih (by linarith)
    obtain ⟨v,hv⟩ := D.advance (x := x) (by linarith) q
    exact ⟨v,hq.trans hv⟩

lemma at_boundary {n : ℕ} (p : (D.L (n+1)).X) :
    ∃ q : (D.L n).X, (D.L (n+1)).gain (n+1) (n+2) p ≤ (D.L n).gain n (n+2) q := by
  obtain ⟨q,hm,ht⟩ := D.trim n p
  refine ⟨q,?_⟩
  rw [Layer.gain,Layer.gain,Nat.cast_succ]
  linarith only [hm,mul_le_mul_of_nonneg_left ht (show 0 ≤ (n:ℝ)+2 by positivity)]

/-- The supremum at every length is attained by a greatest observed test. -/
theorem optimum {n : ℕ} {x : ℝ} (hl : (n:ℝ)+1 ≤ x) (hr : x ≤ (n:ℝ)+2) :
    ∃ p : (D.L n).X, (D.L n).gain n x p = D.curve x ∧
      IsGreatest (D.values x) (D.curve x) ∧
      ∀ q, D.curve x ≤ (D.L n).gain n x q → q ≤ p := by
  have hx : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨p,best,large⟩ := (D.L n).greatest_gain n hx hr
  have winner : IsGreatest (D.values x) ((D.L n).gain n x p) := by
    refine ⟨Or.inr ⟨n,hl,p,rfl⟩,?_⟩
    rintro a (rfl|⟨m,hm,q,rfl⟩)
    · exact ((D.L n).bottom n x).symm.trans_le (best ⊥)
    rcases le_or_gt m n with h|h
    · obtain ⟨q',le⟩ := D.promote h hl q
      exact le.trans (best _)
    have h' : (n:ℝ)+1 ≤ m := by exact_mod_cast h
    have e : (m:ℝ) = (n:ℝ)+1 := by linarith only [hm,hr,h']
    have me : m = n+1 := by exact_mod_cast e
    have xe : x = (n:ℝ)+2 := by linarith only [hm,hr,h']
    subst m x
    obtain ⟨q',le⟩ := D.at_boundary q
    exact le.trans (best _)
  have eq : D.curve x = (D.L n).gain n x p := winner.csSup_eq
  exact ⟨p,eq.symm,eq.symm ▸ winner,fun q h => large q (eq.symm.trans_le h)⟩

lemma length {x : ℝ} (hx : 1 ≤ x) : ∃ n : ℕ, (n:ℝ)+1 ≤ x ∧ x ≤ (n:ℝ)+2 := by
  exact ⟨⌊x-1⌋₊, by linarith only [Nat.floor_le (sub_nonneg.mpr hx)],
    by linarith only [Nat.lt_floor_add_one (x-1)]⟩

lemma nonnegative (x : ℝ) : 0 ≤ D.curve x := by
  rcases le_total x 1 with h|h
  · exact (D.flat h).symm.le
  obtain ⟨_,l,r⟩ := length h
  obtain ⟨_,_,win,_⟩ := D.optimum l r
  exact win.2 (mem_insert _ _)

lemma upper {n : ℕ} {x : ℝ} (h : (n:ℝ)+1 ≤ x) (p : (D.L n).X) :
    (D.L n).gain n x p ≤ D.curve x := by
  have le : 1 ≤ x := by linarith only [h,Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨_,l,r⟩ := length le
  obtain ⟨_,_,win,_⟩ := D.optimum l r
  exact win.2 (Or.inr ⟨n,h,p,rfl⟩)

#print axioms optimum
end Ladder
end Graviterra.General
end

module
public import TetraStereo.GameWords
public import TetraStereo.CountWords
public import TetraStereo.PencilSpec
public import Mathlib.Data.Nat.Prime.Infinite

/-! # Graviterra · Choosing clone counts jointly with the order of the alphabet

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
namespace Graviterra.Absorption
open scoped Classical

/-- The common scaling parameter is exactly the order whenever the
denominator divides it. This version also works for nonprime orders. -/
theorem denominator_words {I : Type} [Fintype I] (D Q : Matrix I I ℚ)
    (h : ∀ i j, 0 < D i j ∧ D i j < Q i j ∧ Q i j < 1) :
    ∃ d B : ℕ, 0 < d ∧ ∀ (p : ℕ) [NeZero p], B ≤ p →
      ∃ P N : I → I → Finset (ZMod p),
        (∀ i j, ((P i j).card:ℝ) = ((p/d*d : ℕ):ℝ) * (D i j:ℝ) ∧
          ((N i j).card:ℝ) = ((p/d*d : ℕ):ℝ) * ((Q i j:ℝ)-D i j) ∧
          Disjoint (P i j) (N i j)) ∧
        ∀ i j i' j' (s : ZMod p), (i,j) ≠ (i',j') ∨ s ≠ 0 →
          ∃ u, u ∈ P i j ∧ u+s ∈ N i' j' := by
  obtain ⟨d,_,A,C,hd,_,ha⟩ :=
    integer_blocks D Q (fun i j => ⟨(h i j).1,(h i j).2.1⟩)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨b,hb⟩ := separated_words (I × I) (γ := 1 / (2*(d:ℝ))) (by positivity)
  refine ⟨d,b+2*d,hd,?_⟩
  intro p _ hp
  have hm := Nat.mod_lt p hd
  have hm' := Nat.div_add_mod' p d
  have hsmall : p ≤ 2*(p/d*d) := by omega
  have hscale : (1 / (2*(d:ℝ))) * p ≤ (↑(p/d):ℝ) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    have : (p:ℝ) ≤ 2*((↑(p/d):ℝ)*d) := by exact_mod_cast hsmall
    linarith
  let W (z : I × I) := p/d * A z.1 z.2
  let L (z : I × I) := p/d * (C z.1 z.2 - A z.1 z.2)
  have bound (z : I × I) :
      1 / (2*(d:ℝ)) * p ≤ W z ∧ 1 / (2*(d:ℝ)) * p ≤ L z ∧ W z + L z ≤ p := by
    obtain ⟨hw,hw',_,_,eq⟩ := ha z.1 z.2
    have hc : C z.1 z.2 ≤ d := by
      have hh : (Q z.1 z.2:ℝ) ≤ 1 := by exact_mod_cast (h z.1 z.2).2.2.le
      have hle : (C z.1 z.2:ℝ) ≤ d := eq.le.trans (mul_le_of_le_one_right hd'.le hh)
      exact_mod_cast hle
    refine ⟨hscale.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hw)),
      hscale.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by omega))),?_⟩
    unfold W L
    rw [← Nat.mul_add,Nat.add_sub_of_le hw'.le]
    exact (Nat.mul_le_mul_left _ hc).trans (Nat.div_mul_le_self p d)
  obtain ⟨P,N,hpn,sep⟩ := hb p (by omega) W L bound
  refine ⟨fun i j => P (i,j),fun i j => N (i,j),?_,fun i j i' j' => sep (i,j) (i',j')⟩
  intro i j
  obtain ⟨hc1,hc2,hdj⟩ := hpn (i,j)
  obtain ⟨_,hlt,_,h₁,h₂⟩ := ha i j
  refine ⟨?_,?_,hdj⟩
  · rw [hc1]
    change (↑(p/d * A i j) : ℝ) = _
    rw [Nat.cast_mul,Nat.cast_mul,h₁,mul_assoc]
  · rw [hc2]
    change (↑(p/d * (C i j - A i j)) : ℝ) = _
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hlt.le,h₁,h₂,← mul_sub,mul_assoc]

/-- Prime clone order for the game theorem. The loss of density in clearing
denominators is uniformly small at every sufficiently large order. -/
theorem prime_words {n : ℕ} {α ε μ : ℝ} {x y : Fin n → ℝ}
    {D Q : Matrix (Fin n) (Fin n) ℚ}
    (h : Pencil.Coarse α (ε/4) μ D Q x y) (he : 0 < ε) (he' : ε < 1)
    (hm : 1 - ε/4 < μ) (hm' : μ < 1) (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (t : ℕ), B < p ∧ 0 < t ∧
      ∃ (P N : Fin n → Fin n → Finset (ZMod p)),
        (∀ i j, ((P i j).card:ℝ) = t*(D i j:ℝ) ∧
          ((N i j).card:ℝ) = t*((Q i j:ℝ) - D i j) ∧
          Disjoint (P i j) (N i j) ∧ (1-ε)*p < t*(Q i j:ℝ)) ∧
        ∀ i j i' j' (s : ZMod p), (i,j) ≠ (i',j') ∨ s ≠ 0 →
          ∃ u, u ∈ P i j ∧ u+s ∈ N i' j' := by
  obtain ⟨d,b,hd,H⟩ := denominator_words D Q h.entries
  obtain ⟨a,ha⟩ := exists_nat_gt (2*(d:ℝ)/ε)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (a+b+B+d+1)
  let fp : Fact p.Prime := ⟨hpr⟩
  obtain ⟨P,N,hpn,sep⟩ := H p (by omega)
  let t := p/d*d
  have hm₁ := Nat.mod_lt p hd
  have hm₂ := Nat.div_add_mod' p d
  have ht : p < t+d := by unfold t; omega
  have htp : t ≤ p := Nat.div_mul_le_self _ _
  have ht₀ : 0 < t := by omega
  refine ⟨p,fp,t,by omega,ht₀,P,N,?_,sep⟩
  intro i j
  obtain ⟨hc,hc',hdj⟩ := hpn i j
  refine ⟨hc,hc',hdj,?_⟩
  have had : 2*(d:ℝ) < p*ε :=
    ((div_lt_iff₀ he).mp ha).trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega)) he.le)
  have ht' : (p:ℝ) < (t:ℝ)+d := by exact_mod_cast ht
  have hq : 1-ε/2 < (Q i j:ℝ) := by linarith [(abs_lt.mp (h.qclose i j)).1]
  have hpos : 0 < 1-ε/2 := by linarith
  have h₁ : (1-ε/2)*p < (t:ℝ) := by linarith
  have h₂ := mul_lt_mul_of_pos_right h₁ hpos
  have h₃ := mul_lt_mul_of_pos_left hq (show 0 < (t:ℝ) by exact_mod_cast ht₀)
  have h₄ := mul_nonneg (sq_nonneg ε) (show 0 ≤ (p:ℝ) by positivity)
  linarith

end Graviterra.Absorption

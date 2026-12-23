module
public import TetraStereo.Proof

/-!
# Graviterra · Supported activation charges and singleton cliques
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

In the activation lemma we index distinct positions by copies of the
individual probe types. Erasing charges away from edges can only decrease
the row sums, while the two charges on each tested edge stay fixed.
-/
public section
namespace Replication.GraphMargin
open Finset
open scoped Classical
universe u v

/-- Lemma 6, with the row budgets computed in the original word. The rank
orients each positive edge from its lower to its higher endpoint. -/
theorem activation_supported {I J : Type*} [Fintype I] [Fintype J]
    (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ (d : I → I → ℕ) (r : I → ℕ),
      let X (i : I) := 1 + ∑ j, d i j
      (∀ i j, G.q i j = 0 → d i j = 0) ∧
      (∀ i, X i ≤ hits g w i) ∧
      (∀ i j, 0 < G.q i j → r i ≠ r j) ∧
      ∀ i j, 0 < G.q i j → r i < r j →
        X i ≤ d i j + d j i ∧ G.q i j * (X i - d i j) ≤ d i j + d j i := by
  obtain ⟨leg,win,_⟩ := positions G g hg w hw
  obtain ⟨c,_,budget,edge⟩ :=
    activation_rows G.q G.diag G.symm _ leg.single win (prefix_block G _ leg)
  have total (i : I) :
      (univ.filter fun a : Σ j, Fin (w j) => 0 < g i a.1).card = hits g w i := by
    rw [card_eq_sum_ones,sum_filter,Fintype.sum_sigma,hits]
    apply sum_congr rfl
    intro j _
    by_cases h : 0 < g i j <;> simp [h]
  let d := fun i j => if 0 < G.q i j then c i j else 0
  have small (i : I) : 1 + (∑ j, d i j) ≤ 1 + ∑ j, c i j := by
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro j _
    unfold d
    split <;> omega
  have keep (i j : I) (p : 0 < G.q i j) (h : SplitFlow.Can G c i j) :
      SplitFlow.Can G d i j := by
    have rev : 0 < G.q j i := by rwa [G.symm]
    have a : d i j = c i j := ite_eq_left p
    have b : d j i = c j i := ite_eq_left rev
    unfold SplitFlow.Can
    rw [a,b]
    exact ⟨(small i).trans h.1,(Nat.mul_le_mul_left _ (small i)).trans h.2⟩
  obtain ⟨R,orient⟩ := SplitFlow.direct G d (by
    intro i j p
    rcases edge i j p with h | h
    · exact Or.inl (keep i j p h)
    apply Or.inr
    apply keep j i (by rwa [G.symm])
    unfold SplitFlow.Can
    rw [G.symm j i]
    exact h)
  obtain ⟨r,rank⟩ := SplitFlow.rank orient
  refine ⟨d,r,fun i j h => by simp [d,h],
    fun i => (small i).trans ((budget i).trans_eq (total i)),?_,?_⟩
  · intro i j p
    rcases orient.2 i j p with f|f
    · exact (rank i j f).ne
    exact (rank j i f).ne'
  intro i j p lt
  have arrow := (orient.2 i j p).resolve_right (fun h => lt.not_ge (rank j i h).le)
  obtain ⟨first,second⟩ := (orient.1 i j arrow).2.1
  refine ⟨first,?_⟩
  dsimp only
  rw [Nat.mul_sub]
  rw [Nat.add_mul,Nat.one_mul] at second
  omega

/-- The one-vertex case of Theorem 11 has no edge to designate as heavy.
The single increasing path and the unrestricted strict delay both cost one. -/
theorem singleton_delay {I : Type u} [Fintype I] (G : Graph I)
    (singleton : Fintype.card I = 1) (q : ℕ) :
    ∃ f : I → ℕ, Cheapest G f ∧ (∑ i, paths G f i) = 1 ∧
      (∑ i, paths G f i) = (∑ k ∈ range (Fintype.card I), (q+1)^k) ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
        (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → (∑ i, paths G f i) ≤ ∑ j, w j := by
  obtain ⟨a,eq⟩ := Fintype.card_eq_one_iff.mp singleton
  have same (i j : I) : i = j := (eq i).trans (eq j).symm
  obtain ⟨f,hf⟩ := exists_cheapest G
  have one (i : I) : paths G f i = 1 := by
    rw [paths]
    apply Nat.add_eq_left.mpr
    apply sum_eq_zero
    intro j _
    simp [same j i]
  have cost : (∑ i, paths G f i) = 1 := by simp [one,singleton]
  refine ⟨f,hf,cost,by simp [cost,singleton],legal_gains (order_form G f hf.1),
    unit_totals G f,?_⟩
  intro J _ g hg w hw
  have lower := delay_dense G 1 Nat.one_pos
    (fun i j ne => (ne (same i j)).elim) g hg w hw
  rw [singleton,sum_range_one,pow_zero] at lower
  omega

#print axioms activation_supported
#print axioms singleton_delay
end Replication.GraphMargin

module
public import TetraStereo.Pivot
public import TetraStereo.Transfer
public import TetraStereo.Normalize
@[expose] public section
/-! Graviterra · Simple tops through budget 29 in a signed edge lattice.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
namespace Graviterra.Pivot
open Height Join EdgeIndex Matrix
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {L : AddSubgroup Point} {P H C : Finset Point} {q : Point}
    {g : Point → Point →ₗ[ℝ] ℝ} {A : Edge}

theorem index_one (r : Geometry L P H C q g)
    (w : Fin 4 → ℕ) (pos : ∀ i, 0 < w i)
    (integral : ∀ x ∈ L, ∃ z : ℤ, ∑ i, (w i:ℝ)*x i = z)
    (prices : ∀ x ∈ C, ∑ i, (w i:ℝ)*x i ≤ 29)
    (hi : P.card ≤ 6) : P.card = 1 := by
  have nonzero : 0 < P.card :=
    Finset.card_pos.mpr ⟨0,(r.all _).mpr ⟨L.zero_mem, fun i => by simp⟩⟩
  by_contra ne
  have lo : 2 ≤ P.card := by omega
  obtain ⟨σ,a,b,ha,ab,ord,⟨k,hk,eq⟩,qb,rows⟩ :=
    SmallIndex.canonical (cyclic_frame r) lo hi q (r.lattice _ (top_vertex _ _)) (top_large r)
  have hp : 0 < P.card := nonzero
  have el := LiftPrice.eligible (σ:=σ) (a:=cv a) (b:=cv b) r hp ab qb rows w pos integral prices
  have pr := LiftPrice.prim (σ:=σ) (a:=cv a) (b:=cv b) r hp ab qb rows
  obtain ⟨_,_,_,_,_,rg,ch⟩ := chart_of (σ:=σ) (b:=b) r lo ha qb rows
  obtain ⟨f,hf⟩ := Transfer.contacts rg ch rfl
  exact weighted_exclusion _ lo hi a ha k hk b ab eq ord el pr f hf

def charge (A : Edge) (j : Fin 4) := (∑ i, A i j).toNat
theorem total (pos : ∀ j, 0 < ∑ i, A i j) (x : Point) :
    (∑ j, (charge A j:ℝ)*x j) = ∑ i, (edge A *ᵥ x) i := by
  simp only [Matrix.mulVec,dotProduct,edge,Matrix.map_apply,Int.coe_castRingHom]
  rw [Finset.sum_comm (f:= fun i j => (A i j:ℝ) * x j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,charge,← Int.cast_natCast,Int.toNat_of_nonneg (pos j).le,Int.cast_sum]

theorem edge_gap (r : Geometry (pregrid A) P H C q g)
    (reg : A.det ≠ 0) (pos : ∀ j, 0 < ∑ i, A i j)
    (budget : ∀ x ∈ C, ∑ i, (edge A *ᵥ x) i ≤ 29) :
    A.det.natAbs = 1 ∨ (7 ≤ A.det.natAbs ∧ A.det.natAbs ≤ 1806) := by
  have pp (j) : 0 < charge A j := by
    unfold charge
    have h := pos j
    omega
  have pay (x) (hx : x ∈ C) : ∑ i, (charge A i:ℝ)*x i ≤ 29 := by
    rw [total pos]
    exact budget x hx
  have whole : ∀ x ∈ pregrid A, ∃ z : ℤ, ∑ i, (charge A i:ℝ)*x i = z := by
    intro x hx
    obtain ⟨u,hu⟩ := (pregrid_iff A x).mp hx
    refine ⟨∑ i, u i, ?_⟩
    rw [total pos,← hu,Int.cast_sum]
    rfl
  have cost : Affordable C (fun i => (charge A i:ℝ)) 29 := by
    refine ⟨fun i => by change (1 : ℝ) ≤ (charge A i : ℝ); exact_mod_cast (show 1 ≤ charge A i from pp i), ?_⟩
    simpa only [Nat.cast_ofNat] using pay
  obtain ⟨card,cap,_⟩ := EdgeIndex.index_bound r reg cost (by decide)
  by_cases small : P.card ≤ 6
  · exact Or.inl (card.symm.trans (index_one r _ pp whole pay small))
  exact Or.inr ⟨by omega,cap⟩

#print axioms index_one
#print axioms edge_gap
end Graviterra.Pivot

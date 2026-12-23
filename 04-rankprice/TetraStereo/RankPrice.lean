module
public import TetraStereo.Affine
public import TetraStereo.Physical

@[expose] public section

/-!
# Graviterra · The affine first-layer extremum at even budgets
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.RankPrice
open Finset Replication.FiniteBudget Graviterra.Uniform
open Rigidity (Team Counts physical contact first sharp)
open scoped Classical

def entrants (d N : ℕ) : Set ℕ :=
  {m | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = m ∧ Premise N g ∧
    (wins g (N+1)).Nonempty ∧ d-2 ≤ affineRank (wins g (N+1))}

theorem upper_bound (d N : ℕ) (hd : 2 ≤ d) (m : ℕ) (h : m ∈ entrants d N) :
    m ≤ 2^d-d := by
  obtain ⟨I,D,_,_,g,rfl,rfl,p,ne,high⟩ := h
  have rank := (affine_penalty g p ne).2
  omega

variable {k : ℕ}

def reward (c : Option (Team k) → Option (Fin k) → ℕ) (a : Option (Team k)) (x : Counts k) :=
  ∑ i, (c a i : ℤ)*x i

def gain (c : Option (Team k) → Option (Fin k) → ℕ) (i : Team k) (j : Option (Fin k)) :=
  (c none j : ℝ) - c (some i) j

def located (w : Option (Fin k) → ℕ) : Counts k := fun j => w j

lemma located_cost (w : Option (Fin k) → ℕ) :
    ∑ j, located w j = (cost w : ℤ) := by simp [located,cost]

lemma as_nat (x : Counts k) (hx : ∀ i, 0 ≤ x i) :
    ∃ w, located w = x ∧ (cost w : ℤ) = ∑ i, x i := by
  let w := fun i => (x i).toNat
  have e : located w = x := funext fun i => Int.toNat_of_nonneg (hx i)
  exact ⟨w,e,by rw [← located_cost,e]⟩

lemma comparison (c : Option (Team k) → Option (Fin k) → ℕ) (a : Team k) (w) :
    (0 < total (gain c a) w ↔ reward c (some a) (located w) < reward c none (located w)) ∧
    (total (gain c a) w < 0 ↔ reward c none (located w) < reward c (some a) (located w)) := by
  have eq : total (gain c a) w =
      ((reward c none (located w) - reward c (some a) (located w) : ℤ) : ℝ) := by
    simp only [total,gain,reward,located,mul_sub,sum_sub_distrib,Int.cast_sub,Int.cast_sum,
      Int.cast_mul,Int.cast_natCast,mul_comm]
  simp [eq,sub_pos,sub_neg]

lemma lift_rank {I D : Type} [Fintype D] {N : ℕ} {g : I → D → ℝ}
    (b : Fin k → D → ℝ) (indep : LinearIndependent ℝ b)
    (win : ∀ i, ∃ w ∈ wins g N, vec w = b i) :
    k ≤ wordRank (wins g N) := by
  have sub : Set.range b ⊆ Set.range (fun w : ↥(wins g N) => vec w.val) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨w,hw,e⟩ := win i
    exact ⟨⟨w,hw⟩,e⟩
  have le := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) sub)
  rw [finrank_span_eq_card indep,Fintype.card_fin] at le
  exact le

theorem attained (k B : ℕ) (pos : 0 < k) (big : k ≤ B) :
    2^(k+1)-(k+1) ∈ entrants (k+1) (2*B) := by
  obtain ⟨count,indep,firsts,c,score⟩ := sharp (k := k) B pos (by omega)
  change (∀ a, (∀ i, 0 ≤ physical (B:ℤ) (contact a) i) ∧
      0 < ∑ i, physical (B:ℤ) (contact a) i ∧
      ∑ i, physical (B:ℤ) (contact a) i ≤ 2*(B:ℤ) ∧
      reward c none (physical (B:ℤ) (contact a)) < reward c (some a) (physical (B:ℤ) (contact a)) ∧
      ∀ b, b ≠ a → reward c (some b) (physical (B:ℤ) (contact a)) <
        reward c none (physical (B:ℤ) (contact a))) ∧
    ∀ p, (∀ i, 0 ≤ p i) → (∑ i, p i) ≤ 2*(B:ℤ)+1 →
      ((∀ a, reward c (some a) p < reward c none p) ↔ ∃ i, p = physical (B:ℤ) (first i)) at score
  have premise : Premise (2*B) (gain c) := by
    constructor
    · intro w
      by_contra! all
      have le := w.property.2
      have size := located_cost w.val
      have ok := score.2 (located w.val) (fun i => Int.natCast_nonneg _) (by omega)
      obtain ⟨i,eq⟩ := ok.mp fun a => (comparison c a w.val).1.mp (all a)
      rw [eq,(firsts i).2] at size
      omega
    intro a
    obtain ⟨hp,lo,hi,_,prev⟩ := score.1 a
    obtain ⟨w,hw,size⟩ := as_nat _ hp
    refine ⟨⟨w,by omega,by omega⟩,fun b hb => (comparison c b w).1.mpr ?_⟩
    rw [hw]
    exact prev b hb
  let b : Fin k → Option (Fin k) → ℝ := fun j i => physical B (first j) i
  have win : ∀ i, ∃ w ∈ wins (gain c) (2*B+1), vec w = b i := by
    intro i
    obtain ⟨hp,hc⟩ := firsts i
    obtain ⟨w,hw,size⟩ := as_nat _ hp
    refine ⟨⟨w,by omega,by omega⟩,mem_wins.mpr ?_,?_⟩
    · intro a
      apply div_pos _ (pos_cost _)
      apply (comparison c a w).1.mpr
      rw [hw]
      exact (score.2 _ hp hc.le).mpr ⟨i,rfl⟩ a
    funext j
    have eq : (w j : ℤ) = physical B (first i) j := congrFun hw j
    change (w j : ℝ) = (physical B (first i) j : ℝ)
    exact_mod_cast eq
  have ne : (wins (gain c) (2*B+1)).Nonempty := by
    obtain ⟨w,hw,_⟩ := win ⟨0,pos⟩
    exact ⟨w,hw⟩
  have r := lift_rank b indep win
  have eq := (affine_penalty _ premise ne).1
  exact ⟨_,_,inferInstance,inferInstance,gain c,by simp,count,premise,ne,by omega⟩

theorem affine_optimum (d N : ℕ) (dim : 2 ≤ d) (even : Even N) (time : 2*(d-1) ≤ N) :
    IsGreatest (entrants d N) (2^d-d) := by
  obtain ⟨B,hB⟩ := even
  have hm := attained (d-1) B (by omega) (by omega)
  rw [show d-1+1 = d by omega,show 2*B = N by omega] at hm
  exact ⟨hm,fun _ h => upper_bound d N dim _ h⟩

theorem six_probe_affine : IsGreatest (entrants 6 10) 58 := by
  exact affine_optimum 6 10 (by decide) (by decide) (by decide)

end Graviterra.RankPrice
end

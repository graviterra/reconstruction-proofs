module

public import TetraStereo.OnceRoom

/-!
# Graviterra · Independent prices and demands for tests bounded by the given word

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The extended word defines the supply of each probe. Restricting any old–old pair test
to the old probes respects their original supply. For a pair incident to the new apex,
a unit upper bound on the scores suffices even without a supply bound.
-/

@[expose] public section
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*}

namespace LimitedTable
variable [Fintype J]

private def table (g : I → J → ℝ) (a : I → ℕ) (b : J → ℕ) :
    Option I → Option J → ℝ
  | none, none => 1
  | none, some j => -(b j : ℝ)
  | some i, none => -(a i : ℝ)
  | some i, some j => g i j

private def word (w : J → ℕ) (n : ℕ) : Option J → ℕ
  | none => n
  | some j => w j

variable (g : I → J → ℝ) (a : I → ℕ) (b : J → ℕ)

private lemma fresh (v : Option J → ℕ) :
    (∑ j, table g a b none j * (v j : ℝ)) =
      (v none : ℝ) - ((∑ j, b j * v (some j) : ℕ) : ℝ) := by
  simp [Fintype.sum_option,table,neg_mul,sum_neg_distrib,sub_eq_add_neg]

private lemma old (v : Option J → ℕ) (i : I) :
    (∑ j, table g a b (some i) j * (v j : ℝ)) =
      (∑ j, g i j * (v (some j) : ℝ)) - ((a i * v none : ℕ) : ℝ) := by
  simp [Fintype.sum_option,table,neg_mul,sub_eq_add_neg,add_comm]

private lemma incident (capBound : ∀ i j, g i j ≤ 1) (i : I) (q : ℕ)
    (charge : q ≤ a i ∨ ∀ j, 0 < g i j → q ≤ b j)
    (v : Option J → ℕ) (short : (∑ j, v j) ≤ q + 1) :
    (∑ j, table g a b none j * (v j : ℝ)) ≤ 0 ∨
      (∑ j, table g a b (some i) j * (v j : ℝ)) ≤ 0 := by
  rw [fresh,old]
  rw [Fintype.sum_option] at short
  by_contra! wins
  have net : (a i * v none : ℕ) < ∑ j, v (some j) := by
    have cap : (∑ j, g i j * (v (some j) : ℝ)) ≤ ∑ j : J, (v (some j) : ℝ) :=
      sum_le_sum fun j _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (capBound i j)
    exact_mod_cast (sub_pos.mp wins.2).trans_le cap
  have paid : (∑ j, b j * v (some j)) < v none := by
    exact_mod_cast sub_pos.mp wins.1
  rcases charge with h | h
  · have := Nat.le_mul_of_pos_right (a i) (show 0 < v none by omega)
    omega
  obtain ⟨j,gj,wj⟩ : ∃ j, 0 < g i j ∧ 0 < v (some j) := by
    by_contra! no
    have nonpos : (∑ j, g i j * (v (some j) : ℝ)) ≤ 0 := by
      apply sum_nonpos
      intro j _
      rcases le_or_gt (g i j) 0 with u|u
      · exact mul_nonpos_of_nonpos_of_nonneg u (Nat.cast_nonneg _)
      · simp [Nat.eq_zero_of_le_zero (no j u)]
    exact (sub_pos.mp wins.2).not_ge (nonpos.trans (Nat.cast_nonneg _))
  have cost := (h j gj).trans (Nat.le_mul_of_pos_right (b j) wj)
  have le := single_le_sum (s := univ) (f := fun j => b j * v (some j))
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  have : q < v none := lt_of_le_of_lt (cost.trans le) paid
  omega

private lemma legal {G : Graph I} {w : J → ℕ} (hg : Limited G g w) (n : ℕ) (r : I → ℕ)
    (charge : ∀ i, r i ≤ a i ∨ ∀ j, 0 < g i j → r i ≤ b j) :
    Limited (apex G r) (table g a b) (word w n) := by
  constructor
  · rintro (_|i) (_|j)
    · exact le_rfl
    · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans zero_le_one
    · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans zero_le_one
    · exact hg.cap i j
  · rintro (_|i) (_|k) (_|j) <;> simp [table]
    exact hg.single i k j
  · rintro (_|i) (_|k) ne v short sub
    · exact (ne rfl).elim
    · exact incident g a b hg.cap k _ (charge k) v short
    · exact (incident g a b hg.cap i _ (charge i) v short).symm
    rw [old,old]
    rw [Fintype.sum_option] at short
    have h := hg.block i k (fun e => ne (congrArg some e)) (fun j => v (some j))
      (le_trans (Nat.le_add_left _ _) short) (fun j => sub (some j))
    exact h.imp (fun t => (sub_le_self _ (Nat.cast_nonneg _)).trans t)
      (fun t => (sub_le_self _ (Nat.cast_nonneg _)).trans t)

end LimitedTable
open LimitedTable

/-- The sink pays exactly the indicated sum of weighted old hits. -/
theorem limited_sink_table [Fintype I] [Fintype J] (G : Graph I) (r : I → ℕ) (g : I → J → ℝ)
    (w : J → ℕ) (hg : Limited G g w)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Limited (apex G r) u v ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
      (∑ j, v j) = 1 + ∑ j, w j + ∑ i, r i * hits g w i := by
  let b := fun j => ∑ i, if 0 < g i j then r i else 0
  let n := ∑ j, b j * w j
  refine ⟨table g 0 b,word w (1+n),legal g 0 b hg (1+n) r ?_,?_,?_⟩
  · intro i
    right
    intro j pos
    have le := single_le_sum (s := univ) (f := fun i => if 0 < g i j then r i else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa [b,pos] using le
  · rintro (_|i)
    · rw [fresh,sub_pos]
      change (n : ℝ) < ((1+n : ℕ) : ℝ)
      exact_mod_cast (show n < 1+n by omega)
    · simpa [table,word] using hw i
  · have eq : n = ∑ i, r i * hits g w i := by
      simp only [n,b,hits,sum_mul,mul_sum]
      rw [sum_comm]
      simp [ite_mul,mul_ite]
    rw [Fintype.sum_option]
    simp only [word,eq]
    omega

/-- The source uses one fresh probe without changing any old hit count. -/
theorem limited_source_table [Fintype I] [Fintype J] (G : Graph I) (r : I → ℕ) (g : I → J → ℝ)
    (w : J → ℕ) (hg : Limited G g w)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Limited (apex G r) u v ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
      hits u v none = 1 ∧ (∀ i, hits u v (some i) = hits g w i) := by
  refine ⟨table g r 0,word w 1,legal g r 0 hg 1 r (fun _ => Or.inl le_rfl),?_,?_,?_⟩
  · rintro (_|i)
    · simp [table,word]
    · rw [old,sub_pos]
      simpa [word] using hw i
  · simp [hits,Fintype.sum_option,table,word]
  · intro i
    simp [hits,Fintype.sum_option,table,word]

variable [Fintype I] [Fintype J]

def LimitedGap (I J : Type*) [Fintype I] [Fintype J] (L : ℕ) : Prop :=
  ∃ (G : Graph I) (g : I → J → ℝ) (w : J → ℕ),
    Limited G g w ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧
      ∀ f : I → ℕ, Function.Injective f → (∑ j, w j) + L < ∑ i, paths G f i

/-- One more rival and one more probe suffice for arbitrary prices. -/
theorem limited_price_amplification (G : Graph I) (c : I → ℕ) (g : I → J → ℝ)
    (w : J → ℕ) (hg : Limited G g w)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f →
      (∑ i, c i * hits g w i) < ∑ i, c i * paths G f i)
    (L : ℕ) : LimitedGap (Option I) (Option J) L := by
  let S := ∑ i, c i * hits g w i
  let K := S + (∑ j, w j) + L + 2
  obtain ⟨u,v,hu,hv,len⟩ := limited_sink_table G (fun i => K * c i) g w hg hw
  refine ⟨_,u,v,hu,hv,fun f hf => ?_⟩
  simp only [mul_assoc,← mul_sum] at len
  have ge : S+1 ≤ K := by unfold K; omega
  have le := price_floor G c K (S+1) ge bad f hf
  rw [Nat.mul_succ] at le
  change (∑ j, v j) = 1 + ∑ j, w j + K * S at len
  have : 1 + (∑ j, w j) + L < K := by unfold K; omega
  omega

/-- The extra source accounts for arbitrary integral demands.
Its price is one more than the hit cost of the hypothesized violation. -/
theorem limited_demand_amplification (G : Graph I) (r c : I → ℕ) (g : I → J → ℝ)
    (w : J → ℕ) (hg : Limited G g w)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f →
      (∑ i, c i * hits g w i) < ∑ i, c i * loaded G r f i)
    (L : ℕ) : LimitedGap (Option (Option I)) (Option (Option J)) L := by
  let S := ∑ i, c i * hits g w i
  let T := S+1
  obtain ⟨u,v,hu,hv,one,old⟩ := limited_source_table G r g w hg hw
  apply limited_price_amplification (apex G r) (sourcePrice c T) u v hu hv _ L
  intro f hf
  apply lt_of_lt_of_le _ (demand_floor G r c T bad f hf)
  rw [Fintype.sum_option,one,mul_one]
  simp only [sourcePrice,old]
  exact Nat.add_lt_add_left (Nat.lt_succ_self S) _

universe u v

/-- Universal lower bound for every finite type of rivals and probes. -/
def LimitedOrderLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (w : J → ℕ), Limited G g w →
    (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧ (∑ i, paths G f i) ≤ ∑ j, w j

/-- Output prices and input demands are independent and can vary by row. -/
def LimitedPricedLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (r c : I → ℕ) (g : I → J → ℝ) (w : J → ℕ), Limited G g w →
    (∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * hits g w i

/-- A contrary priced example produces, via the source and then the sink,
a word beating every ordering of the twice-extended graph. -/
theorem LimitedPricedLower.of_order (order : LimitedOrderLower.{u,v}) :
    LimitedPricedLower.{u,v} := by
  intro I J _ _ G r c g w hg hw
  by_contra! bad
  obtain ⟨H,x,y,hx,hy,hurts⟩ := limited_demand_amplification G r c g w hg hw bad 0
  obtain ⟨f,hf,le⟩ := order _ _ H x y hx hy
  exact (hurts f hf).not_ge (by simpa using le)

/-- Every finite winning word that passes all pair tests within its available
multiplicities admits an ordering respecting the chosen prices and demands. -/
theorem limited_priced_lower : LimitedPricedLower.{u,v} := by
  apply LimitedPricedLower.of_order
  intro I J _ _ G g w hg hw
  exact limited_order_lower G g w hg hw

#print axioms limited_sink_table
#print axioms limited_source_table
#print axioms limited_demand_amplification
#print axioms limited_priced_lower
end Replication.GraphMargin

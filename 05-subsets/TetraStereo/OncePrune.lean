module
public import TetraStereo.OncePrefix
import Mathlib.Tactic.Linarith

/-!
# Graviterra · Pruning nonneighbor losses under subset tests
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]


omit [Fintype I] in
theorem once_prune {G : Graph I} {g : I → J → ℝ} (leg : Once G g) :
    ∃ z : I → J → ℝ, Once G z ∧ (∀ i j, g i j ≤ z i j) ∧
      (∀ i j, 0 < z i j ↔ 0 < g i j) ∧
      (∀ i j, 0 < g i j → z i j = g i j) ∧
      (∀ i k j, i ≠ k → 0 < g k j → G.q i k = 0 → z i j = 0) ∧
      (∀ i j, (∀ k, g k j ≤ 0) → z i j = 0) ∧
      ∀ i k j, 0 < g k j → 0 < G.q i k → z i j = g i j := by
  let z i j := if 0 < g i j ∨ ∃ k, 0 < g k j ∧ 0 < G.q i k then g i j else 0
  have keep (i j) (h : 0 < g i j) : z i j = g i j := ite_eq_left (Or.inl h)
  have pos (i j) : 0 < z i j ↔ 0 < g i j := by
    unfold z
    split
    · rfl
    rename_i h
    simp [not_or.mp h |>.1]
  have edge (i k j) (hk : 0 < g k j) (e : 0 < G.q i k) : z i j = g i j :=
    ite_eq_left (Or.inr ⟨k,hk,e⟩)
  refine ⟨z,⟨?_,?_,?_⟩,?_,pos,keep,?_,?_,edge⟩
  · intro i j
    unfold z
    split
    · exact leg.cap _ _
    exact zero_le_one
  · intro i k j hi hk
    exact leg.single _ _ _ ((pos _ _).mp hi) ((pos _ _).mp hk)
  · intro i k ne w len bound
    by_cases e : 0 < G.q i k
    · let v j := if 0 < g i j ∨ 0 < g k j then w j else 0
      have lv : (∑ j, v j) ≤ G.q i k + 1 := (sum_le_sum
        (s:=univ) (f:=v) (g:=w) (fun j _ => by unfold v; split <;> omega)).trans len
      have improved (a) (eq : a = i ∨ a = k) :
          (∑ j, z a j * (w j : ℝ)) ≤ ∑ j, g a j * (v j : ℝ) := by
        apply sum_le_sum
        intro j _
        unfold v
        split
        · rename_i h
          have same : z a j = g a j := by
            rcases eq with rfl|rfl <;> rcases h with x|x
            · exact keep _ _ x
            · exact edge _ _ _ x e
            · exact edge _ _ _ x (by rw [G.symm]; exact e)
            · exact keep _ _ x
          rw [same]
        rename_i h
        rw [Nat.cast_zero,mul_zero]
        apply mul_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
        apply le_of_not_gt
        rw [pos]
        rcases eq with rfl|rfl
        · exact (not_or.mp h).1
        exact (not_or.mp h).2
      have sub : v ≤ w := fun j => by unfold v; split <;> simp
      exact (leg.block i k ne v lv (sub.trans bound)).imp ((improved i (.inl rfl)).trans)
        ((improved k (.inr rfl)).trans)
    have hit (a) (h : 0 < ∑ j, z a j * (w j : ℝ)) : ∃ j, 0 < g a j ∧ 0 < w j := by
      by_contra! nh
      apply h.not_ge
      apply sum_nonpos
      intro j _
      by_cases hp : 0 < g a j
      · simp [Nat.eq_zero_of_le_zero (nh j hp)]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ((pos _ _).not.mpr hp)) (Nat.cast_nonneg _)
    by_contra! bad
    obtain ⟨a,ha,pa⟩ := hit i bad.1
    obtain ⟨b,hb,pb⟩ := hit k bad.2
    have ab : a ≠ b := by
      rintro rfl
      exact ne (leg.single i k a ha hb)
    have le := sum_le_sum_of_subset_of_nonneg (f:=w)
      (subset_univ ({a,b} : Finset J)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ab] at le
    omega
  · intro i j
    unfold z
    split
    · exact le_rfl
    rename_i h
    exact le_of_not_gt (not_or.mp h).1
  · intro i k j ne hk zero
    apply ite_eq_right
    rintro (hi|⟨a,ha,e⟩)
    · exact ne (leg.single i k j hi hk)
    rw [leg.single a k j ha hk,zero] at e
    exact lt_irrefl _ e
  · intro i j h
    apply ite_eq_right
    rintro (hi|⟨a,ha,_⟩)
    · exact (h _).not_gt hi
    exact (h _).not_gt ha

def onceThreshold (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (i : I) :=
  (r i : ℝ) + ∑ k ∈ univ.filter (fun k => 0 < G.q i k), -(∑ j ∈ P g k, g i j)

def OnceLocalBudget (G : Graph I) (g : I → J → ℝ) (r t : I → ℕ) : Prop :=
  ∀ i, (∃ U ⊆ P g i, U.card = t i ∧ onceThreshold G g r i < ∑ j ∈ U, g i j) ∧
    ∀ U ⊆ P g i, U.card < t i → ∑ j ∈ U, g i j ≤ onceThreshold G g r i

theorem once_simultaneous (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (prices : OncePrices G r J)
    (leg : Once G g)
    (win : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    ∃ t : I → ℕ, OnceLocalBudget G g r t ∧ Law G r (fun i => t i) := by
  obtain ⟨z,lz,up,pos,keep,zero,_,edge⟩ := once_prune leg
  have wz : ∀ i, (r i : ℝ) < ∑ j, z i j :=
    fun i => (win i).trans_le (sum_le_sum fun j _ => up i j)
  obtain ⟨F,hF,_,_,_⟩ := once_budget_exists lz wz
  refine ⟨fun i => F i univ,?_,once_prefix_law G z r prices lz (hF univ)⟩
  have eq (k : I) : P z k = P g k := by ext j; simp [P,pos]
  have loss (i : I) : D z r i univ = onceThreshold G g r i := by
    unfold D onceThreshold
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro k _
    unfold debit
    rw [eq]
    by_cases same : i = k
    · subst k; simp [G.diag]
    rw [ite_eq_right same]
    by_cases e : 0 < G.q i k
    · rw [ite_eq_left e]
      congr 1
      exact sum_congr rfl fun j hj => edge i k j (mem_filter.mp hj).2 e
    rw [ite_eq_right e,neg_eq_zero]
    exact sum_eq_zero fun j hj => zero i k j same (mem_filter.mp hj).2 (Nat.eq_zero_of_not_pos e)
  intro i
  have total (U : Finset J) (h : U ⊆ P g i) :
      ∑ j ∈ U, z i j = ∑ j ∈ U, g i j :=
    sum_congr rfl fun j hj => keep i j (mem_filter.mp (h hj)).2
  obtain ⟨⟨U,hU,c,gt⟩,low⟩ := hF univ i
  rw [eq] at hU low
  rw [loss, total _ hU] at gt
  refine ⟨⟨U,hU,c,gt⟩,?_⟩
  intro V hV hsmall
  rw [←loss, ←total _ hV]
  exact low V hV hsmall

theorem once_priced_neighbors (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (prices : OncePrices G r J)
    (leg : Once G g)
    (win : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    ∃ t : I → ℕ, OnceLocalBudget G g r t ∧ ∀ c : I → ℕ,
      ∃ f : I → ℕ, Function.Injective f ∧
        (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * t i := by
  obtain ⟨t,h,law⟩ := once_simultaneous G g r prices leg win
  refine ⟨t,h,?_⟩
  intro c
  obtain ⟨f,inj,le⟩ := cheaper law c
  exact ⟨f,inj,by exact_mod_cast le⟩


/-- The minimum qualifying size is unique even when several subsets tie. -/
theorem once_local_unique {G : Graph I} {g : I → J → ℝ} {r s t : I → ℕ}
    (hs : OnceLocalBudget G g r s) (ht : OnceLocalBudget G g r t) : s = t := by
  funext i
  obtain ⟨⟨U,hU,eU,pU⟩,smallU⟩ := hs i
  obtain ⟨⟨V,hV,eV,pV⟩,smallV⟩ := ht i
  exact le_antisymm (le_of_not_gt fun h => pV.not_ge (smallU _ hV (eV.trans_lt h)))
    (le_of_not_gt fun h => pU.not_ge (smallV _ hU (eU.trans_lt h)))

theorem once_exact (G : Graph I) (g : I → J → ℝ) (r : I → ℕ)
    (prices : OncePrices G r J) (leg : Once G g) (win : ∀ i, (r i : ℝ) < ∑ j, g i j)
    {t : I → ℕ} (ht : OnceLocalBudget G g r t) : Law G r (fun i => t i) := by
  obtain ⟨s,hs,law⟩ := once_simultaneous G g r prices leg win
  rwa [once_local_unique hs ht] at law

/-- Exact budgets lie between the unit-cap lower bound and the number
of positions positive for this row. -/
theorem once_local_bounds {G : Graph I} {g : I → J → ℝ} {r t : I → ℕ}
    (leg : Once G g) (ht : OnceLocalBudget G g r t) (i : I) :
    1 + r i ≤ t i ∧ t i ≤ (P g i).card := by
  obtain ⟨U,hU,eU,pos⟩ := (ht i).1
  have floor : (r i : ℝ) ≤ onceThreshold G g r i := by
    refine le_add_of_nonneg_right (sum_nonneg ?_)
    intro k hk
    have diff : i ≠ k := by
      intro e
      have edge := (mem_filter.mp hk).2
      rw [e,G.diag] at edge
      exact (lt_irrefl _) edge
    exact neg_nonneg.mpr (sum_nonpos fun j hj => le_of_not_gt fun h =>
      diff (leg.single i k j h (mem_filter.mp hj).2))
  have ub := sum_le_sum (s := U) (f := g i) (g := fun _ => (1:ℝ)) (fun j _ => leg.cap i j)
  have strict : r i < t i :=
    Nat.cast_lt.mp (show (r i : ℝ) < t i from (floor.trans_lt pos).trans_le (by simpa [eU] using ub))
  exact ⟨by omega,eU.symm.trans_le (card_le_card hU)⟩

theorem once_complete (G : Graph I) (g : I → J → ℝ) (r : I → ℕ)
    (prices : OncePrices G r J) (leg : Once G g) (win : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    ∃ t : I → ℕ, OnceLocalBudget G g r t ∧ Law G r (fun i => t i) ∧
      ∀ i, 1 + r i ≤ t i ∧ t i ≤ (P g i).card := by
  obtain ⟨t,ht,law⟩ := once_simultaneous G g r prices leg win
  exact ⟨t,ht,law,once_local_bounds leg ht⟩

/-- Expansion turns bounded multiplicities into distinct positions.
The local budget is measured on these positions. -/
theorem once_limited_word (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (w : J → ℕ)
    (prices : OncePrices G r (Σ j, Fin (w j))) (leg : Limited G g w)
    (win : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) :
    ∃ t : I → ℕ, OnceLocalBudget G (fun i (a : Σ j, Fin (w j)) => g i a.1) r t ∧
      Law G r (fun i => t i) ∧ ∀ i, 1 + r i ≤ t i ∧ t i ≤ hits g w i := by
  let z := fun i (a : Σ j, Fin (w j)) => g i a.1
  have lz : Once G z := (limited_positions G g w leg
    (fun i => (Nat.cast_nonneg _).trans_lt (win i))).1
  have wz (i) : (r i : ℝ) < ∑ j, z i j := by
    simpa [z,Fintype.sum_sigma,mul_comm] using win i
  have eq (i) : (P z i).card = hits g w i := by
    rw [P,hits,card_eq_sum_ones,sum_filter,Fintype.sum_sigma]
    apply sum_congr rfl
    intro j _
    by_cases h : 0 < g i j <;> simp [z,h]
  obtain ⟨t,ht,law,b⟩ := once_complete G z r prices lz wz
  exact ⟨t,ht,law,fun i => ⟨(b i).1,(b i).2.trans_eq (eq i)⟩⟩

#print axioms once_simultaneous
#print axioms once_exact
#print axioms once_complete
#print axioms once_limited_word
end Graviterra.Delay.Prefix

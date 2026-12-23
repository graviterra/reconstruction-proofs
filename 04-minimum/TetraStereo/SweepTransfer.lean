module
public import TetraStereo.SweepRows

@[expose] public section
/-!
# Graviterra · Preserving a prescribed pattern of signs
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Sweep
open Finset
open scoped Classical Polynomial
open Polynomial (C X)
variable {d n : ℕ} {S : Finset ℕ}
set_option maxHeartbeats 850000

variable {L M : Test}

lemma missing (h : S.card < n) : ∃ i ∈ range n, i ∉ S := by
  apply not_subset.mp
  intro le
  have b := card_le_card le
  rw [card_range] at b
  omega

lemma genPair (sub : S ⊆ range (n+1)) (card : S.card = d)
    (same : ∀ R ∈ (range n).powersetCard d, S ⊆ insert n R → 0 < L (g R) * M (g R))
    {i : ℕ} (hi : i ∈ range (n+1)) (out : i ∉ S) :
    0 < row n L i (generator n L S) * row n M i (generator n M S) := by
  by_cases mem : n ∈ S
  · have ne : i ≠ n := by rintro rfl; exact out mem
    have out' : i ∉ S.erase n := fun h => out (mem_erase.mp h).2
    have sub' : insert i (S.erase n) ⊆ range n :=
      insert_subset (mem_range.mpr (by have := mem_range.mp hi; omega)) (oldErase sub)
    have card' : (insert i (S.erase n)).card = d := by
      rw [card_insert_of_notMem out',card_erase_add_one mem,card]
    have inc : S ⊆ insert n (insert i (S.erase n)) := by
      intro j hj
      by_cases e : j = n
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨e,hj⟩))
    simp only [row,generator,ite_eq_right ne,ite_eq_left mem,modFormula _ _ out']
    rw [mul_mul_mul_comm,neg_mul_neg]
    exact mul_pos (same _ (mem_powersetCard.mpr ⟨sub',card'⟩) inc)
      (mul_self_pos.mpr ((zeros _ _).not.mpr out'))
  simp only [generator,ite_eq_right mem]
  by_cases e : i = n
  · subst i
    simpa only [row,ite_true] using
      same S (mem_powersetCard.mpr ⟨old sub mem,card⟩) (subset_insert _ _)
  simp only [row,ite_eq_right e]
  exact mul_self_pos.mpr ((zeros _ _).not.mpr out)

lemma transfer (nd : d < n) (gen : generic d n L) (hS : S ∈ pool d n L)
    (same : ∀ R ∈ (range n).powersetCard d, S ⊆ insert n R → 0 < L (g R) * M (g R)) :
    S ∈ pool d n M := by
  obtain ⟨sub,card,f,df,z,pos⟩ := mem_pool.mp hS
  obtain ⟨i,hi,out⟩ := missing (show S.card < n+1 by omega)
  have nz := left_ne_zero_of_mul (genPair sub card same hi out).ne'
  let a := row n L i f / row n L i (generator n L S)
  have eq : f = a • generator n L S := by
    apply sub_eq_zero.mp
    apply independent gen (insert_subset hi sub) (by rw [card_insert_of_notMem out,card])
      ((Polynomial.natDegree_sub_le _ _).trans (max_le df
        (degScale _ ((genDegree _ _ _).trans_eq card))))
    intro j hj
    rw [map_sub,map_smul]
    rcases mem_insert.mp hj with rfl | h
    · rw [smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
    rw [z _ h,genZero _ _ h,smul_zero,sub_self]
  refine mem_pool.mpr ⟨sub,card,a • generator n M S,
    degScale _ ((genDegree _ _ _).trans_eq card),?_,?_⟩
  · intro j hj
    rw [map_smul,genZero _ _ hj,smul_zero]
  intro j hj out'
  have b := genPair sub card same hj out'
  have u := pos j hj out'
  rw [eq,map_smul,smul_eq_mul] at u
  rw [map_smul,smul_eq_mul]
  apply (mul_pos_iff_of_pos_right (mul_self_pos.mpr (left_ne_zero_of_mul b.ne'))).mp
  convert mul_pos u b using 1
  ring

def plain (d n : ℕ) := ((range n).powersetCard d).filter (fun S =>
  ∃ f : ℝ[X], f.natDegree ≤ d ∧ (∀ i ∈ S, node i f = 0) ∧
    ∀ i ∈ range n, i ∉ S → 0 < node i f)

lemma ordinary : plain d (n+1) = pool d n (node n) := by
  have h : ∀ i, row n (node n) i = node i := by
    intro i; by_cases e : i = n <;> simp [row,e]
  ext S
  simp only [plain,pool,mem_filter,admissible,h]

lemma upper (hd : 2 ≤ d) (hp : d < n) : Cyclic.F d n ≤ (plain d n).card := by
  apply (Cyclic.alternating_count d n hd hp).trans
  apply card_le_card
  intro S hS
  obtain ⟨b,hb⟩ : ∃ b, S ∈ Cyclic.blocks d n b := by
    rcases mem_union.mp hS with h|h
    · exact ⟨0,h⟩
    exact ⟨1,h⟩
  obtain ⟨sub,card,par⟩ := Cyclic.entry.mp hb
  obtain ⟨s,unit,nn⟩ := Sign.signs (S:=S) (p:=n)
    (fun i hi ei j hj ej => (par _ hi ei).trans (par _ hj ej).symm)
  obtain ⟨f,deg',_,z,_,pos⟩ := Sign.polynomial unit nn
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,card⟩,f,(deg'.trans card).le,
    fun i hi => (z i).mpr hi,fun i hi out => zero_lt_one.trans_le (pos i hi out)⟩

lemma first {p k : ℕ} (hd : 2 ≤ d) (hk : d < k) (hp : d < p)
    (enough : k < Cyclic.F d p) :
    ∃ n, d < n ∧ n+1 ≤ p ∧ (plain d n).card ≤ k ∧ k < (pool d n (node n)).card := by
  have hit : ∃ m, d < m ∧ k < (plain d m).card :=
    ⟨p,hp,enough.trans_le (upper hd hp)⟩
  have spec := Nat.find_spec hit
  have minimal : ∀ m, d < m → k < (plain d m).card → Nat.find hit ≤ m :=
    fun _ h l => Nat.find_min' hit ⟨h,l⟩
  have base : (plain d (d+1)).card ≤ d+1 := by
    apply (card_filter_le _ _).trans
    rw [card_powersetCard,card_range,Nat.choose_succ_self_right]
  have large : d+1 < Nat.find hit := by
    by_contra! e
    have h := spec.2
    rw [show Nat.find hit = d+1 by omega] at h
    omega
  let n := Nat.find hit - 1
  have hn : n+1 = Nat.find hit := by dsimp [n]; omega
  refine ⟨n,by omega,hn.trans_le (minimal p hp (enough.trans_le (upper hd hp))),?_,?_⟩
  · by_contra! e
    have := minimal n (by omega) e
    omega
  rw [← ordinary,hn]
  exact spec.2

end Graviterra.Sweep
end


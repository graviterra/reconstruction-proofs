module
public import TetraStereo.TieGeneric
public import Mathlib.Data.Fintype.Powerset

/-!
# Graviterra · A finite pool of shared measurements

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Process the winner classes by induction. The previous classes preserve
rank against both a given background subspace and its sum with the
whole new class. After those classes have been made finite, only finitely
many subsets can occur. Simultaneous rank completion then handles the
new class, with at most its dimension in directions.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Capacity
open scoped Classical
variable {I D : Type} [Fintype D] (A : I → D → ℝ) (H : (D → ℕ) → ℝ)

def winners (p : D → ℕ) := {i | eval (A i) p = H p}
def group (C : Set I) := {p | shared A H p ∧ winners A H p = C}
def part (U : Finset (D → ℕ)) (C : Set I) := U.filter fun p => winners A H p = C

lemma group_add (law : ∀ p, same A H p) (C : Set I) :
    ∀ x ∈ group A H C, ∀ y ∈ group A H C, ∀ n : ℕ, n • x + y ∈ group A H C := by
  rintro x ⟨_,hx⟩ y ⟨⟨a,b,ne,ha,hb⟩,hy⟩ n
  have matchWins : ∀ i, eval (A i) x = H x ↔ eval (A i) y = H y := by
    intro i
    exact Set.ext_iff.mp (hx.trans hy.symm) i
  let p := n • x + y
  have e (i) : eval (A i) p = n * eval (A i) x + eval (A i) y := by
    simp only [eval,p,Pi.add_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Nat.cast_id,Nat.cast_add,Nat.cast_mul,
      add_mul,mul_assoc,sum_add_distrib,mul_sum]
  have val : H p = n * H x + H y := by
    obtain ⟨j,hj⟩ := (law p).2
    have up := (law p).1 a
    rw [e,ha,(matchWins a).mpr ha] at up
    rw [e] at hj
    exact le_antisymm (hj.symm.trans_le (add_le_add
      (mul_le_mul_of_nonneg_left ((law x).1 j) (Nat.cast_nonneg _)) ((law y).1 j))) up
  have yes (i) : eval (A i) p = H p ↔ eval (A i) y = H y := by
    rw [val,e]
    constructor
    · intro t
      apply ((law y).1 i).eq_of_not_lt
      intro lt
      exact (add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left ((law x).1 i) (Nat.cast_nonneg n)) lt).ne t
    intro h
    rw [h,(matchWins i).mpr h]
  exact ⟨⟨a,b,ne,(yes a).mpr ha,(yes b).mpr hb⟩,(Set.ext yes).trans hy⟩

lemma adjoin (U V : Finset (D → ℕ)) (i : I) :
    hull (active A H (U ∪ V) i) = hull (active A H U i) ⊔ hull (active A H V i) := by
  rw [← hull_union]
  congr 1
  ext w
  simp only [active,Set.mem_ofPred_eq,mem_union,Set.mem_union]
  tauto

lemma homogeneous (C : Set I) (U : Finset (D → ℕ))
    (h : ∀ w ∈ U, winners A H w = C) (i : I) :
    hull (active A H U i) = if i ∈ C then cols U else ⊥ := by
  have win (w) (hw : w ∈ U) : eval (A i) w = H w ↔ i ∈ C := Set.ext_iff.mp (h w hw) i
  split
  · rename_i a
    refine congrArg hull (Set.ext fun w => ?_)
    exact ⟨fun t => t.1,fun t => ⟨t,(win w t).mpr a⟩⟩
  rename_i a
  have z : active A H U i = ∅ :=
    Set.eq_empty_of_forall_notMem fun w t => a ((win w t.1).mp t.2)
  simp [z,hull]

lemma combine (B X Y R : Space D) (U V : Finset (D → ℕ)) (sub : cols U ≤ R)
    (low : rk (B ⊔ X) ≤ rk (B ⊔ Y))
    (top : rk (B ⊔ R ⊔ X) ≤ rk (B ⊔ R ⊔ Y))
    (g : min (rk (B ⊔ Y ⊔ R)) (rk (B ⊔ Y) + U.card) ≤ rk (B ⊔ Y ⊔ cols V)) :
    rk (B ⊔ (X ⊔ cols U)) ≤ rk (B ⊔ (Y ⊔ cols V)) := by
  rw [← sup_assoc,← sup_assoc]
  refine le_trans (le_min ?_ ?_) g
  · rw [sup_right_comm B R X,sup_right_comm B R Y] at top
    exact le_trans (Submodule.finrank_mono (sup_le_sup_left sub _)) top
  exact le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    (Nat.add_le_add low (dim_le U))

def allowed (T : Finset (Set I)) (U : Finset (D → ℕ)) :=
  ∀ w ∈ U, shared A H w ∧ winners A H w ∈ T

lemma pool_aux (law : ∀ p, same A H p) (T : Finset (Set I)) (L : Finset (Space D)) :
    ∃ P : Finset (D → ℕ), allowed A H T P ∧
      (∀ C, (part A H P C).card ≤ dim (group A H C)) ∧
      ∀ U, allowed A H T U →
        ∃ V ⊆ P, V.card ≤ U.card ∧
          ∀ B ∈ L, ∀ i, rk (B ⊔ hull (active A H U i)) ≤ rk (B ⊔ hull (active A H V i)) := by
  induction T using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨∅,by simp [allowed],by simp [part],?_⟩
    intro U h
    have e : U = ∅ := eq_empty_of_forall_notMem fun w hw => notMem_empty _ (h w hw).2
    subst U
    exact ⟨∅,Subset.rfl,le_rfl,fun _ _ _ => le_rfl⟩
  | @insert C T n ih =>
    let R := group A H C
    let extra (B : Space D) := B ⊔ hull R
    obtain ⟨P,p,c,f⟩ := ih (L ∪ L.image extra)
    let all := L.biUnion fun B => P.powerset.image fun V => B ⊔ cols V
    obtain ⟨Q,q,d,g⟩ := representative R (group_add A H law C) all
    have fresh (w) (hw : w ∈ P) : winners A H w ≠ C :=
      fun e => n (e ▸ (p w hw).2)
    have tag (w) (hw : w ∈ Q) : winners A H w = C := (q hw).2
    refine ⟨P ∪ Q,?_,?_,?_⟩
    · intro w hw
      rcases mem_union.mp hw with h|h
      · exact ⟨(p w h).1,mem_insert_of_mem (p w h).2⟩
      exact ⟨(q h).1,mem_insert.mpr (Or.inl (tag w h))⟩
    · intro F
      by_cases e : F = C
      · subst F
        apply le_trans _ d
        apply card_le_card
        intro w hw
        have a := mem_filter.mp hw
        exact (mem_union.mp a.1).resolve_left (fun hw => fresh w hw a.2)
      apply le_trans _ (c F)
      apply card_le_card
      intro w hw
      have a := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_union.mp a.1).resolve_right
        (fun hw => e (a.2.symm.trans (tag w hw))),a.2⟩
    intro U h
    let X := U.filter fun w => winners A H w ≠ C
    let Y := part A H U C
    have hX : allowed A H T X := by
      intro w hw
      obtain ⟨a,b⟩ := mem_filter.mp hw
      exact ⟨(h w a).1,(mem_insert.mp (h w a).2).resolve_left b⟩
    have hY (w) (hw : w ∈ Y) : winners A H w = C := (mem_filter.mp hw).2
    have u : U = X ∪ Y := by
      ext w
      simp [X,Y,part]
      tauto
    have price : X.card + Y.card = U.card := by
      rw [← card_union_of_disjoint,← u]
      exact disjoint_left.mpr fun w hw a => (mem_filter.mp hw).2 (hY w a)
    obtain ⟨V,v,k,dom⟩ := f X hX
    obtain ⟨W,a,l,best⟩ := g Y.card
    refine ⟨V ∪ W,union_subset_union v a,?_,?_⟩
    · exact (card_union_le _ _).trans ((Nat.add_le_add k l).trans_eq price)
    intro B hb i
    have bottom := dom B (mem_union_left _ hb) i
    have top := dom (extra B) (mem_union_right _ (mem_image_of_mem _ hb)) i
    have y : cols Y ≤ hull R := hull_mono fun w hw => ⟨(h w (mem_filter.mp hw).1).1,hY w hw⟩
    rw [u,adjoin,adjoin,homogeneous A H C Y hY,
      homogeneous A H C W (fun w z => tag w (a z))]
    by_cases e : i ∈ C
    · rw [ite_eq_left e,ite_eq_left e]
      apply combine B _ _ _ Y W y bottom top
      apply best
      apply mem_biUnion.mpr
      refine ⟨B,hb,mem_image.mpr ⟨V.filter (fun w => eval (A i) w = H w),?_,?_⟩⟩
      · exact mem_powerset.mpr ((filter_subset ..).trans v)
      unfold cols
      rw [coe_filter]
      rfl
    simpa [e] using bottom

theorem finite_pool [Fintype I] (law : ∀ p, same A H p) :
    ∃ P : Finset (D → ℕ), (∀ p ∈ P, shared A H p) ∧
      (∀ C, (part A H P C).card ≤ dim (group A H C)) ∧
      ∀ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) →
        ∃ V ⊆ P, V.card ≤ U.card ∧
          ∀ i, dim (active A H U i) ≤ dim (active A H V i) := by
  obtain ⟨P,p,c,h⟩ := pool_aux A H law univ {⊥}
  refine ⟨P,fun w hw => (p w hw).1,c,?_⟩
  intro U hU
  obtain ⟨V,v,k,t⟩ := h U (fun w hw => ⟨hU w hw,mem_univ _⟩)
  refine ⟨V,v,k,fun i => ?_⟩
  have e := t ⊥ (mem_singleton_self _) i
  rw [bot_sup_eq,bot_sup_eq] at e
  exact e

#print axioms finite_pool
end Graviterra.Ties
end

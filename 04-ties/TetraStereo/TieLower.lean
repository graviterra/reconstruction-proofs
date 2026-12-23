module
public import TetraStereo.TiePayment

/-!
# Graviterra · Lower bounds for forcing and determining
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity Filter
variable {I D : Type} [Fintype D] {A : I → D → ℝ} {H : (D → ℕ) → ℝ}
  {E U : Finset (D → ℕ)} {i : I} {p : D → ℕ}

lemma face_point (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p)
    (force : Forces A H E) (i : I) :
    ∃ c ∈ E, high A i c ∧
      ∀ x, (∀ w ∈ E, eval x w ≤ H w) → eval x c = H c → x = A i := by
  classical
  have ne : E.Nonempty := by
    by_contra h
    obtain ⟨j,_⟩ := force Empty (fun j => j.elim) (fun w hw => (h ⟨w,hw⟩).elim) i
    exact j.elim
  have forced := (Panels.forced_iff eval E H ne (A i)).mp
  obtain ⟨c,hc,only⟩ := forced (by
    intro B _ cap hit
    obtain ⟨j,hj⟩ := force B (fun j => j.val)
      (fun w hw => ⟨fun j => cap _ j.property _ hw,by
        obtain ⟨x,hx,e⟩ := hit w hw
        exact ⟨⟨x,hx⟩,e⟩⟩) i
    exact hj ▸ j.property)
  have active (k) (h : eval (A k) c = H c) : k = i := by
    have e := only _ (fun w _ => (law w).1 k) h
    obtain ⟨p,hp⟩ := ha i
    by_contra ne
    have l := hp k ne
    rw [e] at l
    exact lt_irrefl _ l
  refine ⟨c,hc,?_,only⟩
  intro j ne
  obtain ⟨k,hk⟩ := (law c).2
  rw [active k hk] at hk
  rw [hk]
  exact lt_of_le_of_ne ((law c).1 _) (fun h => ne (active j h))

lemma face_tangent (law : ∀ p, same A H p)
    (c : D → ℕ) (win : high A i c)
    (only : ∀ x, (∀ w ∈ E, eval x w ≤ H w) → eval x c = H c → x = A i)
    (v : D → ℝ)
    (weak : ∀ w ∈ E, w ≠ c → eval (A i) w = H w → eval v w ≤ 0)
    (z : eval v c = 0) : v = 0 := by
  let y (n : ℕ) (j : D) := A i j + v j / (n:ℝ)
  have eq (n : ℕ) (w : D → ℕ) : eval (y n) w = eval (A i) w + eval v w / n := by
    simp only [eval,y,mul_add,sum_add_distrib,div_eq_mul_inv,sum_mul,mul_assoc]
  have pos : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) :=
    (eventually_ge_atTop 1).mono fun n hn => by exact_mod_cast (show 0 < n from hn)
  have keep : ∀ᶠ n : ℕ in atTop, ∀ w ∈ E, eval (y n) w ≤ H w := by
    refine E.eventually_all.mpr fun w hw => ?_
    rcases ((law w).1 i).eq_or_lt with e|l
    · have a : eval v w ≤ 0 := by
        by_cases h : w = c
        · rw [h,z]
        exact weak w hw h e
      filter_upwards [pos] with n hn
      rw [eq,e]
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg a hn.le)
    have g := sub_pos.mpr l
    obtain ⟨m,hm⟩ := exists_nat_gt (eval v w / (H w - eval (A i) w))
    filter_upwards [pos,eventually_ge_atTop m] with n hn h
    have a := (div_lt_iff₀ g).mp (hm.trans_le (Nat.cast_le.mpr h))
    rw [eq,← le_sub_iff_add_le',div_le_iff₀ hn]
    linarith only [a]
  obtain ⟨n,hn,ok⟩ := (pos.and keep).exists
  have e := only _ ok (by rw [eq,z,zero_div,add_zero,exclusive (law _) win])
  funext j
  have a : A i j + v j / (n : ℝ) = A i j := congrFun e j
  exact (div_eq_zero_iff.mp (by linarith only [a] : v j / (n:ℝ) = 0)).resolve_right hn.ne'

lemma joint_lower [Nontrivial D] (law : ∀ p, same A H p)
    (ha : ∀ i, ∃ p, high A i p) (force : Forces A H E)
    (sharedE : ∀ w, w ∈ U ↔ w ∈ E ∧ shared A H w) (i : I)
    (S : Finset (D → ℕ)) (strict : ∀ w, w ∈ S ↔ w ∈ E ∧ high A i w) :
    Fintype.card D - dim (active A H U i) + 1 ≤ S.card := by
  classical
  obtain ⟨c,hc,win,only⟩ := face_point law ha force i
  let V := {w | w ∈ E ∧ w ≠ c ∧ eval (A i) w = H w}
  have pay := payment_lower V {c} (by
    intro v weak z
    exact face_tangent law c win only v (fun w h n e => weak _ ⟨h,n,e⟩)
      (z _ (mem_singleton_self _)))
  have d := Fintype.one_lt_card (α := D)
  rw [card_singleton] at pay
  unfold payment at pay
  have rank : Fintype.card D ≤ dim V := by split at pay <;> omega
  have sub : V ⊆ active A H U i ∪ (↑(S.erase c) : Set (D → ℕ)) := by
    rintro w ⟨hw,n,e⟩
    rcases split (law w) e with g|g
    · exact .inr (mem_erase.mpr ⟨n,(strict _).mpr ⟨hw,g⟩⟩)
    exact .inl ⟨(sharedE w).mpr ⟨hw,g⟩,e⟩
  have l := rank.trans (dim_mono sub)
  have t : ∀ a b : Set (D → ℕ), dim (a ∪ b) ≤ dim a + dim b := by
    intro a b
    unfold dim
    rw [Set.image_union,Submodule.span_union]
    have e := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ (vector '' a)) (Submodule.span ℝ (vector '' b))
    omega
  have s := l.trans (t _ _)
  have a := dim_le (S.erase c)
  have z := card_erase_add_one ((strict c).mpr ⟨hc,win⟩)
  omega

variable [Fintype I]

lemma rows_lower (law : ∀ p, same A H p)
    (price : Finset (D → ℕ) → I → ℕ)
    (lower : ∀ U : Finset (D → ℕ), (∀ w, w ∈ U ↔ w ∈ E ∧ shared A H w) →
      ∀ i (S : Finset (D → ℕ)), (∀ w, w ∈ S ↔ w ∈ E ∧ high A i w) → price U i ≤ S.card) :
    ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ U.card + ∑ i, price U i ≤ E.card := by
  classical
  let U := E.filter (shared A H)
  let S := fun i => E.filter (high A i)
  have us (w) : w ∈ U ↔ w ∈ E ∧ shared A H w := mem_filter
  have ss (i w) : w ∈ S i ↔ w ∈ E ∧ high A i w := mem_filter
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint S := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun w h k => ne (unique ((ss i _).mp h).2 ((ss j _).mp k).2)
  have apart : Disjoint U (univ.biUnion S) := by
    apply disjoint_left.mpr
    intro w h k
    obtain ⟨i,_,a⟩ := mem_biUnion.mp k
    exact unshared (law w) ((ss i w).mp a).2 ((us w).mp h).2
  have sub : U ∪ univ.biUnion S ⊆ E := by
    intro w h
    rcases mem_union.mp h with h|h
    · exact ((us _).mp h).1
    obtain ⟨i,_,a⟩ := mem_biUnion.mp h
    exact ((ss i w).mp a).1
  have a := card_le_card sub
  rw [card_union_of_disjoint apart,card_biUnion dis] at a
  exact ⟨U,fun w h => ((us w).mp h).2,
    (Nat.add_le_add_left (sum_le_sum (fun i _ => lower _ us i _ (ss i))) _).trans a⟩

#print axioms rows_lower
#print axioms joint_lower
end Graviterra.Ties
end

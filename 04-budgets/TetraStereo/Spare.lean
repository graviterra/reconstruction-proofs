module
public import TetraStereo.Clique

@[expose] public section

/-!
# Graviterra · Maximum of the cheapest required measurements
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Budgets
open Finset Capacity Facets Replication.FiniteBudget
open scoped Classical

variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {m N : ℕ}

def cheapest (P : (D → ℕ) → Prop) : ℕ := sInf {n | ∃ p, P p ∧ cost p = n}

def needs (A : Finset (D → ℝ)) (a : D → ℝ) (T : Finset D) (p : D → ℕ) :=
  strictAt A a p ∧ ∀ j ∈ T, 0 < p j

def prices (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (m : ℕ) : Set ℕ :=
  {n | (∃ S, Facet H S ∧ n = cheapest (fun p => S = Cut H p)) ∨
    (∃ a ∈ A, ∃ T : Finset D, T.card = min (Fintype.card D) (m+1-A.card) ∧
      n = cheapest (needs A a T))}

lemma cheapest_mem {P : (D → ℕ) → Prop} (ne : ∃ p, P p) :
    ∃ p, P p ∧ cost p = cheapest P := by
  obtain ⟨p,hp⟩ := ne
  exact Nat.sInf_mem (s := {n | ∃ p, P p ∧ cost p = n}) ⟨cost p,p,hp,rfl⟩

lemma cheapest_min {P : (D → ℕ) → Prop} {p : D → ℕ} (hp : P p) :
    cheapest P ≤ cost p :=
  Nat.sInf_le (s := {n | ∃ p, P p ∧ cost p = n}) ⟨p,hp,rfl⟩

/-- Each least-cost integral facet normal is primitive. -/
theorem primitive_minimum (data : covers H Set.univ A)
    {S : Set (D → ℝ)} (hs : Facet H S) {p : D → ℕ} (hp : S = Cut H p)
    (eq : cost p = cheapest (fun w => S = Cut H w)) :
    0 < cost p ∧ ∀ (k : ℕ) (q : D → ℕ), p = k • q → k = 1 := by
  have pos : 0 < cost p := by
    by_contra! hz
    have z : p = 0 := by
      funext i
      have h : p i ≤ cost p := single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact Nat.eq_zero_of_le_zero (h.trans hz)
    obtain ⟨a,_,ha⟩ := data.2 0 trivial
    have h0 : H 0 = 0 := by simpa [eval] using ha.symm
    apply hs.1.2.1.2
    rw [hp,z]
    exact fun x hx => ⟨hx,by simp [eval,h0]⟩
  refine ⟨pos,?_⟩
  intro k q e
  have len : cost p = k * cost q := by simp [e,cost,mul_sum]
  have kpos : 0 < k := Nat.pos_of_mul_pos_right (len ▸ pos)
  have qpos : 0 < cost q := Nat.pos_of_mul_pos_left (len ▸ pos)
  have val (x : D → ℝ) : eval x p = k * eval x q := by simp [eval,e,mul_sum,mul_assoc]
  have hm : H p = k * H q := by
    obtain ⟨a,ha,ea⟩ := data.2 p trivial
    obtain ⟨b,hb,eb⟩ := data.2 q trivial
    refine le_antisymm ?_ ?_
    · rw [← ea,val]
      exact mul_le_mul_of_nonneg_left (data.1 _ ha _ trivial) (Nat.cast_nonneg _)
    rw [← eb,← val]
    exact data.1 _ hb _ trivial
  have same : S = Cut H q := by
    rw [hp]
    ext x
    simp [Cut,val,hm,mul_right_inj' (Nat.cast_ne_zero.mpr kpos.ne' : (k : ℝ) ≠ 0)]
  have le : cost p ≤ cost q := eq.trans_le (cheapest_min (P := fun w => S = Cut H w) same)
  rw [len] at le
  have ku : k ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using le : k * cost q ≤ 1 * cost q) qpos
  omega

theorem prices_finite (data : covers H Set.univ A)
    (normals : ∀ S, Facet H S → ∃ p, S = Cut H p) (m : ℕ) :
    (prices A H m).Finite ∧ (prices A H m).Nonempty := by
  have hf : {S | Facet H S}.Finite := (cuts_finite data).subset (by
    intro S hs
    obtain ⟨p,hp⟩ := normals _ hs
    exact ⟨p,hp.symm⟩)
  let g := fun x : A × Finset D => cheapest (needs A x.1.val x.2)
  have hu := (hf.image (fun S => cheapest (fun p => S = Cut H p))).union (Set.finite_range g)
  constructor
  · apply hu.subset
    rintro n (⟨S,hS,rfl⟩|⟨a,ha,T,_,rfl⟩)
    · exact Or.inl ⟨S,hS,rfl⟩
    exact Or.inr ⟨(⟨a,ha⟩,T),rfl⟩
  obtain ⟨a,ha,_⟩ := data.2 0 trivial
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq (show min (Fintype.card D) (m+1-A.card) ≤
    (univ : Finset D).card by rw [card_univ]; exact min_le_left _ _)
  exact ⟨_,Or.inr ⟨a,ha,T,hT,rfl⟩⟩

variable [DecidableEq D]

theorem spare_at (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (N : ℕ) :
    Determines H m (panel D N) ↔
      (∀ S, Facet H S → ∃ p, S = Cut H p) ∧ ∀ n ∈ prices A H m, n ≤ N := by
  rw [spare_facets room data ha]
  constructor
  · rintro ⟨fac,win⟩
    refine ⟨fun S hS => ?_,?_⟩
    · obtain ⟨p,_,hp⟩ := fac S hS
      exact ⟨p,hp⟩
    rintro n (⟨S,hS,rfl⟩|⟨a,hA,T,hT,rfl⟩)
    · obtain ⟨p,hle,hp⟩ := fac S hS
      exact (cheapest_min (P := fun w => S = Cut H w) hp).trans (mem_panel.mp hle)
    obtain ⟨w,hw,hwin⟩ := win a hA T (by omega)
    exact (cheapest_min (P := needs A a T) hwin).trans (mem_panel.mp hw)
  rintro ⟨normals,ub⟩
  constructor
  · intro S hS
    obtain ⟨w,hw,e⟩ := cheapest_mem (P := fun w => S = Cut H w) (normals _ hS)
    exact ⟨w,mem_panel.mpr (ub _ (Or.inl ⟨S,hS,e⟩)),hw⟩
  intro a hA T hT
  let s := min (Fintype.card D) (m+1-A.card)
  have ts : T.card ≤ s := le_min (card_le_univ _) (by omega)
  obtain ⟨U,tu,_,he⟩ := exists_subsuperset_card_eq (subset_univ T) ts
    (by rw [card_univ]; exact min_le_left _ _)
  obtain ⟨p,hp,pos⟩ := ha _ hA
  obtain ⟨w,⟨hwin,hpos⟩,eq⟩ := cheapest_mem (P := needs A a U) ⟨p,hp,fun j _ => pos j⟩
  exact ⟨w,mem_panel.mpr (ub _ (Or.inr ⟨a,hA,U,he,eq⟩)),hwin,fun j hj => hpos _ (tu hj)⟩

theorem spare_budget (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (normals : ∀ S, Facet H S → ∃ p, S = Cut H p) :
    ∃ N, IsGreatest (prices A H m) N ∧ IsLeast {n | Determines H m (panel D n)} N := by
  obtain ⟨fin,ne⟩ := prices_finite data normals m
  let N := sSup (prices A H m)
  have mem : N ∈ prices A H m := Nat.sSup_mem ne fin.bddAbove
  have ub : ∀ n ∈ prices A H m, n ≤ N := fun _ h => le_csSup fin.bddAbove h
  refine ⟨N,⟨mem,fun _ h => ub _ h⟩,⟨(spare_at room data ha N).mpr ⟨normals,ub⟩,?_⟩⟩
  intro n hn
  exact ((spare_at room data ha n).mp hn).2 _ mem

end Graviterra.Budgets
end

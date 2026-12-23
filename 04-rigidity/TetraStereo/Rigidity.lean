module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact first wins for two layers of contacts

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Match parity against zero, a contact or a prescribed win. The integral
midpoint reduces the distance to (1,0) unless we have reached that very
representative. A single adjacent cube comparison rules out the last
step to a different prescribed win.
-/

noncomputable section
namespace Graviterra.Rigidity
open Finset

public abbrev Point (k : ℕ) := ℤ × (Fin k → ℤ)
public abbrev Team (k : ℕ) := Finset (Fin k) ⊕ {S : Finset (Fin k) // 1 < S.card}

variable {k : ℕ}

@[expose] public def cube (S : Finset (Fin k)) : Point k :=
  (1,fun i => if i ∈ S then 1 else 0)

@[expose] public def second (S : Finset (Fin k)) (ne : S.Nonempty) : Point k :=
  (2,fun i => if i = S.min' ne then 1 else if i ∈ S then -1 else 0)

@[expose] public def contact : Team k → Point k
  | .inl S => cube S
  | .inr S => second S.val (card_pos.mp (Nat.lt_trans Nat.zero_lt_one S.property))

@[expose] public def first (j : Fin k) : Point k :=
  (2,fun i => if i = j then 1 else 0)

@[expose] public def cost (B : ℤ) (x : Point k) := B*x.1 + ∑ i, x.2 i

@[expose] public def Signs (g : Team k → Point k →+ ℝ) :=
  (∀ a, g a (contact a) ≤ 0) ∧
  (∀ a b, a ≠ b → 0 < g a (contact b)) ∧
  (∀ a i, 0 < g a (first i))

public lemma head_pos (a : Team k) : 0 < (contact a).1 := by
  cases a <;> simp [contact,cube,second]

public lemma card_min {S : Finset (Fin k)} (ne : S.Nonempty) : S.min' ne ∈ S := min'_mem _ _

public lemma erase_ne {S : Finset (Fin k)} (ne : S.Nonempty) (h : 1 < S.card) :
    (S.erase (S.min' ne)).Nonempty := by
  rw [←card_pos,card_erase_of_mem (card_min ne)]
  omega

public lemma cost_first (B : ℤ) (i : Fin k) : cost B (first i) = 2*B+1 := by
  simp [cost,first]
  ring

public lemma cost_cube (B : ℤ) (S : Finset (Fin k)) : cost B (cube S) = B + S.card := by
  simp [cost,cube]

public lemma cost_second (B : ℤ) (S : Finset (Fin k)) (ne : S.Nonempty) :
    cost B (second S ne) = 2*B+2-S.card := by
  have aux (i) : (second S ne).2 i =
      (if i = S.min' ne then (2:ℤ) else 0) - if i ∈ S then 1 else 0 := by
    by_cases e : i = S.min' ne
    · simp [second,e,card_min ne]
    simp [second,e]; split <;> simp
  unfold cost
  simp only [aux,sum_sub_distrib]
  simp [second]
  ring

public lemma contact_cost (B : ℤ) (pos : 0 < B) (big : (k:ℤ) ≤ B) (a : Team k) :
    0 < cost B (contact a) ∧ cost B (contact a) ≤ 2*B := by
  cases a with
  | inl S =>
    rw [contact,cost_cube]
    have le : S.card ≤ k := by simpa using card_le_univ S
    omega
  | inr S =>
    rw [contact,cost_second]
    have le : S.val.card ≤ k := by simpa using card_le_univ S.val
    have := S.property
    omega

def digit (x : Point k) := x = 0 ∨ (∃ a, x = contact a) ∨ (∃ i, x = first i)

lemma match_parity (x : Point k) :
    ∃ p, digit p ∧ (x.1+p.1)%2 = 0 ∧ ∀ i, (x.2 i+p.2 i)%2 = 0 := by
  let S := univ.filter fun i => x.2 i % 2 = 1
  have mem (i) : i ∈ S ↔ x.2 i % 2 = 1 := by simp [S]
  by_cases r : x.1 % 2 = 1
  · refine ⟨cube S,Or.inr (Or.inl ⟨.inl S,rfl⟩),by simp only [cube];omega,?_⟩
    intro i
    simp only [cube,mem]
    split <;> omega
  rcases S.eq_empty_or_nonempty with e|ne
  · refine ⟨0,Or.inl rfl,by simp;omega,?_⟩
    intro i
    have := mem i
    simp [e] at this
    simp
    omega
  have inside := card_min ne
  have h : digit (second S ne) := by
    by_cases d : 1 < S.card
    · exact Or.inr (Or.inl ⟨.inr ⟨S,d⟩,rfl⟩)
    obtain ⟨i,eq⟩ := card_eq_one.mp (show S.card = 1 by have := card_pos.mpr ne;omega)
    clear_value S
    subst S
    refine Or.inr (Or.inr ⟨i,?_⟩)
    simp [first,second]
    funext a
    split <;> simp_all
  refine ⟨second S ne,h,by simp only [second];omega,?_⟩
  intro i
  by_cases e : i = S.min' ne
  · simp only [second,e,ite_true]
    have := (mem _).mp inside
    omega
  simp only [second,e,ite_false,mem]
  split <;> omega

def weight (x : Point k) : ℕ := (x.1-1).natAbs + ∑ i,(x.2 i).natAbs

lemma shrink (x p y : Point k) (d : digit p) (eq : y+y = x+p) (diff : x ≠ p) :
    weight y < weight x := by
  have h : 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ ∀ i, -1 ≤ p.2 i ∧ p.2 i ≤ 1 := by
    rcases d with rfl|⟨a,rfl⟩|⟨i,rfl⟩
    · simp
    · cases a <;> simp only [contact,cube,second]
      all_goals exact ⟨by decide,by decide,fun i => by split_ifs <;> omega⟩
    exact ⟨by simp [first],by simp [first],fun j => by simp only [first]; split <;> omega⟩
  have head : y.1 + y.1 = x.1 + p.1 := congrArg Prod.fst eq
  have coord (i) : y.2 i + y.2 i = x.2 i + p.2 i := congrArg (fun a => a.2 i) eq
  have le (i) : (y.2 i).natAbs ≤ (x.2 i).natAbs := by
    have := coord i
    have := h.2.2 i
    omega
  have heads : (y.1-1).natAbs ≤ (x.1-1).natAbs := by omega
  unfold weight
  by_cases e : x.1 = p.1
  · have ex : ∃ i, x.2 i ≠ p.2 i := by
      by_contra! empty
      exact diff (Prod.ext e (funext empty))
    obtain ⟨i,ne⟩ := ex
    apply Nat.add_lt_add_of_le_of_lt heads
    apply sum_lt_sum (fun j _ => le j)
    exact ⟨i,mem_univ _,by have := coord i; have := h.2.2 i;omega⟩
  exact Nat.add_lt_add_of_lt_of_le (by omega) (sum_le_sum fun i _ => le i)

def tighten (g : Team k → Point k →+ ℝ) (a : Team k) : Point k →+ ℝ where
  toFun x := (contact a).1 * g a x - (x.1 : ℝ)*g a (contact a)
  map_zero' := by simp
  map_add' x y := by simp; ring

lemma tight_signs (g : Team k → Point k →+ ℝ) (sg : Signs g) :
    (∀ a, tighten g a (contact a) = 0) ∧
    (∀ a p, digit p → 0 ≤ tighten g a p) ∧
    ∀ x, 0 ≤ x.1 → (∀ a, 0 < g a x) → ∀ a, 0 < tighten g a x := by
  have pos (a x) (r : 0 ≤ x.1) (hx : 0 < g a x) : 0 < tighten g a x := by
    have u := mul_pos (show (0 : ℝ) < (contact a).1 by exact_mod_cast head_pos a) hx
    have v := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ x.1 by exact_mod_cast r) (sg.1 a)
    exact sub_pos.mpr (v.trans_lt u)
  have eq (a) : tighten g a (contact a) = 0 := sub_self _
  refine ⟨eq,?_,fun x h s a => pos a x h (s a)⟩
  rintro a p (rfl|⟨b,rfl⟩|⟨i,rfl⟩)
  · simp
  · by_cases e : a = b
    · rw [e,eq]
    exact (pos _ _ (head_pos b).le (sg.2.1 _ _ e)).le
  exact (pos _ _ (by simp [first]) (sg.2.2 a i)).le

lemma cost_add (B : ℤ) (x y : Point k) : cost B (x+y) = cost B x + cost B y := by
  simp [cost,sum_add_distrib]
  ring

lemma last_move (x : Point k) (i j : Fin k) (ne : i ≠ j)
    (eq : first j + first j = x + first i) :
    cube {j} + cube {j} + cube {j} = x + cube {i,j} := by
  apply Prod.ext
  · have e := congrArg Prod.fst eq
    simp [first] at e
    simp [cube]
    omega
  funext a
  have e := congrArg (fun z => z.2 a) eq
  by_cases ai : a = i
  · simp [first,cube,ai,ne] at e ⊢
    omega
  by_cases aj : a = j
  · simp [first,cube,aj,ne.symm] at e ⊢
    omega
  simp [first,cube,ai,aj] at e ⊢
  omega

/-- The rigidity conclusion holds even on the full signed lattice with
nonnegative first coordinate. It applies to arbitrary real additive gains. -/
public theorem rigid (B : ℤ) (pos : 0 < B) (big : (k:ℤ) ≤ B)
    (g : Team k → Point k →+ ℝ) (sg : Signs g)
    (x : Point k) (r : 0 ≤ x.1) (affordable : cost B x ≤ 2*B+1) :
    (∀ a, 0 < g a x) ↔ ∃ i, x = first i := by
  obtain ⟨zero,weak,better⟩ := tight_signs g sg
  refine ⟨fun win => ?_,?_⟩
  · have go : ∀ x : Point k, cost B x ≤ 2*B+1 → (∀ a, 0 < tighten g a x) →
        ∃ i, x = first i := by
      intro z
      induction z using (measure weight).wf.induction with
      | h z ih =>
        intro cz hz
        obtain ⟨p,d,hd,td⟩ := match_parity z
        by_cases same : z = p
        · rw [←same] at d
          rcases d with rfl|⟨a,rfl⟩|h
          · simpa using hz (.inl ∅)
          · exact ((zero a).not_gt (hz a)).elim
          exact h
        let y : Point k := ((z.1+p.1)/2,fun i => (z.2 i+p.2 i)/2)
        have eq : y+y = z+p := by
          apply Prod.ext
          · simp only [y,Prod.fst_add]
            omega
          funext i
          simp only [y,Prod.snd_add,Pi.add_apply]
          have := td i
          omega
        have le : cost B p ≤ 2*B + 1 := by
          rcases d with rfl|⟨a,rfl⟩|⟨i,rfl⟩
          · simp [cost]; omega
          · have := (contact_cost B pos big a).2
            omega
          exact (cost_first _ _).le
        have e := congrArg (cost B) eq
        rw [cost_add,cost_add] at e
        have cy : cost B y ≤ 2*B + 1 := by omega
        have hy (a) : 0 < tighten g a y := by
          have t := congrArg (tighten g a) eq
          rw [map_add,map_add] at t
          linarith [hz a,weak a p d]
        obtain ⟨j,hj⟩ := ih y (shrink z p y d eq same) cy hy
        rw [hj,cost_first] at e
        have hp : cost B p = 2*B + 1 := by omega
        have hit : ∃ i, p = first i := by
          rcases d with rfl|⟨a,rfl⟩|h
          · simp [cost] at hp;omega
          · have := (contact_cost B pos big a).2
            omega
          exact h
        obtain ⟨i,rfl⟩ := hit
        rw [hj] at eq
        by_cases ne : i = j
        · subst i
          exact ⟨j,(add_right_cancel eq).symm⟩
        let a : Team k := .inl {j}
        have h := congrArg (tighten g a) (last_move z i j ne eq)
        have qj : tighten g a (cube {j}) = 0 := zero a
        have qi : 0 ≤ tighten g a (cube {i,j}) :=
          weak a _ (Or.inr (Or.inl ⟨.inl {i,j},rfl⟩))
        simp only [map_add,qj] at h
        linarith [hz a]
    exact go x affordable (better x r win)
  rintro ⟨i,rfl⟩ a
  exact sg.2.2 a i

#print axioms rigid
end Graviterra.Rigidity

module
public import TetraStereo.Expose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Nonnegative count vectors at even budgets

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

noncomputable section
namespace Graviterra.Rigidity
open Finset

variable {k : ℕ}
/-- The number of contacts plus the number of designated first wins
equals the number of nonzero parity classes. -/
public theorem count (k : ℕ) : Fintype.card (Team k)+k+1 = 2^(k+1) := by
  let F : Option (Fin k) → {S : Finset (Fin k) // ¬ 1 < S.card} :=
    fun j => match j with
    | none => ⟨∅,by simp⟩
    | some i => ⟨{i},by simp⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro (_|i) (_|j) e <;> simp [F] at e ⊢
      all_goals first | exact e | exact (singleton_nonempty _).ne_empty e.symm
    · rintro ⟨S,h⟩
      rcases S.eq_empty_or_nonempty with rfl|ne
      · exact ⟨none,rfl⟩
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by have := card_pos.mpr ne; omega)
      exact ⟨some i,rfl⟩
  have num := Fintype.card_of_bijective bij
  rw [Fintype.card_option,Fintype.card_fin,Fintype.card_subtype_compl] at num
  have bound : Fintype.card {S : Finset (Fin k) // 1 < S.card} ≤
      Fintype.card (Finset (Fin k)) := Fintype.card_subtype_le _
  simp only [Team,Fintype.card_sum,Fintype.card_finset,Fintype.card_fin,pow_succ] at num bound ⊢
  omega

public abbrev Counts (k : ℕ) := Option (Fin k) → ℤ

@[expose] public def shift (B : ℤ) (i : Fin k) : ℤ :=
  if i.val = 0 then B - k else 1

@[expose] public def physical (B : ℤ) (x : Point k) : Counts k
  | none => x.1
  | some i => x.2 i + shift B i * x.1

private def unpack (B : ℤ) : Counts k →+ Point k where
  toFun p := (p none,fun i => p (some i) - shift B i * p none)
  map_zero' := by simp;rfl
  map_add' p q := by
    apply Prod.ext
    · rfl
    funext i
    simp
    ring

private lemma back (B : ℤ) (x : Point k) : unpack B (physical B x) = x := by
  apply Prod.ext
  · rfl
  funext i
  simp [unpack,physical]

private lemma forth (B : ℤ) (p : Counts k) : physical B (unpack B p) = p := by
  funext i
  cases i <;> simp [unpack,physical]

public lemma sum_count (B : ℤ) (pos : 0 < k) (x : Point k) :
    ∑ i, physical B x i = cost B x := by
  let z : Fin k := ⟨0,pos⟩
  have aux (i : Fin k) : physical B x (some i) =
      x.2 i + x.1 + if i = z then (B-k-1)*x.1 else 0 := by
    by_cases e : i = z
    · simp [physical,shift,e,z]
      ring
    have diff : i.val ≠ 0 := fun h => e (Fin.ext h)
    simp [physical,shift,e,diff]
  rw [Fintype.sum_option]
  simp only [aux,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  simp [physical,cost]
  ring

private lemma shift_nonneg (B : ℤ) (big : (k:ℤ) ≤ B) (i : Fin k) : 0 ≤ shift B i := by
  unfold shift
  split <;> omega

public lemma contacts_nonneg (B : ℤ) (big : (k:ℤ) ≤ B) (a : Team k) (i) :
    0 ≤ physical B (contact a) i := by
  cases i with
  | none => exact (head_pos a).le
  | some i =>
    have nn := shift_nonneg B big i
    cases a with
    | inl S =>
      simp only [physical,contact,cube,mul_one]
      split <;> omega
    | inr S =>
      let h : S.val.Nonempty := card_pos.mp (by have := S.property;omega)
      change 0 ≤ (if i = S.val.min' h then 1 else if i ∈ S.val then -1 else 0) + shift B i * 2
      by_cases z : i.val = 0
      · have mem (hi : i ∈ S.val) : i = S.val.min' h := by
          have : (S.val.min' h).val ≤ i.val := min'_le _ _ hi
          exact Fin.ext (by omega)
        split_ifs with hit has <;> first | exact (hit (mem has)).elim | omega
      simp [shift,z]
      split_ifs <;> omega

public lemma first_nonneg (B : ℤ) (big : (k:ℤ) ≤ B) (j : Fin k) (i) :
    0 ≤ physical B (first j) i := by
  cases i with
  | none => simp [physical,first]
  | some i =>
    have := shift_nonneg B big i
    simp only [physical,first]
    split <;> omega

/-- The k designated winning count vectors are linearly independent
over the reals in physical coordinates. -/
public theorem rank (B : ℤ) (k : ℕ) :
    LinearIndependent ℝ (fun j : Fin k => fun i => (physical B (first j) i : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro f e i
  have r := congrFun e none
  simp [physical,first,←sum_mul] at r
  have h := congrFun e (some i)
  have eq (j : Fin k) : (physical B (first j) (some i) : ℝ) =
      (if i = j then 1 else 0) + (shift B i:ℝ)*2 := by
    simp [physical,first]
  simp [eq,mul_add,mul_ite,sum_add_distrib,←sum_mul,r] at h
  exact h


private def pack (B : ℤ) : Point k →+ Counts k where
  toFun := physical B
  map_zero' := by funext i; cases i <;> simp [physical]
  map_add' x y := by funext i; cases i <;> simp [physical]; ring

/-- The rigidity assertion in the coordinates of actual counts. -/
public theorem physical_rigid (B : ℤ) (pos : 0 < k) (big : (k:ℤ) ≤ B)
    (g : Team k → Counts k →+ ℝ)
    (own : ∀ a, g a (physical B (contact a)) ≤ 0)
    (other : ∀ a b, a ≠ b → 0 < g a (physical B (contact b)))
    (win : ∀ a i, 0 < g a (physical B (first i)))
    (p : Counts k) (nonneg : ∀ i, 0 ≤ p i) (cap : ∑ i, p i ≤ 2*B+1) :
    (∀ a, 0 < g a p) ↔ ∃ i, p = physical B (first i) := by
  let G := fun a => (g a).comp (pack B)
  have h : cost B (unpack B p) ≤ 2*B+1 := by
    rw [←sum_count _ pos,forth]
    exact cap
  have go := rigid B (by omega) big G ⟨own,other,win⟩ (unpack B p) (nonneg none) h
  constructor
  · intro good
    have ok : ∀ a, 0 < G a (unpack B p) := by
      intro a
      change 0 < g a (physical B (unpack B p))
      rw [forth]
      exact good a
    obtain ⟨i,e⟩ := go.mp ok
    exact ⟨i,by rw [←e,forth]⟩
  rintro ⟨i,rfl⟩ a
  exact win a i

private lemma score_conversion (G : Team k → Counts k →+ ℤ) :
    ∃ c : Option (Team k) → Option (Fin k) → ℕ,
      let score := fun a (p : Counts k) => ∑ i, (c a i:ℤ)*p i
      ∀ a p, score none p - score (some a) p = G a p := by
  let D := fun (a : Option (Team k)) (i : Option (Fin k)) =>
    a.elim 0 fun b => G b (Pi.single i 1)
  let U (i : Option (Fin k)) := ∑ a : Option (Team k), max 0 (D a i)
  let c := fun a i => (U i - D a i).toNat
  have ce (a i) : (c a i:ℤ) = U i - D a i := by
    have h : D a i ≤ U i := le_trans (le_max_right 0 (D a i))
      (single_le_sum (f := fun b => max 0 (D b i)) (fun _ _ => le_max_left _ _) (mem_univ a))
    exact Int.toNat_of_nonneg (sub_nonneg.mpr h)
  refine ⟨c,?_⟩
  intro score a p
  have base : ∑ i, p i • (Pi.single i 1 : Counts k) = p := by
    funext j
    simp [Pi.single_apply]
  have exp : G a p = ∑ i, G a (Pi.single i 1) * p i := by
    conv_lhs => rw [←base]
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm]
  simp only [score,ce,D,Option.elim_none,Option.elim_some,zero_mul,sum_const_zero,sub_mul,
    sum_sub_distrib,←exp]
  ring

/-- Sharpness at every even budget 2B ≥ 2k, with explicit nonnegative
integer scores, strict private blockers and exactly k independent first
winning counts. The number of probes is d = k+1. -/
public theorem sharp (B : ℤ) (pos : 0 < k) (big : (k:ℤ) ≤ B) :
    Fintype.card (Team k) = 2^(k+1)-(k+1) ∧
    LinearIndependent ℝ (fun j : Fin k => fun i => (physical B (first j) i : ℝ)) ∧
    (∀ j : Fin k, (∀ i, 0 ≤ physical B (first j) i) ∧
      ∑ i, physical B (first j) i = 2*B+1) ∧
    ∃ c : Option (Team k) → Option (Fin k) → ℕ,
      let score := fun a (p : Counts k) => ∑ i, (c a i:ℤ)*p i
      (∀ a, let p := physical B (contact a)
            (∀ i, 0 ≤ p i) ∧ 0 < ∑ i, p i ∧ ∑ i, p i ≤ 2*B ∧
            score none p < score (some a) p ∧
            ∀ b, b ≠ a → score (some b) p < score none p) ∧
      ∀ p : Counts k, (∀ i, 0 ≤ p i) → (∑ i, p i) ≤ 2*B+1 →
        ((∀ a, score (some a) p < score none p) ↔ ∃ i, p = physical B (first i)) := by
  refine ⟨by have := count k; omega,rank B k,
    fun j => ⟨first_nonneg B big j,by rw [sum_count B pos,cost_first]⟩,?_⟩
  obtain ⟨g,own,other,win⟩ := strict_rows k
  let G := fun a => (g a).comp (unpack B)
  let v := fun a => (Int.castRingHom ℝ).toAddMonoidHom.comp (G a)
  have comp (a x) : G a (physical B x) = g a x := by
    simp [G,back]
  have cast (a p) : v a p = (G a p : ℝ) := rfl
  obtain ⟨c,h⟩ := score_conversion G
  refine ⟨c,?_⟩
  intro score
  change ∀ a p, score none p - score (some a) p = G a p at h
  have gt (a x) : score none (physical B x) - score (some a) (physical B x) = g a x :=
    (h a _).trans (comp a x)
  constructor
  · intro a p
    have costs := contact_cost B (by omega) big a
    refine ⟨contacts_nonneg B big a,?_,?_,?_,?_⟩
    · rw [sum_count B pos]
      exact costs.1
    · rw [sum_count B pos]
      exact costs.2
    · exact sub_neg.mp ((gt _ _).trans_lt (own a))
    intro b ne
    exact sub_pos.mp ((other b a ne).trans_eq (gt _ _).symm)
  intro p nn cap
  have iff (a) : score (some a) p < score none p ↔ 0 < v a p := by
    rw [cast,←h,Int.cast_pos,sub_pos]
  simp only [iff]
  apply physical_rigid B pos big v _ _ _ p nn cap
  · intro a
    rw [cast,comp]
    exact_mod_cast (own a).le
  · intro a b ne
    rw [cast,comp]
    exact_mod_cast other a b ne
  intro a i
  rw [cast,comp]
  exact_mod_cast win a i

#print axioms sharp
end Graviterra.Rigidity

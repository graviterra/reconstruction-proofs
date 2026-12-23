module
public import TetraStereo.Uniform
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Graviterra · A translated cube with a deleted corner
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

def B (d n : ℕ) := ∑ i ∈ range (min d n + 1), Nat.choose d i

namespace Cube

variable {I : Type} [Fintype I] {b t k : ℕ}

lemma binary (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (sum : ∑ i, a i = 1)
    (x : I → ℕ) (m l : ℕ) (bounds : ∀ i, l ≤ x i ∧ x i ≤ l+1)
    (e : (∑ i, a i * (x i : ℝ)) = m) (i : I) (hi : 0 < a i) : x i = m := by
  rcases le_or_gt m l with h|h
  · by_contra ne
    have small : m < x i := by have := bounds i; omega
    have lt : ∑ j, a j * (m : ℝ) < ∑ j, a j * (x j : ℝ) := by
      refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (h.trans (bounds j).1)) (ha j)) ⟨i,mem_univ _,?_⟩
      exact mul_lt_mul_of_pos_left (by exact_mod_cast small) hi
    rw [← sum_mul,sum,one_mul,e] at lt
    exact lt_irrefl _ lt
  by_contra ne
  have upper j : x j ≤ m := by have := bounds j; omega
  have small : x i < m := lt_of_le_of_ne (upper i) ne
  have lt : ∑ j, a j * (x j : ℝ) < ∑ j, a j * (m : ℝ) := by
    refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast upper j) (ha j))
      ⟨i,mem_univ _,?_⟩
    exact mul_lt_mul_of_pos_left (by exact_mod_cast small) hi
  rw [← sum_mul,sum,one_mul,e] at lt
  exact lt_irrefl _ lt

abbrev Bits (b t : ℕ) := Finset (Fin b) × Finset (Fin t)
abbrev Index (b t : ℕ) := Finset (Option (Fin t)) × Bits b t
abbrev D (b t : ℕ) := Option (Fin t) ⊕ (Fin b ⊕ Fin t)

def base (k : ℕ) : Option (Fin t) → ℕ := fun i => Option.elim i k (fun _ => 1)

def group (x : D b t → ℕ) : Option (Fin t) → ℕ
  | none => x (.inl none) + ∑ j, x (.inr (.inl j))
  | some i => x (.inl (some i)) + x (.inr (.inr i))

def word (k : ℕ) (p : Index b t) : D b t → ℕ
  | .inl none => k + indicator p.1 none - p.2.1.card
  | .inl (some i) => 1 + indicator p.1 (some i) - indicator p.2.2 i
  | .inr (.inl j) => indicator p.2.1 j
  | .inr (.inr i) => indicator p.2.2 i

lemma collect (p : Index b t) (h : p.2.1.card ≤ k) (i : Option (Fin t)) :
    group (word k p) i = base k i + indicator p.1 i := by
  cases i with
  | none =>
    change k + indicator p.1 none - p.2.1.card + cost (indicator p.2.1) = _
    rw [cost_ind]
    exact Nat.sub_add_cancel (by omega)
  | some i =>
    simp only [group,word]
    exact Nat.sub_add_cancel (by unfold indicator; split <;> omega)

lemma amounts (x : D b t → ℕ) : ∑ i, group x i = cost x := by
  simp only [cost,Fintype.sum_option,Fintype.sum_sum_type,group,sum_add_distrib]
  omega

lemma length (p : Index b t) (h : p.2.1.card ≤ k) :
    cost (word k p) = k + t + p.1.card := by
  rw [← amounts]
  simp_rw [collect p h]
  rw [sum_add_distrib]
  have e : ∑ i, indicator p.1 i = p.1.card := cost_ind p.1
  rw [e]
  simp [Fintype.sum_option,base,add_comm]

lemma grouping {x : D b t → ℕ} (V : I → D b t → ℕ) (a : I → ℝ)
    (eq : ∑ j, a j • vect (V j) = vect x) (i : Option (Fin t)) :
    ∑ j, a j * (group (V j) i : ℝ) = (group x i : ℝ) := by
  have coord (d) : ∑ j, a j * (V j d : ℝ) = (x d : ℝ) := by
    simpa [vect] using congrFun eq d
  cases i with
  | some i => simp [group,mul_add,sum_add_distrib,coord]
  | none =>
    simp only [group,Nat.cast_add,Nat.cast_sum,mul_add,mul_sum,sum_add_distrib,coord]
    rw [sum_comm]
    simp_rw [coord]

lemma ind_small {X : Type} (S : Finset X) (x : X) : indicator S x ≤ 1 := by
  unfold indicator; split <;> omega

lemma eq_by_ind {X : Type} {A B : Finset X} (h : ∀ i, indicator A i = indicator B i) :
    A = B := by
  ext i
  specialize h i
  by_cases x : i ∈ A <;> by_cases y : i ∈ B <;> simp_all [indicator]

lemma some_low (x : Word (D b t) (k + 2*t)) :
    ∃ i, group x.val i ≤ base k i := by
  by_contra! bad
  have e : (∑ i : Option (Fin t), (base k i + 1)) ≤ ∑ i, group x.val i :=
    sum_le_sum fun i _ => bad i
  rw [amounts,sum_add_distrib] at e
  have z : (∑ i : Option (Fin t), base k i) = k+t := by
    simp [Fintype.sum_option,base,add_comm]
  rw [z] at e
  simp at e
  have := x.property.2
  omega

lemma at_most (hk : 0 < k) (p : I → Index b t) (cap : ∀ i, (p i).2.1.card ≤ k)
    (x : Word (D b t) (k + 2*t)) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (eq : ∑ j, a j • vect (word k (p j)) = vect x.val) :
    ∑ j, a j ≤ 1 ∧ ∃ i, group x.val i ≤ base k i := by
  obtain ⟨i,low⟩ := some_low x
  refine ⟨?_,i,low⟩
  have bp : (0:ℝ) < base k i := by
    cases i <;> simp [base,hk]
  apply le_of_mul_le_mul_right _ bp
  rw [one_mul,sum_mul]
  refine le_trans ?_ (Nat.cast_le.mpr low)
  rw [← grouping (fun j => word k (p j)) a eq]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (ha j)
  rw [collect _ (cap j)]
  exact Nat.cast_le.mpr (Nat.le_add_right _ _)

lemma tail_lt {X : Type} (x : ℕ) (F : I → Finset X) (s : X) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (eq : ∑ j, a j * (indicator (F j) s : ℝ) = x)
    (sum : ∑ j, a j < 1) (i : I) (hi : 0 < a i) : s ∉ F i := by
  have lt : (x : ℝ) < 1 := by
    rw [← eq]
    refine lt_of_le_of_lt (sum_le_sum ?_) sum
    intro j _
    exact mul_le_of_le_one_right (ha j) (by exact_mod_cast ind_small (F j) s)
  have hzero : x = 0 := by
    have : x < 1 := by exact_mod_cast lt
    omega
  have le := single_le_sum (f := fun j => a j * (indicator (F j) s : ℝ))
    (fun j _ => mul_nonneg (ha j) (Nat.cast_nonneg _)) (mem_univ i)
  intro h
  rw [eq,hzero] at le
  simp [indicator,h] at le
  exact hi.not_ge le

lemma tail_coord (p : I → Index b t) (x : D b t → ℕ) (a : I → ℝ)
    (eq : ∑ j, a j • vect (word k (p j)) = vect x) :
    (∀ u, ∑ j, a j * (indicator (p j).2.1 u : ℝ) = (x (.inr (.inl u)) : ℝ)) ∧
    (∀ u, ∑ j, a j * (indicator (p j).2.2 u : ℝ) = (x (.inr (.inr u)) : ℝ)) := by
  constructor
  · intro u
    simpa [vect,word] using congrFun eq (.inr (.inl u))
  intro u
  simpa [vect,word] using congrFun eq (.inr (.inr u))

lemma rigid (hk : 0 < k) (p : I → Index b t) (cap : ∀ i, (p i).2.1.card ≤ k)
    (d : Option (Fin t)) (fix : t = 0 ∨ base k d = 1)
    (tip : ∀ i, (p i).2 = (∅,∅) → d ∉ (p i).1)
    (x : Word (D b t) (k + 2*t)) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (eq : ∑ j, a j • vect (word k (p j)) = vect x.val)
    (i : I) (hi : 0 < a i) :
    (p i).1 ≠ univ ∧ ∀ j, 0 < a j → p j = p i := by
  obtain ⟨le,u,low⟩ := at_most hk p cap x a ha eq
  obtain ⟨left,right⟩ := tail_coord p x.val a eq
  rcases le.eq_or_lt with sum|sum
  · have heads (w) (hw : 0 < a w) (c : Option (Fin t)) :
        base k c + indicator (p w).1 c = group x.val c := by
      rw [← collect _ (cap w)]
      apply binary a ha sum (fun j => group (word k (p j)) c) _ (base k c) _
        (grouping _ a eq c) w hw
      intro j
      rw [collect _ (cap j)]
      exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (ind_small _ _) _⟩
    constructor
    · intro e
      have h := heads i hi u
      simp [e,indicator] at h
      omega
    intro j hj
    refine Prod.ext (eq_by_ind (fun c => Nat.add_left_cancel
      ((heads j hj c).trans (heads i hi c).symm))) (Prod.ext (eq_by_ind ?_) (eq_by_ind ?_))
    · intro c
      have h := binary a ha sum (fun r => indicator (p r).2.1 c) _ 0
        (fun _ => ⟨Nat.zero_le _,ind_small _ _⟩) (left c)
      exact (h j hj).trans (h i hi).symm
    intro c
    have h := binary a ha sum (fun r => indicator (p r).2.2 c) _ 0
      (fun _ => ⟨Nat.zero_le _,ind_small _ _⟩) (right c)
    exact (h j hj).trans (h i hi).symm
  have zeros (j) (hj : 0 < a j) : (p j).2 = (∅,∅) := by
    apply Prod.ext
    · exact eq_empty_iff_forall_notMem.mpr fun w =>
        tail_lt _ (fun r => (p r).2.1) w a ha (left w) sum j hj
    exact eq_empty_iff_forall_notMem.mpr fun w =>
      tail_lt _ (fun r => (p r).2.2) w a ha (right w) sum j hj
  have gone (j) (hj : 0 < a j) := tip j (zeros j hj)
  refine ⟨fun e => gone i hi (by rw [e]; exact mem_univ _),?_⟩
  rcases fix with small|one
  · have empty (j) (hj : 0 < a j) : (p j).1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c
      have eqc : c = d := by
        subst t
        exact Subsingleton.elim _ _
      exact eqc.symm ▸ gone j hj
    exact fun j hj => Prod.ext ((empty j hj).trans (empty i hi).symm)
      ((zeros j hj).trans (zeros i hi).symm)
  have capEq : (∑ j, a j) = (group x.val d : ℝ) := by
    rw [← grouping _ a eq d]
    apply sum_congr rfl
    intro j _
    by_cases pos : 0 < a j
    · rw [collect _ (cap j),one]
      simp [indicator,gone j pos]
    have z := le_antisymm (le_of_not_gt pos) (ha j)
    simp [z]
  have hp : 0 < ∑ j, a j := hi.trans_le (single_le_sum (f := a) (fun j _ => ha j) (mem_univ i))
  rw [capEq] at hp sum
  have h1 : 0 < group x.val d := by exact_mod_cast hp
  have h2 : group x.val d < 1 := by exact_mod_cast sum
  omega


def layers (b k : ℕ) : Finset (Finset (Fin b)) :=
  (range (min b k + 1)).biUnion (fun i => univ.powersetCard i)

lemma mem_layers (S : Finset (Fin b)) : S ∈ layers b k ↔ S.card ≤ k := by
  constructor
  · intro h
    obtain ⟨u,hu,hs⟩ := mem_biUnion.mp h
    have z := mem_range.mp hu
    have := (mem_powersetCard.mp hs).2
    omega
  intro h
  refine mem_biUnion.mpr ⟨S.card,mem_range.mpr ?_,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have m := card_le_univ S
  rw [Fintype.card_fin] at m
  omega

lemma size_layers (b k : ℕ) : (layers b k).card = B b k := by
  unfold layers
  rw [card_biUnion]
  · simp [B,card_powersetCard]
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro S hi hj
  exact ne ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

def varied (b t k : ℕ) : Finset (Bits b t) :=
  (layers b k ×ˢ univ.powerset).erase (∅,∅)

lemma varied_iff (s : Bits b t) :
    s ∈ varied b t k ↔ s ≠ (∅,∅) ∧ s.1.card ≤ k := by
  simp [varied,mem_layers]

lemma exists_bits (h : 0 < b+t) (hk : 0 < k) : (varied b t k).Nonempty := by
  by_cases hb : 0 < b
  · exact ⟨({⟨0,hb⟩},∅),(varied_iff _).mpr ⟨by simp,by simp; omega⟩⟩
  have ht : 0 < t := by omega
  exact ⟨(∅,{⟨0,ht⟩}),(varied_iff _).mpr ⟨by simp,by simp⟩⟩

def corners (b k : ℕ) (d : Option (Fin t)) : Finset (Index b t) :=
  (univ.powerset.erase univ ×ˢ varied b t k) ∪ ((univ.erase d).powerset ×ˢ {(∅,∅)})

lemma corners_spec {d : Option (Fin t)} {p : Index b t} (h : p ∈ corners b k d) :
    p.1 ≠ univ ∧ p.2.1.card ≤ k ∧ (p.2 = (∅,∅) → d ∉ p.1) := by
  rcases mem_union.mp h with pos|z
  · obtain ⟨ha,hs⟩ := mem_product.mp pos
    obtain ⟨nz,cap⟩ := (varied_iff _).mp hs
    exact ⟨(mem_erase.mp ha).1,cap,fun e => (nz e).elim⟩
  obtain ⟨ha,hs⟩ := mem_product.mp z
  have gone : d ∉ p.1 := fun mem => (mem_erase.mp (mem_powerset.mp ha mem)).1 rfl
  exact ⟨fun e => gone (by rw [e]; exact mem_univ _),by simp [mem_singleton.mp hs],fun _ => gone⟩

lemma count (b k : ℕ) (d : Option (Fin t)) :
    (corners b k d).card = (2^(t+1)-1) * (B b k * 2^t-1) + 2^t := by
  have zero : (∅,∅) ∈ (layers b k ×ˢ (univ : Finset (Fin t)).powerset) :=
    mem_product.mpr ⟨(mem_layers _).mpr (by simp),empty_mem_powerset _⟩
  unfold corners
  rw [card_union_of_disjoint]
  · rw [card_product,card_product,card_erase_of_mem (mem_powerset_self _),
        card_powerset,card_powerset,card_erase_of_mem (mem_univ d)]
    unfold varied
    rw [card_erase_of_mem zero,card_product,size_layers,card_powerset]
    simp
  apply disjoint_left.mpr
  intro p h z
  exact ((varied_iff _).mp (mem_product.mp h).2).1 (mem_singleton.mp (mem_product.mp z).2)

lemma proper {p : Index b t} (ne : p.1 ≠ univ) : p.1.card ≤ t := by
  have h := card_lt_card (ssubset_univ_iff.mpr ne)
  simp at h
  exact h


theorem lower (hk : 0 < k) (h : 0 < b+t) :
    (2^(t+1)-1) * (B b k * 2^t-1) + 2^t ≤ J (b + 2*t + 1) (k + 2*t) := by
  obtain ⟨d,fix⟩ : ∃ d : Option (Fin t), t = 0 ∨ base k d = 1 := by
    by_cases z : t = 0
    · exact ⟨none,Or.inl z⟩
    exact ⟨some ⟨0,Nat.pos_of_ne_zero z⟩,Or.inr rfl⟩
  obtain ⟨s,hs⟩ := exists_bits h hk
  obtain ⟨nz,small⟩ := (varied_iff _).mp hs
  let q : Index b t := (univ,s)
  let C := corners b k d
  let V := insert q C
  let w : V := ⟨q,mem_insert_self _ _⟩
  let A := univ.erase w
  let p : V → Index b t := Subtype.val
  have out : q ∉ C := fun mem => (corners_spec mem).1 rfl
  have cap (i : V) : (p i).2.1.card ≤ k := by
    rcases mem_insert.mp i.property with eq|mem
    · exact (congrArg (fun r : Index b t => r.2.1.card) eq).trans_le small
    exact (corners_spec mem).2.1
  have tip (i : V) : (p i).2 = (∅,∅) → d ∉ (p i).1 := by
    rcases mem_insert.mp i.property with eq|mem
    · exact fun e => (nz ((congrArg Prod.snd eq).symm.trans e)).elim
    exact (corners_spec mem).2.2
  have thin : Thin (k + 2*t) (fun i => word k (p i)) A := by
    intro x a ha eq i hi
    obtain ⟨proper,only⟩ := rigid hk p cap d fix tip x a ha eq i hi
    refine ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,fun j hj => Subtype.ext (only j hj)⟩
    intro eqw
    subst i
    exact proper rfl
  have pos i : 0 < cost (word k (p i)) := by
    rw [length _ (cap i)]
    omega
  have old : ∀ i ∈ A, cost (word k (p i)) ≤ k + 2*t := by
    intro i hi
    have ne := (mem_erase.mp hi).1
    have mem : p i ∈ C :=
      (mem_insert.mp i.property).resolve_left (fun e => ne (Subtype.ext e))
    have le := proper (p := p i) (corners_spec mem).1
    rw [length _ (cap i)]
    omega
  have last : cost (word k (p w)) = k + 2*t + 1 := by
    rw [length _ (cap w)]
    have e : (p w).1 = univ := rfl
    rw [e,card_univ,Fintype.card_option,Fintype.card_fin]
    omega
  have result := (hullBound (fun i => word k (p i)) A pos old thin).2 w last
  have dim : Fintype.card (D b t) = b + 2*t + 1 := by simp [D]; omega
  have sz : A.card = C.card := by
    unfold A
    rw [card_erase_of_mem (mem_univ w),card_univ,Fintype.card_coe]
    unfold V
    rw [card_insert_of_notMem out,Nat.add_sub_cancel]
  rw [dim,sz] at result
  exact (count b k d).symm.trans_le result

end Cube

/-- The exact cube estimate at every admissible value of r, with the
budget and dimension as independent arguments. -/
theorem cube (d N r : ℕ) (hd : 2 ≤ d) (positive : 1 ≤ r)
    (size : 2*r-1 ≤ min d N) :
    (2^r - 1)*2^(r-1)*B (d-(2*r-1)) (N-(2*r-2)) - 2^(r-1) + 1 ≤ J d N := by
  let t := r-1
  let b := d-(2*r-1)
  let k := N-(2*r-2)
  have e : b + 2*t + 1 = d := by unfold b t; omega
  have f : k + 2*t = N := by unfold k t; omega
  have lb := Cube.lower (show 0 < k by unfold k; omega) (show 0 < b+t by omega)
  rw [e,f] at lb
  have rt : r = t+1 := by unfold t; omega
  have p : 0 < 2^t := by positivity
  have one : 0 < B b k := by
    rw [← Cube.size_layers]
    exact card_pos.mpr ⟨∅,(Cube.mem_layers _).mpr (by simp)⟩
  have pp : 1 ≤ B b k * 2^t := Nat.mul_pos one p
  have eq : (2^r-1) * 2^t * B b k + 1 =
      (2^(t+1)-1) * (B b k * 2^t-1) + 2^t + 2^t := by
    rw [rt,pow_succ]
    have z := Nat.sub_add_cancel pp
    have w := Nat.sub_add_cancel (show 1 ≤ 2^t*2 by omega)
    generalize B b k * 2^t - 1 = v at z ⊢
    rw [mul_assoc,mul_comm (2^t) (B b k),← z,mul_add,mul_one]
    omega
  have low : 2^t ≤ (2^r - 1)*2^t*B b k := by
    rw [rt,pow_succ]
    exact (show 2^t ≤ (2^t*2-1)*2^t from Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ one)
  change (2^r-1)*2^t*B b k - 2^t + 1 ≤ J d N
  omega

end Graviterra.Uniform

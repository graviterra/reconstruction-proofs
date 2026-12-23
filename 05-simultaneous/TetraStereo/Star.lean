module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TetraStereo.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The sharp star criterion

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

For each subset S of leaves preceding a star's center the central cost
is its base demand plus the total weight of S. The excess at leaf i is
the central cost times q i if i lies outside S and zero otherwise.

The proofs use the leaf of latest deadline. Removing that leaf exposes
the final constant interval of the integral. This yields both a positive
mixture of orders and a matching integer price certificate.
-/

noncomputable section
open Finset MeasureTheory
namespace Graviterra.Delay
namespace Star
variable {I : Type*} {b : ℕ} {w : I → ℕ} {c : I → ℝ}

def cost (b : ℕ) (w : I → ℕ) (S : Finset I) : ℕ := b + ∑ i ∈ S, w i

def rate (b : ℕ) (w : I → ℕ) (c : I → ℝ) (S : Finset I) (x : ℝ) : ℝ :=
  1 / (cost b w (S.filter fun i => c i < x) : ℝ)

def horizon (b : ℕ) (w : I → ℕ) (c : I → ℝ) (S : Finset I) (x : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..x, rate b w c S u

lemma cost_pos (hb : 0 < b) (w : I → ℕ) (S : Finset I) : 0 < cost b w S :=
  Nat.add_pos_left hb _

lemma cost_mono {U S : Finset I} (h : U ⊆ S) : cost b w U ≤ cost b w S :=
  Nat.add_le_add_left (sum_le_sum_of_subset h) _

lemma cost_insert [DecidableEq I] {S : Finset I} {i : I} (hi : i ∉ S) :
    cost b w (insert i S) = cost b w S + w i := by
  unfold cost
  rw [sum_insert hi, add_left_comm, add_comm]

lemma rate_int (hb : 0 < b) (w : I → ℕ) (c : I → ℝ) (S : Finset I) (x y : ℝ) :
    IntervalIntegrable (rate b w c S) volume x y := by
  have h : Antitone (rate b w c S) := by
    intro a d ad
    apply one_div_le_one_div_of_le (by exact_mod_cast cost_pos hb _ _)
    apply Nat.cast_le.mpr
    apply cost_mono
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans_le ad⟩
  exact h.intervalIntegrable

lemma horizon_mono (hb : 0 < b) {S : Finset I} {x y : ℝ} (xy : x ≤ y) :
    horizon b w c S x ≤ horizon b w c S y := by
  unfold horizon
  rw [← intervalIntegral.integral_add_adjacent_intervals (rate_int hb w c S 0 x)
    (rate_int hb w c S x y)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall xy
    (fun u => one_div_nonneg.mpr (Nat.cast_nonneg _)))

lemma horizon_base (hb : 0 < b) (S : Finset I) {x : ℝ} (hx : 0 ≤ x) :
    x / (cost b w S : ℝ) ≤ horizon b w c S x := by
  let K : ℝ := 1 / (cost b w S : ℝ)
  have cmp : (∫ _ in (0:ℝ)..x, K) ≤ horizon b w c S x := by
    apply intervalIntegral.integral_mono_on hx intervalIntegrable_const (rate_int hb w c S 0 x)
    intro y _
    unfold K rate
    apply one_div_le_one_div_of_le (by exact_mod_cast cost_pos hb _ _)
    exact_mod_cast cost_mono (filter_subset _ S)
  simpa [K,div_eq_mul_inv] using cmp

lemma horizon_last (hb : 0 < b) {S : Finset I} {x y : ℝ}
    (h : ∀ i ∈ S, c i ≤ x) (xy : x ≤ y) :
    horizon b w c S y = horizon b w c S x + (y-x) / (cost b w S : ℝ) := by
  unfold horizon
  rw [← intervalIntegral.integral_add_adjacent_intervals (rate_int hb w c S 0 x)
    (rate_int hb w c S x y)]
  congr 1
  have eq : (∫ u in x..y, rate b w c S u) = ∫ _ in x..y, 1 / (cost b w S : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le xy
    intro v hv
    unfold rate
    rw [filter_true_of_mem (fun i hi => (h i hi).trans_lt hv.1)]
  simpa [div_eq_mul_inv] using eq

lemma horizon_early [DecidableEq I] {i : I} {S : Finset I} {x : ℝ} (hx : 0 ≤ x) (early : x ≤ c i) :
    horizon b w c (insert i S) x = horizon b w c S x := by
  apply intervalIntegral.integral_congr_Ioo_of_le hx
  intro v hv
  unfold rate
  rw [filter_insert, ite_eq_right (not_lt.mpr (hv.2.le.trans early))]

lemma horizon_empty (b : ℕ) (w : I → ℕ) (c : I → ℝ) (x : ℝ) :
    horizon b w c ∅ x = x / (b : ℝ) := by
  simp [horizon,rate,cost,div_eq_mul_inv]

end Star

/-- The numerical bound of Lemma 16, including the positive part. -/
public theorem leaf_increment {A B K L q d N : ℕ} (ha : 0 < A) (hq : 0 < q)
    (db : d ≤ B) (cap : B + L ≤ N) (floors : q ≤ K / B + L / A) :
    (q:ℝ) * d * max 0 (1 - (((N:ℝ) - d) / q) / A) ≤ K := by
  have pa : 0 < (A:ℝ) := by exact_mod_cast ha
  have pq : 0 < (q:ℝ) := by exact_mod_cast hq
  have t : d * q * A ≤ K * A + d * (N - d) := by
    have lower : d * (K / B) ≤ K :=
      (Nat.mul_le_mul_right _ db).trans (Nat.mul_div_le K B)
    have upper : L ≤ N - d := by omega
    calc
      _ ≤ d * (K / B + L / A) * A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ floors)
      _ = d * (K / B) * A + d * (L / A * A) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ lower)
        (Nat.mul_le_mul_left _ ((Nat.div_mul_le_self L A).trans upper))
  have t' := (Nat.cast_le (α := ℝ)).mpr t
  push_cast [Nat.cast_sub (by omega : d ≤ N)] at t'
  rcases le_total 0 (1 - (((N:ℝ) - d) / q) / A) with h|h
  · rw [max_eq_right h]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left t' pq.le]
  · rw [max_eq_left h, mul_zero]
    exact Nat.cast_nonneg K

namespace Star
variable {I : Type*} {b : ℕ} {w : I → ℕ} {c : I → ℝ}

lemma advance {u v c w L : ℝ} (hu : 0 < u) (hl : 0 < L) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (cu : c ≤ u) (inc : w * max 0 (1 - c / u) ≤ v - u) :
    (min u L - c) / L ≤ (v - c) / (L + w) := by
  have pos : 0 ≤ 1 - c / u := sub_nonneg.mpr ((div_le_one hu).mpr cu)
  rw [max_eq_right pos, mul_sub, mul_one, ← mul_div_assoc,
    le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add] at inc
  have hi : (w + u - v)*u ≤ w*c := by
    apply (le_div_iff₀ hu).mp
    linarith
  apply (div_le_div_iff₀ hl (by linarith : 0 < L + w)).mpr
  rcases le_total u L with e|e
  · rw [min_eq_left e]
    have h : u ≤ v := by
      have := mul_le_mul_of_nonneg_left cu hw
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
  · rw [min_eq_right e]
    have ht : w*c / u ≤ w*c / L :=
      div_le_div_of_nonneg_left (mul_nonneg hw hc) hl e
    have : (w + u - v)*L ≤ w*c :=
      (le_div_iff₀ hl).mp (((le_div_iff₀ hu).mpr hi).trans ht)
    nlinarith [mul_nonneg (sub_nonneg.mpr e) hl.le]

lemma past_last [DecidableEq I] (hb : 0 < b) {S : Finset I} {i : I}
    (hi : i ∉ S) (hc : 0 ≤ c i) (h : ∀ j ∈ S, c j ≤ c i)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (inc : (w i:ℝ) * max 0 (1 - c i / u) ≤ v - u)
    (old : 1 ≤ horizon b w c S u) : 1 ≤ horizon b w c (insert i S) v := by
  rcases le_total u (c i) with e|e
  · apply le_trans _ (horizon_mono hb huv)
    rwa [horizon_early hu.le e]
  have all : ∀ j ∈ insert i S, c j ≤ c i := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact le_rfl
    exact h j hj
  have hl : 0 < (cost b w S : ℝ) := by exact_mod_cast cost_pos hb w S
  rw [horizon_last hb all (e.trans huv), horizon_early hc le_rfl, cost_insert hi,
    Nat.cast_add]
  refine le_trans ?_ (add_le_add le_rfl (advance hu hl (Nat.cast_nonneg _) hc e inc))
  rcases le_total u (cost b w S : ℝ) with m|m
  · rw [min_eq_left m]
    rwa [horizon_last hb h e] at old
  rw [min_eq_right m]
  apply le_trans _ (add_le_add (horizon_base hb S hc) le_rfl)
  rw [← add_div,add_sub_cancel,div_self hl.ne']

lemma reach [DecidableEq I] (hb : 0 < b) (hc : ∀ i, 0 ≤ c i) (F : Finset I → ℝ)
    (hf : (b:ℝ) ≤ F ∅) (hm : Monotone F)
    (step : ∀ i S, i ∉ S → (w i:ℝ) * max 0 (1 - c i / F S) ≤ F (insert i S) - F S)
    (S : Finset I) : 1 ≤ horizon b w c S (F S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · rw [horizon_empty]
      exact (one_le_div (by exact_mod_cast hb : 0 < (b:ℝ))).mpr hf
    obtain ⟨i,hi,maxi⟩ := exists_max_image S c ne
    have ini := notMem_erase i S
    have low : 0 < F (S.erase i) :=
      lt_of_lt_of_le (by exact_mod_cast hb : 0 < (b:ℝ)) (hf.trans (hm (empty_subset _)))
    have bound := past_last hb ini (hc i) (fun j hj => maxi j (mem_erase.mp hj).2)
      low (hm (subset_insert i _)) (step i _ ini) (ih _ (erase_ssubset hi))
    rwa [insert_erase hi] at bound

end Star

/-- A winning expanded word satisfies the star integral at its hit budgets.
Columns correspond to positions. Tests are stated on subsets of positions. -/
public theorem star_win {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (q : Option I → Option I → ℕ) (r : Option I → ℕ) (g : Option I → J → ℝ)
    (positive : ∀ i, 0 < q none (some i))
    (cap : ∀ i j, g i j ≤ 1)
    (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (block : ∀ i k, i ≠ k → ∀ V : Finset J, V.card ≤ q i k + 1 →
       (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    let N (i : Option I) := (univ.filter fun w => 0 < g i w).card
    let b (i : Option I) := 1 + r i
    let c (i : I) := ((N (some i):ℝ) - b (some i)) / q none (some i)
    1 ≤ ∫ u in (0:ℝ)..(N none : ℝ),
      1 / ((b none + ∑ i ∈ univ.filter (fun i => c i < u), q none (some i) * b (some i) : ℕ) : ℝ) := by
  intro N b c
  obtain ⟨F,_,low,mono,_,_,bound,floors⟩ := threshold_prefix q r g cap single block hw
  let w (i : I) := q none (some i) * b (some i)
  let L (S : Finset I) := (F none (S.image some) : ℝ)
  have hc (i : I) : 0 ≤ c i := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sub_nonneg.mpr (Nat.cast_le.mpr ((low _ _).trans (bound _)))
  have hb : 0 < b none := Nat.add_pos_left (by decide) _
  have hl : (b none : ℝ) ≤ L ∅ := Nat.cast_le.mpr (low _ _)
  have hm : Monotone L := fun _ _ e =>
    Nat.cast_le.mpr (mono none (image_mono some e))
  have step (i : I) (S : Finset I) (hi : i ∉ S) :
      (w i:ℝ) * max 0 (1 - c i / L S) ≤ L (insert i S) - L S := by
    have floor := floors none (some i) (by simp) (S.image some) ∅
      (by simpa using hi) (by simp)
    have sm := mono (some i) (empty_subset (insert none ∅))
    have room : F (some i) ∅ + (F (some i) (insert none ∅) - F (some i) ∅) ≤ N (some i) := by
      rw [Nat.add_sub_of_le sm]
      exact (mono _ (subset_univ _)).trans (bound _)
    have fp : 0 < F none (S.image some) := hb.trans_le (low _ _)
    have inc := leaf_increment fp (positive i) (low _ _) room floor
    unfold w c L b
    rw [image_insert,Nat.cast_mul]
    rw [Nat.cast_sub (mono _ (subset_insert _ _))] at inc
    exact inc
  have last : L univ ≤ (N none : ℝ) :=
    Nat.cast_le.mpr ((mono none (subset_univ _)).trans (bound _))
  exact (Star.reach hb hc L hl hm step univ).trans (Star.horizon_mono hb last)

#print axioms leaf_increment
#print axioms star_win

namespace Star
variable {I : Type*} {b : ℕ} {w : I → ℕ} {c : I → ℝ}

variable [Fintype I] [DecidableEq I]
def omitCost (b : ℕ) (w : I → ℕ) (i : I) (B : Finset I) : ℝ :=
  if i ∈ B then 0 else cost b w B

lemma add_mass (p f : Finset I → ℝ) (S : Finset I) (x : ℝ) :
    ∑ B, (p B + if B = S then x else 0) * f B = (∑ B, p B * f B) + x * f S := by
  simp [add_mul,ite_mul,sum_add_distrib]

lemma primal (hb : 0 < b) (w : I → ℕ) (hc : ∀ i, 0 ≤ c i)
    (S : Finset I) (x : ℝ) (hx : 0 ≤ x) :
    ∃ p : Finset I → ℝ, (∀ B, 0 ≤ p B) ∧ (∑ B, p B) = horizon b w c S x ∧
      (∑ B, p B * (cost b w B : ℝ)) = x ∧
      ∀ i ∈ S, (∑ B, p B * omitCost b w i B) ≤ c i := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · have bp : (b:ℝ) ≠ 0 := (show 0 < (b:ℝ) by exact_mod_cast hb).ne'
      refine ⟨fun B => if B = ∅ then x / (b:ℝ) else 0,?_,?_,?_,by simp⟩
      · intro B
        dsimp only
        split
        · exact div_nonneg hx (Nat.cast_nonneg _)
        · exact le_rfl
      · simp [horizon_empty]
      · simp [ite_mul,cost,div_mul_cancel₀ x bp]
    obtain ⟨i,hi,maxi⟩ := exists_max_image S c ne
    let u := min x (c i)
    have hu : 0 ≤ u := le_min hx (hc i)
    have ux : u ≤ x := min_le_left _ _
    obtain ⟨p,hp,hp0,hp1,hp2⟩ := ih _ (erase_ssubset hi) u hu
    have below : (∑ B, p B * omitCost b w i B) ≤ c i := by
      apply le_trans _ (hp1.trans_le (min_le_right _ _))
      apply sum_le_sum
      intro B _
      apply mul_le_mul_of_nonneg_left _ (hp _)
      unfold omitCost
      split
      · exact Nat.cast_nonneg _
      · exact le_rfl
    have eq : horizon b w c S x =
        horizon b w c (S.erase i) u + (x-u) / (cost b w S : ℝ) := by
      have hr : horizon b w c S u = horizon b w c (S.erase i) u := by
        conv_lhs => rw [← insert_erase hi]
        exact horizon_early hu (min_le_right _ _)
      rw [← hr]
      rcases le_total x (c i) with e|e
      · simp [u,min_eq_left e]
      · unfold u
        rw [min_eq_right e]
        exact horizon_last hb maxi e
    let z := (x-u) / (cost b w S : ℝ)
    have zp : 0 ≤ z := div_nonneg (sub_nonneg.mpr ux) (Nat.cast_nonneg _)
    refine ⟨fun B => p B + if B = S then z else 0,?_,?_,?_,?_⟩
    · intro B
      exact add_nonneg (hp B) (by split <;> first | exact zp | exact le_rfl)
    · simpa only [mul_one,hp0,eq] using (add_mass p (fun _ => 1) S z)
    · rw [add_mass p (fun B => (cost b w B : ℝ)) S z, hp1]
      have pos : 0 < (cost b w S : ℝ) := by exact_mod_cast cost_pos hb w S
      rw [show z * (cost b w S : ℝ) = x-u from div_mul_cancel₀ _ pos.ne']
      linarith
    · intro j hj
      rw [add_mass p (omitCost b w j) S z, show omitCost b w j S = 0 from ite_eq_left hj,
        mul_zero, add_zero]
      by_cases he : j = i
      · exact he.symm ▸ below
      exact hp2 j (mem_erase.mpr ⟨he,hj⟩)

end Star
namespace Star
variable {I : Type*} [DecidableEq I] {b : ℕ} {w : I → ℕ} {c : I → ℝ}

def charge (q a : I → ℕ) (S B : Finset I) : ℕ :=
  ∑ j ∈ S, if j ∈ B then 0 else q j * a j

def value (q a : I → ℕ) (c : I → ℝ) (S : Finset I) : ℝ :=
  ∑ j ∈ S, (↑(q j * a j) : ℝ) * c j

lemma price_extend {i : I} {S : Finset I} (hi : i ∈ S) (q a : I → ℕ) (c : I → ℝ)
    (R A : ℕ) (B : Finset I) :
    let a' j := if j = i then A else a j * R
    charge q a' S B = (if i ∈ B then 0 else q i * A) + charge q a (S.erase i) (B.erase i) * R ∧
    value q a' c S = (↑(q i * A) : ℝ) * c i + value q a c (S.erase i) * R := by
  intro a'
  constructor
  · unfold charge
    rw [← add_sum_erase S _ hi, sum_mul]
    simp only [a',ite_true]
    congr 1
    apply sum_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    simp [ne,mul_assoc,ite_mul]
  · unfold value
    rw [← add_sum_erase S _ hi,sum_mul]
    simp only [a',ite_true]
    congr 1
    apply sum_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    simp only [ite_eq_right ne, Nat.cast_mul]
    ring

lemma priced_edge (K L M k W Q D X : ℕ) (hb : X ≤ L) (hm : M = L + W)
    (order : K ≤ X * (k + D)) :
    K * (M*Q) ≤ (X+W) * (k*L*Q + D * (M*Q)) := by
  apply le_trans (Nat.mul_le_mul_right _ order)
  rw [hm]
  have : X*(W*k*Q) ≤ L*(W*k*Q) := Nat.mul_le_mul_right _ hb
  nlinarith [Nat.zero_le (W*D*(L+W)*Q)]

lemma priced_last {k K L W Q : ℕ} (ident : k * L = K) (mp : 0 < L+W)
    {x u g t : ℝ} (ha : k*u + t = (K:ℝ) * g) :
    ((k*L*Q : ℕ) : ℝ)*x + (((Q*(k*W) : ℕ) : ℝ)*u + t * (((L+W)*Q:ℕ):ℝ)) =
      ((K*((L+W)*Q):ℕ):ℝ) * (g + (x-u) / ((L+W : ℕ):ℝ)) := by
  have nz : ((L:ℝ)+W) ≠ 0 := (show (0:ℝ) < L+W by exact_mod_cast mp).ne'
  subst K
  push_cast at *
  rw [show t = k * (L:ℝ) * g - k*u by linarith]
  field_simp
  ring

lemma dual (hb : 0 < b) (w : I → ℕ) (hc : ∀ i, 0 ≤ c i) {q : I → ℕ} (hq : ∀ i, 0 < q i)
    (S : Finset I) (x : ℝ) (hx : 0 ≤ x) :
    ∃ (K k : ℕ) (a : I → ℕ), 0 < K ∧
      (∀ B ⊆ S, K ≤ cost b w B * (k + charge q a S B)) ∧
      (k:ℝ)*x + value q a c S = (K:ℝ)*horizon b w c S x ∧
      ((∀ i ∈ S, c i ≤ x) → k * cost b w S = K) := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · refine ⟨b, 1, fun _ => 0, hb, ?_, ?_, ?_⟩
      · intro B hB
        simp [subset_empty.mp hB,cost,charge]
      · have pos : 0 < (b:ℝ) := by exact_mod_cast hb
        simp [horizon_empty,value,mul_div_cancel₀ _ pos.ne']
      · simp [cost]
    obtain ⟨i,hi,maxi⟩ := exists_max_image S c ne
    have restr : ∀ B ⊆ S, B.erase i ⊆ S.erase i :=
      fun _ h => erase_subset_erase i h
    by_cases last : c i ≤ x
    · obtain ⟨K,k,a,hK,order,eq,hk⟩ := ih _ (erase_ssubset hi) _ (hc i)
      let L := cost b w (S.erase i)
      let M := L + w i
      have hM : cost b w S = M := by
        have := cost_insert (b := b) (w := w) (notMem_erase i S)
        rwa [insert_erase hi] at this
      have mp : 0 < M := hM ▸ cost_pos hb w S
      have ident : k * L = K := hk (fun j hj => maxi j (mem_erase.mp hj).2)
      let R := M * q i
      let a' (j : I) := if j = i then k*w i else a j * R
      refine ⟨K * R, k * L * q i, a', Nat.mul_pos hK (Nat.mul_pos mp (hq i)), ?_, ?_, ?_⟩
      · intro B sub
        have bound := order _ (restr B sub)
        unfold a'
        rw [(price_extend hi q a c R (k*w i) B).1]
        by_cases hB : i ∈ B
        · rw [ite_eq_left hB, zero_add]
          have hcB := cost_insert (b := b) (w := w) (notMem_erase i B)
          rw [insert_erase hB] at hcB
          rw [hcB]
          exact priced_edge K L M k (w i) (q i) _ _ (cost_mono (restr B sub)) rfl bound
        · rw [ite_eq_right hB,erase_eq_of_notMem hB]
          rw [erase_eq_of_notMem hB] at bound
          apply le_trans (Nat.mul_le_mul_right R bound)
          unfold R M
          exact le_of_eq (by ring)
      · unfold a'
        have early : horizon b w c S (c i) = horizon b w c (S.erase i) (c i) := by
          conv_lhs => rw [← insert_erase hi]
          exact horizon_early (hc i) le_rfl
        rw [(price_extend hi q a c R (k*w i) ∅).2,horizon_last hb maxi last,early,hM]
        exact priced_last ident mp eq
      · intro _
        rw [hM,← ident]
        unfold R
        ring
    · obtain ⟨K,k,a,hK,order,eq,_⟩ := ih _ (erase_ssubset hi) x hx
      refine ⟨K,k,fun j => if j = i then 0 else a j * 1,hK,?_,?_,?_⟩
      · intro B sub
        rw [(price_extend hi q a c 1 0 B).1]
        simp only [mul_zero,ite_self,zero_add,mul_one]
        exact (order _ (restr B sub)).trans
          (Nat.mul_le_mul_right _ (cost_mono (erase_subset _ _)))
      · have early : horizon b w c S x = horizon b w c (S.erase i) x := by
          conv_lhs => rw [← insert_erase hi]
          exact horizon_early hx (le_of_not_ge last)
        rw [(price_extend hi q a c 1 0 ∅).2,early]
        simpa only [mul_zero,Nat.cast_zero,zero_mul,Nat.cast_one,mul_one,zero_add] using eq
      · exact fun h => (last (h _ hi)).elim

lemma price_average {A : Type*} [Fintype A] {I : Type*} [Fintype I]
    (p : A → ℝ) (hp : ∀ B, 0 ≤ p B) (one : ∑ B, p B = 1)
    (X : A → ℝ) (Z : I → A → ℝ) (u : ℝ) (v : I → ℝ)
    (Xok : ∑ B, p B * X B ≤ u) (Zok : ∀ i, ∑ B, p B * Z i B ≤ v i)
    (k : ℕ) (a : I → ℕ) :
    ∃ B, k * X B + (∑ i, (a i:ℝ) * Z i B) ≤ k * u + ∑ i, (a i:ℝ)*v i := by
  let W (B : A) := k * X B + ∑ i, (a i:ℝ) * Z i B
  let M := k * u + ∑ i, (a i:ℝ)*v i
  have ok : ∑ B, p B * W B ≤ M := by
    unfold W M
    simp only [mul_add,sum_add_distrib,mul_sum]
    rw [sum_comm (s := (univ : Finset A))]
    apply add_le_add
    · simpa only [mul_sum,mul_left_comm] using
        (mul_le_mul_of_nonneg_left Xok (Nat.cast_nonneg (α := ℝ) k))
    · apply sum_le_sum
      intro i _
      simpa only [mul_sum,mul_left_comm] using
        (mul_le_mul_of_nonneg_left (Zok i) (Nat.cast_nonneg (α := ℝ) (a i)))
  have pos : ∃ B, 0 < p B := by
    by_contra! h
    have := sum_nonpos (s := univ) (fun B _ => h B)
    linarith
  obtain ⟨b,pb⟩ := pos
  by_contra! h
  have fail : ∑ B, p B * M < ∑ B, p B * W B := by
    exact sum_lt_sum (fun B _ => mul_le_mul_of_nonneg_left (h B).le (hp B))
      ⟨b,mem_univ _, mul_lt_mul_of_pos_left (h b) pb⟩
  rw [← sum_mul,one,one_mul] at fail
  exact (not_lt.mpr ok) fail

lemma scaled_leaf {d q n : ℕ} (hq : 0 < q) {Y : ℝ}
    (bound : Y ≤ ((n:ℝ)-d)/q) : (d:ℝ)+q*Y ≤ n := by
  have := (le_div_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))).mp bound
  linarith

lemma convert_price [Fintype I] (d q n a : I → ℕ) (hq : ∀ i, 0 < q i)
    (k : ℕ) (B : Finset I) (x Y : ℝ)
    (h : k * Y + (∑ i, (a i:ℝ) * ((d i:ℝ) + q i * (if i ∈ B then 0 else Y))) ≤
         k * x + ∑ i, (a i:ℝ)*n i) :
    Y * (↑(k + charge q a univ B):ℝ) ≤
      k*x + value q a (fun i => ((n i:ℝ) - d i) / q i) univ := by
  have term (i : I) : (a i:ℝ)*((d i:ℝ) + q i * (if i ∈ B then 0 else Y)) =
      a i * (d i:ℝ) + Y * ((if i ∈ B then 0 else q i * a i : ℕ) : ℝ) := by
    split <;> push_cast <;> ring
  have pay (i : I) : ((q i*a i : ℕ):ℝ) * (((n i:ℝ)-d i)/q i) =
      (a i:ℝ)*n i - a i*d i := by
    have pos : (0:ℝ) < q i := by exact_mod_cast hq i
    push_cast
    field_simp
  unfold charge value
  simp only [term,sum_add_distrib,← mul_sum] at h
  simp only [Nat.cast_add, Nat.cast_sum, pay, sum_sub_distrib]
  linarith

end Star

/-- Theorem 15. B consists of the leaves before the center. Every such
subset is realized by an order, and ordering inside either side does not
change any cost. The three criteria are expected budgets, arbitrary
integer prices, and the integral reaching one. -/
public theorem star_criterion {I : Type*} [Fintype I] [DecidableEq I]
    (b n : ℕ) (d q N : I → ℕ) (hb : 0 < b) (hq : ∀ i, 0 < q i) (hn : ∀ i, d i ≤ N i) :
    let w (i : I) := q i * d i
    let c (i : I) := ((N i:ℝ) - d i) / q i
    let X (B : Finset I) := ((b + ∑ i ∈ B, w i : ℕ) : ℝ)
    let Z (i : I) (B : Finset I) := (d i:ℝ) + q i * (if i ∈ B then 0 else X B)
    let mixture := ∃ p : Finset I → ℝ, (∀ B, 0 ≤ p B) ∧ (∑ B, p B) = 1 ∧
      (∑ B, p B * X B) ≤ n ∧ ∀ i, (∑ B, p B * Z i B) ≤ N i
    let priced := ∀ (k : ℕ) (a : I → ℕ), ∃ B : Finset I,
      k * X B + (∑ i, (a i:ℝ) * Z i B) ≤ k * (n:ℝ) + ∑ i, (a i:ℝ) * N i
    let criterion := 1 ≤ ∫ u in (0:ℝ)..(n:ℝ), 1 / X (univ.filter fun i => c i < u)
    (mixture ↔ priced) ∧ (priced ↔ criterion) := by
  intro w c X Z mixture priced criterion
  have hc (i : I) : 0 ≤ c i :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hn i))) (Nat.cast_nonneg _)
  let H := Star.horizon b w c univ (n:ℝ)
  have mtop : mixture → priced := by
    rintro ⟨p,hp,one,hx,hz⟩
    exact Star.price_average p hp one X Z _ _ hx hz
  have ptoi : priced → criterion := by
    intro hp
    obtain ⟨K,k,a,hK,order,eq,_⟩ :=
      Star.dual hb w hc hq univ (n:ℝ) (Nat.cast_nonneg _)
    obtain ⟨B,hB⟩ := hp k a
    have le := Star.convert_price d q N a hq k B (n:ℝ) (X B) hB
    have lower : (K:ℝ) ≤ X B * (↑(k + Star.charge q a univ B):ℝ) := by
      unfold X
      exact_mod_cast order B (subset_univ B)
    have high : (K:ℝ) ≤ K * H := (lower.trans le).trans_eq eq
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact high)
      (by exact_mod_cast hK : 0 < (K:ℝ))
  have itom : criterion → mixture := by
    intro ht
    have hH : 1 ≤ H := ht
    have pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
    obtain ⟨p,hp,sum,cost,leaves⟩ :=
      Star.primal hb w hc univ (n:ℝ) (Nat.cast_nonneg _)
    change ∑ B, p B = H at sum
    let u (B : Finset I) := p B / H
    have hu : ∑ B, u B = 1 := by unfold u; rw [← Finset.sum_div,sum,div_self pos.ne']
    have shrink (f : Finset I → ℝ) (nf : ∀ B, 0 ≤ f B) :
        ∑ B, u B * f B ≤ ∑ B, p B * f B :=
      sum_le_sum fun B _ => mul_le_mul_of_nonneg_right (div_le_self (hp B) hH) (nf B)
    refine ⟨u,fun B => div_nonneg (hp B) pos.le,hu,?_,?_⟩
    · exact (shrink X (fun _ => Nat.cast_nonneg _)).trans_eq cost
    intro i
    let L := Star.omitCost b w i
    have nl (B) : 0 ≤ L B := by
      unfold L Star.omitCost
      split
      · exact le_rfl
      exact Nat.cast_nonneg _
    have hl : (∑ B, u B * L B) ≤ c i := (shrink L nl).trans (leaves i (mem_univ _))
    have mul (B) : u B * Z i B = u B * (d i:ℝ) + q i * (u B * L B) := by
      change u B * ((d i:ℝ) + q i * L B) = _
      ring
    simp only [mul,sum_add_distrib,← sum_mul,← mul_sum,hu,one_mul]
    exact Star.scaled_leaf (hq i) hl
  exact ⟨⟨mtop,itom ∘ ptoi⟩,⟨ptoi,mtop ∘ itom⟩⟩

#print axioms star_criterion
namespace Star
end Star

/-- Any chosen star inside a larger graph inherits this order bound after
a fixed set of other vertices has already contributed its losses.
S and T in the floor hypothesis can be different. -/
public theorem residual_star {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (q : V → V → ℕ) (F : V → Finset V → ℕ)
    (positive : ∀ i S, 0 < F i S) (mono : ∀ i, Monotone (F i))
    (floors : ∀ i j, i ≠ j → ∀ S T : Finset V, j ∉ S → i ∉ T →
        q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S)
    (v : V) (leaf : I → V) (distinct : Function.Injective leaf) (ne : ∀ i, v ≠ leaf i)
    (hq : ∀ i, 0 < q v (leaf i)) (P : Finset V) (hv : v ∉ P) (hl : ∀ i, leaf i ∉ P) :
    let X (B : Finset I) := ((F v P + ∑ i ∈ B, q v (leaf i) * F (leaf i) P : ℕ) : ℝ)
    let Z (i : I) (B : Finset I) :=
      (F (leaf i) P:ℝ) + q v (leaf i) * (if i ∈ B then 0 else X B)
    ∃ p : Finset I → ℝ, (∀ B, 0 ≤ p B) ∧ (∑ B, p B) = 1 ∧
      (∑ B, p B * X B) ≤ F v (P ∪ univ.image leaf) ∧
      ∀ i, (∑ B, p B * Z i B) ≤ F (leaf i) (insert v P) := by
  intro X Z
  let d (i : I) := F (leaf i) P
  let N (i : I) := F (leaf i) (insert v P)
  let Q (i : I) := q v (leaf i)
  let w (i : I) := Q i * d i
  let c (i : I) := ((N i:ℝ) - d i) / Q i
  let A (S : Finset I) := P ∪ S.image leaf
  let L (S : Finset I) := (F v (A S) : ℝ)
  have room (i : I) : d i ≤ N i := mono _ (subset_insert _ _)
  have hc (i : I) : 0 ≤ c i :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (room i))) (Nat.cast_nonneg _)
  have am : Monotone A := fun _ _ e => union_subset_union (Subset.refl P) (image_mono leaf e)
  have hm : Monotone L := fun _ _ e => Nat.cast_le.mpr (mono _ (am e))
  have step (i : I) (S : Finset I) (hi : i ∉ S) :
      (w i:ℝ) * max 0 (1 - c i / L S) ≤ L (insert i S) - L S := by
    have out : leaf i ∉ A S := by
      intro h
      rcases mem_union.mp h with h|h
      · exact hl i h
      obtain ⟨j,hj,e⟩ := mem_image.mp h
      exact hi (distinct e ▸ hj)
    have fl := floors _ _ (ne i) _ _ out hv
    have ic := leaf_increment (positive v (A S)) (hq i) (le_refl (d i))
      ((Nat.add_sub_of_le (room i)).le) fl
    unfold w c L Q
    rw [show A (insert i S) = insert (leaf i) (A S) by simp [A], Nat.cast_mul]
    rw [Nat.cast_sub (mono v (subset_insert _ _))] at ic
    exact ic
  have low : (F v P : ℝ) ≤ L ∅ := Nat.cast_le.mpr (mono v subset_union_left)
  have bound := Star.reach (positive v P) hc L low hm step univ
  have rules := star_criterion (F v P) (F v (A univ)) d Q N (positive v P) hq room
  exact rules.1.mpr (rules.2.mpr bound)

#print axioms residual_star
namespace Star


end Star
end Graviterra.Delay
end

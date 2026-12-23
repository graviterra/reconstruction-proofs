module
public import TetraStereo.Replication.Bounds
public import TetraStereo.Cuts
public import TetraStereo.Threshold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Graviterra · The prefix form of universal integer delay
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

We expand words into positions. Legality is tested on every multiset of positions.
A fixed graph satisfies the prefix assertion precisely when every legal word
on that graph admits an order law within its full hit counts.
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]

def Law (G : Graph I) (r : I → ℕ) (t : I → ℝ) : Prop :=
  ∃ (A : Type u) (_fa : Fintype A) (p : A → ℝ) (f : A → I → ℕ),
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∀ a, Function.Injective (f a)) ∧
    ∀ i, (∑ a, p a * loaded G r (f a) i) ≤ t i

def P (g : I → J → ℝ) (i : I) : Finset J := univ.filter fun j => 0 < g i j

def debit (g : I → J → ℝ) (i k : I) :=
  if i = k then (0:ℝ) else -(∑ j ∈ P g k, g i j)

def D (g : I → J → ℝ) (r : I → ℕ) (i : I) (S : Finset I) :=
  (r i : ℝ) + ∑ k ∈ S, debit g i k

def Budget (g : I → J → ℝ) (r : I → ℕ) (S : Finset I) (t : I → ℕ) : Prop :=
  ∀ i, (∃ U ⊆ P g i, U.card = t i ∧ D g r i S < ∑ j ∈ U, g i j) ∧
    ∀ U ⊆ P g i, U.card < t i → ∑ j ∈ U, g i j ≤ D g r i S

def Assertion (G : Graph I) : Prop :=
  ∀ (J : Type v) [Fintype J] (g : I → J → ℝ) (r : I → ℕ), Legal G g →
    (∀ i, (r i:ℝ) < ∑ j, g i j) → ∀ t, Budget g r univ t →
    Law G r (fun i => t i)

def HitLaw (G : Graph I) : Prop :=
  ∀ (J : Type v) [Fintype J] (g : I → J → ℝ) (r : I → ℕ), Legal G g →
    ∀ W : Finset J, (∀ i, (r i:ℝ) < ∑ j ∈ W, g i j) →
    Law G r (fun i => ((W.filter fun j => 0 < g i j).card : ℝ))

theorem Law.mono {G : Graph I} {r : I → ℕ} {t s : I → ℝ}
    (h : Law G r t) (le : t ≤ s) : Law G r s := by
  obtain ⟨A,inst,p,f,np,mass,inj,cost⟩ := h
  exact ⟨A,inst,p,f,np,mass,inj,fun i => (cost i).trans (le i)⟩

theorem recurrence (G : Graph I) (r : I → ℕ) (f : I → ℕ) (i : I) :
    (loaded G r f i : ℝ) = (1 + (r i:ℝ)) +
      ∑ j, if f j < f i then (G.q i j:ℝ) * loaded G r f j else 0 := by
  rw [loaded]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sum,dite_eq_ite,Nat.cast_ite,
    Nat.cast_mul,Nat.cast_zero]

private def Types (I : Type u) :=
  {B : I → I → Bool // ∃ f : I → ℕ, Function.Injective f ∧
    ∀ i j, B i j = decide (f i < f j)}

theorem separator {G : Graph I} {r : I → ℕ} {t : I → ℝ}
    (nt : ∀ i, 0 ≤ t i) (fails : ¬ Law G r t) :
    ∃ c : I → ℕ, ∀ f : I → ℕ, Function.Injective f →
      (∑ i, (c i:ℝ) * t i) < ∑ i, (c i:ℝ) * loaded G r f i := by
  classical
  let A := Types I
  let : Fintype A := by unfold A Types; infer_instance
  let rank (f : I → ℕ) (hf : Function.Injective f) : A :=
    ⟨fun i j => decide (f i < f j),f,hf,fun _ _ => rfl⟩
  let : Nonempty A := ⟨rank (fun i => ((Fintype.equivFin I) i).val)
    (Fin.val_injective.comp (Fintype.equivFin I).injective)⟩
  choose f inj comp using fun a : A => a.property
  let X (a : A) (i : I) : ℝ := loaded G r (f a) i
  have nx (a i) : 0 ≤ X a i := Nat.cast_nonneg _
  obtain ⟨c,sep,_⟩ := cut_separator X t nx nt (by
    rintro ⟨p,hp,mass,cost⟩
    exact fails ⟨A,inferInstance,p,f,hp,mass,inj,cost⟩)
  refine ⟨c,?_⟩
  intro g hg
  let a := rank g hg
  have h (k i) : f a k < f a i ↔ g k < g i := by
    have ee : decide (g k < g i) = decide (f a k < f a i) := comp a k i
    simpa using congrArg (· = true) ee.symm
  have eq (i : I) : loaded G r (f a) i = loaded G r g i := by
    induction i using (measure g).wf.induction with
    | h i ih =>
      rw [loaded]
      conv_rhs => rw [loaded]
      congr 1
      apply sum_congr rfl
      intro k _
      by_cases e : g k < g i
      · simp only [dite_eq_left e, dite_eq_left ((h k i).mpr e), ih k e]
      · simp only [dite_eq_right e, dite_eq_right (mt (h k i).mp e)]
  simpa only [X,eq] using sep a

theorem cheaper {G : Graph I} {r : I → ℕ} {t : I → ℝ} (h : Law G r t) (c : I → ℕ) :
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, (c i : ℝ) * loaded G r f i) ≤ ∑ i, (c i:ℝ) * t i := by
  obtain ⟨A,inst,p,f,np,mass,inj,cost⟩ := h
  by_contra! bad
  obtain ⟨a,ha⟩ : ∃ a, 0 < p a := by
    by_contra! hn
    exact not_le_of_gt zero_lt_one (mass ▸ sum_nonpos (s:=univ) (fun i _ => hn i) : (1:ℝ) ≤ 0)
  have h : ∑ a, p a * (∑ i, (c i:ℝ) * t i) <
      ∑ a, p a * (∑ i, (c i:ℝ) * loaded G r (f a) i) :=
    sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (bad _ (inj a)).le (np _))
      ⟨a,mem_univ _,mul_lt_mul_of_pos_left (bad _ (inj a)) ha⟩
  rw [← sum_mul,mass,one_mul] at h
  apply h.not_ge
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => by
    simpa only [mul_sum,mul_left_comm] using
      mul_le_mul_of_nonneg_left (cost i) (Nat.cast_nonneg (α:=ℝ) (c i))
omit [Fintype I] in
theorem legal_subsets {G : Graph I} {g : I → J → ℝ} (leg : Legal G g)
    (i k) (ne : i ≠ k) (V : Finset J) (h : V.card ≤ G.q i k + 1) :
    (∑ j ∈ V, g i j) ≤ 0 ∨ (∑ j ∈ V, g k j) ≤ 0 := by
  let w (j : J) := if j ∈ V then 1 else (0:ℕ)
  have l : ∑ j, w j = V.card := by
    simp [w]
  simpa [w,← sum_filter] using leg.block i k ne w (l.trans_le h)

theorem budget_exists {G : Graph I} {g : I → J → ℝ} {r : I → ℕ} (leg : Legal G g)
    (wins : ∀ i, (r i:ℝ) < ∑ j, g i j) :
    ∃ F : I → Finset I → ℕ,
      (∀ S, Budget g r S (fun i => F i S)) ∧ (∀ i S, 1 + r i ≤ F i S) ∧
      (∀ i, Monotone (F i)) ∧ (∀ i, F i univ ≤ (P g i).card) := by
  obtain ⟨F,hF,base,mono,_,_,cap,_⟩ :=
    threshold_prefix G.q r g leg.cap leg.single (legal_subsets leg) wins
  exact ⟨F,fun S i => hF i S,base,mono,cap⟩

omit [Fintype I] in
theorem debit_nonneg {G : Graph I} {g : I → J → ℝ} (leg : Legal G g) (i k) :
    0 ≤ debit g i k := by
  unfold debit
  split
  · exact le_rfl
  · rename_i h
    exact neg_nonneg.mpr (sum_nonpos fun j hj => le_of_not_gt fun t =>
      h (leg.single _ _ j t (mem_filter.mp hj).2))

omit [Fintype I] in
theorem debit_trim {G : Graph I} {g : I → J → ℝ} (leg : Legal G g) {i k}
    (ne : i ≠ k) {U : Finset J} (sub : U ⊆ P g k) :
    -(∑ j ∈ U, g i j) ≤ debit g i k := by
  have hn : (∑ j ∈ P g k \ U, g i j) ≤ 0 :=
    sum_nonpos fun j hj => le_of_not_gt fun t =>
      ne (leg.single _ _ j t (mem_filter.mp (mem_sdiff.mp hj).1).2)
  rw [debit,ite_eq_right ne,neg_le_neg_iff]
  linarith [sum_sdiff (f := g i) sub]

theorem trim_hits {G : Graph I} {g : I → J → ℝ} {r : I → ℕ}
    {t : I → ℕ} (leg : Legal G g) (h : Budget g r univ t) :
    ∃ W : Finset J, (∀ i, (r i:ℝ) < ∑ j ∈ W, g i j) ∧
      ∀ i, (W.filter fun j => 0 < g i j).card = t i := by
  choose U sub count gain using fun i => (h i).1
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint U := by
    intro i _ k _ ne
    exact disjoint_left.mpr fun j hi hk =>
      ne (leg.single i k j (mem_filter.mp (sub i hi)).2 (mem_filter.mp (sub k hk)).2)
  refine ⟨univ.biUnion U,?_,?_⟩
  · intro i
    rw [sum_biUnion dis,←add_sum_erase _ _ (mem_univ i)]
    have b : ∑ k ∈ univ.erase i, -(∑ j ∈ U k, g i j) ≤ ∑ k, debit g i k :=
      (sum_le_sum fun k hk => debit_trim leg (mem_erase.mp hk).1.symm (sub k)).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset i _) fun k _ _ => debit_nonneg leg _ _)
    rw [sum_neg_distrib] at b
    have z := gain i
    unfold D at z
    linarith
  · intro i
    rw [← count i]
    congr 1
    ext j
    rw [mem_filter]
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp h1
      exact (leg.single i k j h2 (mem_filter.mp (sub k hk)).2).symm ▸ hk
    · intro hj
      exact ⟨mem_biUnion.mpr ⟨i,mem_univ _,hj⟩,(mem_filter.mp (sub i hj)).2⟩

theorem assertion_iff (G : Graph I) : Assertion.{u,v} G ↔ HitLaw.{u,v} G := by
  constructor
  · intro h J inst g r leg W win
    let z := fun i j => if j ∈ W then g i j else 0
    have legal : Legal G z := by
      refine ⟨?_,?_,?_⟩
      · intro i j
        by_cases hj : j ∈ W
        · simpa [z,hj] using leg.cap i j
        simp [z,hj]
      · intro i k j hi hk
        by_cases hj : j ∈ W
        · exact leg.single i k j (by simpa [z,hj] using hi) (by simpa [z,hj] using hk)
        simp [z,hj] at hi
      intro i k ne w len
      let v := fun j => if j ∈ W then w j else 0
      have l : ∑ j, v j ≤ ∑ j, w j := sum_le_sum fun j _ => by
        unfold v
        split <;> simp
      simpa [v,z,ite_mul] using leg.block _ _ ne v (l.trans len)
    have wz (i) : (r i:ℝ) < ∑ j, z i j := by
      simpa [z,←sum_filter] using win i
    obtain ⟨F,hF,_,_,bd⟩ := budget_exists legal wz
    apply (h J z r legal wz _ (hF univ)).mono
    intro i
    apply Nat.cast_le.mpr
    have eq : P z i = W.filter (fun j => 0 < g i j) := by
      ext j
      by_cases hj : j ∈ W <;> simp [P,z,hj]
    rw [←eq]
    exact bd _
  intro h J inst g r leg _ t ht
  obtain ⟨W,win,eq⟩ := trim_hits leg ht
  simpa only [eq] using h J g r leg W win
theorem universal_iff :
    (∀ (V : Type u) [Fintype V] (G : Graph V), Assertion.{u,v} G) ↔
      OrderLower.{u,v} := by
  rw [order_iff_priced]
  constructor
  · intro all V J fV fJ G r c g leg w win
    let B := Σ j, Fin (w j)
    let z : V → B → ℝ := fun i j => g i j.1
    have legal : Legal G z := by
      refine ⟨fun i j => leg.cap _ _,fun i k j => leg.single i k j.1,?_⟩
      intro i k ne v len
      let y : J → ℕ := fun j => ∑ a, v ⟨j,a⟩
      have e : ∑ j, y j = ∑ b, v b := (Fintype.sum_sigma v).symm
      simpa only [B,z,y,Fintype.sum_sigma,Nat.cast_sum,mul_sum] using
        leg.block _ _ ne y (e.trans_le len)
    have wz (i) : (r i:ℝ) < ∑ j, z i j := by
      simpa [B,z,Fintype.sum_sigma,mul_comm] using win i
    have hit (i) : (univ.filter fun j => 0 < z i j).card = hits g w i := by
      rw [card_eq_sum_ones,sum_filter,Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      by_cases h : 0 < g i j <;> simp [z,h]
    have h := (assertion_iff G).mp (all V G) B z r legal univ wz
    simp only [hit] at h
    obtain ⟨f,hf,le⟩ := cheaper h c
    exact ⟨f,hf,by exact_mod_cast le⟩
  intro prices V fV G
  apply (assertion_iff G).mpr
  intro J fJ g r leg W win
  by_contra bad
  obtain ⟨c,sep⟩ := separator (fun _ => Nat.cast_nonneg _) bad
  let w : J → ℕ := fun j => if j ∈ W then 1 else 0
  have hw (i) : (r i:ℝ) < ∑ j, g i j * (w j:ℝ) := by
    simpa [w,←sum_filter] using win i
  obtain ⟨f,hf,le⟩ := prices V J G r c g leg w hw
  have hit (i) : hits g w i = (W.filter fun j => 0 < g i j).card := by
    rw [hits,card_eq_sum_ones,sum_filter,←show univ.filter (fun j => j ∈ W) = W by ext; simp,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : 0 < g i j <;> simp [w,h]
  simp only [hit] at le
  exact (sep f hf).not_ge (by exact_mod_cast le)

#print axioms assertion_iff
#print axioms universal_iff

end Graviterra.Delay.Prefix

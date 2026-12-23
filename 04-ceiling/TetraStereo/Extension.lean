module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# One more probe and one more independent first win

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The construction works in the signed lattice and then changes to
positive physical coordinates. The designated first and last coordinates
allow the construction to be repeated without changing the winning time.
-/

noncomputable section
namespace Graviterra.Extension
open Finset

namespace Lift
variable {I A W : Type} [Fintype I] [DecidableEq I] (s l : I) (T : ℤ)

abbrev Vec (I : Type) := I → ℤ
abbrev Pair (I : Type) := (I → ℤ) × ℤ
abbrev Proper (I : Type) [Fintype I] := {S : Finset I // S ≠ univ}

def bit (U : Finset I) (i : I) : ℤ := if i ∈ U then 1 else 0

def physical (x : Pair I) : Vec (Option I)
  | none => x.1 s + 2*x.2
  | some i => if i = l then x.1 l - x.1 s + (T - 2*Fintype.card I - 1)*x.2
              else x.1 i + x.2

def height (y : Vec (Option I)) : ℤ := y none - y (some s)

def unpack : Vec (Option I) →ₗ[ℤ] Pair I where
  toFun y := (fun i => if i = l then y (some l) + y (some s) -
      (T - 2*Fintype.card I) * height s y else y (some i) - height s y, height s y)
  map_add' y z := by
    apply Prod.ext
    · funext i
      simp only [height,Prod.fst_add,Pi.add_apply]
      split <;> ring
    · simp only [height,Prod.snd_add,Pi.add_apply]
      ring
  map_smul' a y := by
    apply Prod.ext
    · funext i
      simp only [RingHom.id_apply,height,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
      split <;> ring
    · simp only [RingHom.id_apply,height,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
      ring

lemma back (ne : s ≠ l) (x : Pair I) :
    unpack s l T (physical s l T x) = x := by
  have h : height s (physical s l T x) = x.2 := by
    simp [height,physical,ne]
    ring
  apply Prod.ext
  · funext i
    simp only [unpack,LinearMap.coe_mk,AddHom.coe_mk,h,physical,ite_true,ite_eq_right ne]
    by_cases e : i = l <;> simp [e]
    ring
  · exact h

lemma forth (ne : s ≠ l) (y : Vec (Option I)) :
    physical s l T (unpack s l T y) = y := by
  funext i
  cases i with
  | none => simp [physical,unpack,height,ne];ring
  | some i =>
    by_cases h : i = l <;> simp [physical,unpack,height,ne,h]; ring

def cost (x : Pair I) : ℤ := (∑ i, x.1 i) + (T - Fintype.card I)*x.2

lemma total (x : Pair I) : ∑ i, physical s l T x i = cost T x := by
  have id (i : I) : physical s l T x (some i) = x.1 i + x.2 +
      if i = l then (-x.1 s + (T-2*Fintype.card I-2)*x.2) else 0 := by
    by_cases e : i = l <;> simp [physical,e]; ring
  rw [Fintype.sum_option]
  simp only [id,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  simp [physical,cost]
  ring

lemma old (ne : s ≠ l) (k : ℕ) (p : Vec I) (hp : ∀ i, 0 < p i)
    (hl : ((k:ℤ)+1)*p s < p l) :
    (∀ i, 0 < physical s l T (p,0) i) ∧
    (k:ℤ) * physical s l T (p,0) (some s) < physical s l T (p,0) (some l) := by
  have nk := mul_nonneg (Int.natCast_nonneg k) (hp s).le
  constructor
  · intro i
    cases i with
    | none => simpa [physical] using hp s
    | some i =>
      by_cases h : i = l
      · simp [physical,h]
        linarith
      · simpa [physical,h] using hp i
  · simp [physical,ne]
    linarith

lemma cube (ne : s ≠ l) (k : ℕ) (big : 2*((Fintype.card I : ℤ)+k+1) < T) (U : Finset I) :
    (∀ i, 0 < physical s l T (bit U,1) i) ∧
    (k:ℤ) * physical s l T (bit U,1) (some s) < physical s l T (bit U,1) (some l) := by
  have b (i) : 0 ≤ bit U i ∧ bit U i ≤ 1 := by unfold bit;split <;> omega
  have hi : 2 * (k:ℤ) < physical s l T (bit U,1) (some l) := by
    simp [physical]
    linarith [(b l).1,(b s).2]
  constructor
  · intro i
    cases i with
    | none => simp [physical]; linarith [(b s).1]
    | some i =>
      by_cases h : i = l
      · rw [h]; omega
      · simp [physical,h];linarith [(b i).1]
  · refine lt_of_le_of_lt ?_ hi
    rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    simp [physical,ne]
    linarith [(b s).2]

def newWin (q : W → Vec I) (w : Option W) : Pair I :=
  w.elim (bit univ,1) (fun a => (q a,0))

lemma rank [Fintype W] (ne : s ≠ l) (q : W → Vec I)
    (ind : LinearIndependent ℝ (fun w i => (q w i : ℝ))) :
    LinearIndependent ℝ
      (fun w i => (physical s l T (newWin q w) i : ℝ)) := by
  rw [Fintype.linearIndependent_iff] at ind ⊢
  intro c eq
  have a := congrFun eq none
  have b := congrFun eq (some s)
  simp [Fintype.sum_option,Finset.sum_apply,newWin,physical,bit,ne] at a b
  have z : c none = 0 := by linarith
  have e (j : I) := congrFun eq (some j)
  have oldZero (i : I) (h : i ≠ l) : ∑ w, c (some w) * (q w i : ℝ) = 0 := by
    simpa [Fintype.sum_option,Finset.sum_apply,newWin,physical,z,h] using e i
  have oldLast : ∑ w, c (some w) * (q w l : ℝ) = 0 := by
    have d := e l
    simp [Fintype.sum_option,Finset.sum_apply,newWin,physical,z,mul_sub,sum_sub_distrib,
      oldZero s ne] at d
    exact d
  have oldEq : ∑ w, c (some w) • (fun i => (q w i : ℝ)) = 0 := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    by_cases h : i = l
    · rwa [h]
    exact oldZero _ h
  rintro (_|w)
  · exact z
  exact ind _ oldEq w


def slope (g : Vec I →ₗ[ℤ] ℤ) (q : Vec I) :=
  1 + max (g q) (∑ i, max 0 (-g (Pi.single i 1)))

def extend (g : Vec I →ₗ[ℤ] ℤ) (q : Vec I) : Pair I →ₗ[ℤ] ℤ where
  toFun x := g x.1 + slope g q * x.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add];ring
  map_smul' a x := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,RingHom.id_apply];ring

lemma over (g : Vec I →ₗ[ℤ] ℤ) (q : Vec I) : g q < slope g q := by
  unfold slope
  omega

lemma corner (g : Vec I →ₗ[ℤ] ℤ) (q : Vec I) (U : Finset I) :
    0 < extend g q (bit U,1) := by
  have expand : bit U = ∑ i ∈ U, Pi.single i (1:ℤ) := by
    funext j
    simp [bit,Finset.sum_apply,Pi.single_apply]
  have neg : -g (bit U) ≤ ∑ i, max 0 (-g (Pi.single i 1)) := by
    rw [expand,map_sum,←sum_neg_distrib]
    exact le_trans (sum_le_sum (fun i _ => le_max_right (0:ℤ) (-g (Pi.single i 1))))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left _ _))
  change 0 < g (bit U) + slope g q * 1
  unfold slope
  omega

def row (S : Finset I) : Pair I →ₗ[ℤ] ℤ where
  toFun x := T * (∑ j ∈ Sᶜ, x.1 j) + ∑ j ∈ S, (x.2 - x.1 j)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,
      show ∀ a b c d : ℤ, a+b-(c+d)=(a-c)+(b-d) by intros;ring,sum_add_distrib]
    ring
  map_smul' a x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,←mul_sub,←mul_sum]
    ring

lemma private_bit (S : Finset I) : row T S (bit S,1) = 0 := by
  have a : ∑ j ∈ Sᶜ, bit S j = 0 := sum_eq_zero (fun j hj => by simp [bit,mem_compl.mp hj])
  have b : ∑ j ∈ S, (1 - bit S j) = 0 :=
    sum_eq_zero (fun j hj => by simp [bit,hj])
  change T * (∑ j ∈ Sᶜ, bit S j) + (∑ j ∈ S, (1 - bit S j)) = 0
  rw [a,b,mul_zero,add_zero]

lemma strict_bit (pos : 0 < T) (S U : Finset I) (diff : S ≠ U) :
    0 < row T S (bit U,1) := by
  have a (j) (_ : j ∈ Sᶜ) : 0 ≤ bit U j := by unfold bit; split <;> omega
  have b (j) (_ : j ∈ S) : 0 ≤ 1 - bit U j := by unfold bit; split <;> omega
  change 0 < T * (∑ j ∈ Sᶜ, bit U j) + (∑ j ∈ S, (1 - bit U j))
  by_cases sub : S ⊆ U
  · obtain ⟨j,hj,nj⟩ := not_subset.mp (show ¬U ⊆ S from fun h => diff (Subset.antisymm sub h))
    exact add_pos_of_pos_of_nonneg (mul_pos pos
      (sum_pos' a ⟨j,mem_compl.mpr nj,by simp [bit,hj]⟩)) (sum_nonneg b)
  obtain ⟨j,hj,nj⟩ := not_subset.mp sub
  exact add_pos_of_nonneg_of_pos (mul_nonneg pos.le (sum_nonneg a))
    (sum_pos' b ⟨j,hj,by simp [bit,nj]⟩)

lemma strict_old (pos : 0 < T) (S : Proper I) (p : Vec I)
    (pp : ∀ i, 0 < p i) (bound : ∑ i, p i ≤ T) : 0 < row T S.val (p,0) := by
  have ext : S.valᶜ.Nonempty := by
    by_contra! h
    exact S.property (by simpa using congrArg (fun V : Finset I => Vᶜ) h)
  have cp : (1:ℤ) ≤ ∑ j ∈ S.valᶜ, p j := sum_pos (fun i _ => pp i) ext
  have money := mul_le_mul_of_nonneg_left cp pos.le
  have split := sum_add_sum_compl S.val p
  change 0 < T * (∑ j ∈ S.valᶜ, p j) + (∑ j ∈ S.val, (0 - p j))
  simp only [zero_sub,sum_neg_distrib]
  linarith

def gain (g : A → Vec I →ₗ[ℤ] ℤ) (q : Vec I) (i : A ⊕ Proper I) : Pair I →ₗ[ℤ] ℤ :=
  i.elim (fun a => extend (g a) q) (fun S => row T S.val)

def newContact (v : A → Vec I) (i : A ⊕ Proper I) : Pair I :=
  i.elim (fun a => (v a,0)) (fun S => (bit S.val,1))

lemma private_zero (g : A → Vec I →ₗ[ℤ] ℤ) (q : Vec I)
    (v : A → Vec I) (zero : ∀ a, g a (v a) = 0) (i : A ⊕ Proper I) :
    gain T g q i (newContact v i) = 0 := by
  cases i with
  | inl a => simp [gain,newContact,extend,zero]
  | inr S => exact private_bit T _

lemma private_pos (pos : 0 < T) (g : A → Vec I →ₗ[ℤ] ℤ) (q : Vec I)
    (v : A → Vec I) (vp : ∀ a i, 0 < v a i) (totalV : ∀ a, ∑ i, v a i < T)
    (priv : ∀ a b, a ≠ b → 0 < g a (v b))
    (i j : A ⊕ Proper I) (h : i ≠ j) :
    0 < gain T g q i (newContact v j) := by
  rcases i with a|U <;> rcases j with b|V
  · simpa [gain,newContact,extend] using priv a b (fun e => h (by rw [e]))
  · exact corner _ _ _
  · exact strict_old T pos U (v b) (vp b) (totalV b).le
  · exact strict_bit T pos _ _ (fun e => h (congrArg Sum.inr (Subtype.ext e)))

lemma win (pos : 0 < T) (g : A → Vec I →ₗ[ℤ] ℤ) (q₀ : Vec I)
    (q : W → Vec I) (qp : ∀ w i, 0 < q w i) (totalQ : ∀ w, ∑ i, q w i = T)
    (wins : ∀ a w, 0 < g a (q w)) (i : A ⊕ Proper I) (w : Option W) :
    0 < gain T g q₀ i (newWin q w) := by
  rcases i with a|U <;> rcases w with _|w
  · exact corner _ _ _
  · simpa [gain,newWin,extend] using wins a w
  · exact strict_bit T pos U.val univ U.property
  · exact strict_old T pos U (q w) (qp w) (totalQ w).le

lemma bit_cost (U : Finset I) :
    cost T (bit U,1) = U.card + (T - Fintype.card I) := by
  simp [cost,bit]


lemma exclude (nn : 0 < Fintype.card I) (large : 2*(Fintype.card I:ℤ) < T)
    (g : A → Vec I →ₗ[ℤ] ℤ) (q : W → Vec I) (w₀ : W)
    (totalQ : ∀ w, ∑ i, q w i = T)
    (only : ∀ p : Vec I, (∑ i, p i) ≤ T → (∀ a, 0 < g a p) → ∃ w, p = q w)
    (x : Pair I) (budget : cost T x ≤ T)
    (wins : ∀ a, 0 < gain T g (q w₀) a x) :
    ∃ w, x = newWin q w := by
  obtain ⟨p,h⟩ := x
  change (∑ i, p i) + (T - Fintype.card I)*h ≤ T at budget
  have oldWins (a) : 0 < g a p + slope (g a) (q w₀) * h := wins (.inl a)
  rcases lt_trichotomy h 0 with neg|zero|pos
  · let z := p + h • (q w₀)
    have negCost : ∑ i, z i < T := by
      simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,totalQ]
      have nc := mul_neg_of_pos_of_neg (show 0 < (Fintype.card I:ℤ) by omega) neg
      linarith
    have newWins (a) : 0 < g a z := by
      simp only [z,map_add,map_smul,smul_eq_mul]
      have low := mul_lt_mul_of_neg_right (over (g a) (q w₀)) neg
      linarith [oldWins a]
    obtain ⟨w,eq⟩ := only z negCost.le newWins
    rw [eq,totalQ] at negCost
    exact (lt_irrefl _ negCost).elim
  · subst h
    simp only [mul_zero,add_zero] at budget oldWins
    obtain ⟨w,rfl⟩ := only p budget oldWins
    exact ⟨some w,rfl⟩
  · have nonempty : (∅ : Finset I) ≠ univ := by
      intro e
      have eq := congrArg Finset.card e
      simp at eq
      omega
    have empty : 0 < T * ∑ i, p i := by
      simpa [gain,row] using wins (Sum.inr ⟨∅,nonempty⟩)
    have sumPos : 0 < ∑ i, p i := pos_of_mul_pos_right empty (by omega)
    have one : h = 1 := by
      by_contra bad
      have hi := mul_le_mul_of_nonneg_left (show 2 ≤ h by omega)
        (show 0 ≤ T - (Fintype.card I:ℤ) by omega)
      linarith
    subst h
    let U := univ.filter fun i => 0 < p i
    have full : U = univ := by
      by_contra ne
      have a : ∑ i ∈ Uᶜ, p i ≤ 0 := by
        apply sum_nonpos
        intro i hi
        exact le_of_not_gt (fun e => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,e⟩))
      have b : ∑ i ∈ U, (1 - p i) ≤ 0 := by
        apply sum_nonpos
        intro i hi
        have h : 0 < p i := (mem_filter.mp hi).2
        omega
      have bad : 0 < T * (∑ i ∈ Uᶜ, p i) + (∑ i ∈ U, (1 - p i)) := wins (.inr ⟨U,ne⟩)
      exact bad.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) a) b)
    have all (i : I) : 1 ≤ p i :=
      (mem_filter.mp (show i ∈ U from full.symm ▸ mem_univ i)).2
    have eq : p = bit univ := by
      funext i
      have c : p i - 1 ≤ ∑ j, (p j - 1) := single_le_sum
        (fun j _ => sub_nonneg.mpr (all j)) (mem_univ i)
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at c
      simp only [bit,mem_univ,ite_true]
      have := all i
      omega
    exact ⟨none,by rw [eq]; rfl⟩

lemma size : Fintype.card (Proper I) = 2 ^ Fintype.card I - 1 := by
  change Fintype.card { x : Finset I // ¬ x = univ } = _
  rw [Fintype.card_subtype_compl (fun x : Finset I => x = univ),
    Fintype.card_subtype_eq,Fintype.card_finset]

end Lift


/-- A signed first layer in physical coordinates. The final reserve
k measures how many more times this coordinate change can be used. -/
@[expose] public def Layer (T : ℤ) (n m r k : ℕ) : Prop :=
  ∃ (I A W : Type) (_i : Fintype I) (_a : Fintype A) (_w : Fintype W),
  ∃ (s l : I) (g : A → (I → ℤ) →ₗ[ℤ] ℤ) (v : A → I → ℤ) (q : W → I → ℤ),
    Fintype.card I = n ∧ Fintype.card A = m ∧ Fintype.card W = r ∧
    s ≠ l ∧
    (∀ a i, 0 < v a i) ∧ (∀ w i, 0 < q w i) ∧
    (∀ a, (k:ℤ) * v a s < v a l) ∧ (∀ w, (k:ℤ) * q w s < q w l) ∧
    (∀ a, (∑ i, v a i) < T) ∧ (∀ w, (∑ i, q w i) = T) ∧
    (∀ a, g a (v a) = 0) ∧ (∀ a b, a ≠ b → 0 < g a (v b)) ∧
    (∀ a w, 0 < g a (q w)) ∧
    (∀ p : I → ℤ, (∑ i, p i) ≤ T → (∀ a, 0 < g a p) → ∃ w, p = q w) ∧
    LinearIndependent ℝ (fun w i => (q w i : ℝ))

open Lift

/-- One extra probe at fixed exit time. This includes positivity of
all physical counts, independence over the reals, exclusion on the
entire signed lattice and the exact increase of the premise size. -/
public theorem one_more {T : ℤ} {n m r k : ℕ}
    (time : 2*((n:ℤ) + k + 1) < T) (hr : 0 < r)
    (seed : Layer T n m r (k+1)) :
    Layer T (n+1) (m+(2^n-1)) (r+1) k := by
  classical
  obtain ⟨I,A,W,fi,fa,fw,s,l,g,v,q,ni,ma,rw,ne,vp,qp,vl,ql,cv,cq,zero,pos,hi,only,ind⟩ := seed
  have hw : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let w₀ := Classical.choice hw
  let P := physical s l T
  let G := fun a => (gain T g (q w₀) a).comp (unpack s l T)
  let V := fun a => P (newContact v a)
  let Q := fun w => P (newWin q w)
  have npos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨s⟩
  have large : 2*((Fintype.card I : ℤ) + k + 1) < T := by rwa [ni]
  have pt : 0 < T := by omega
  have hV (a) : (∀ i, 0 < V a i) ∧ (k:ℤ) * V a (some s) < V a (some l) := by
    cases a with
    | inl a => exact old s l T ne k (v a) (vp a) (by simpa using vl a)
    | inr U => exact cube s l T ne k large U.val
  have hQ (w) : (∀ i, 0 < Q w i) ∧ (k:ℤ) * Q w (some s) < Q w (some l) := by
    cases w with
    | none => exact cube s l T ne k large univ
    | some w => exact old s l T ne k (q w) (qp w) (by simpa using ql w)
  have calcG (a) (x : Pair I) : G a (P x) = gain T g (q w₀) a x := by
    simp only [G,P,LinearMap.comp_apply,back s l T ne]
  refine ⟨Option I,A ⊕ Proper I,Option W,inferInstance,inferInstance,inferInstance,
    some s,some l,G,V,Q,?_,?_,?_,fun e => ne (Option.some.inj e),
    fun a => (hV a).1,fun w => (hQ w).1,fun a => (hV a).2,fun w => (hQ w).2,?_,?_,
    fun a => (calcG a _).trans (private_zero T g (q w₀) v zero a),?_,?_,?_,rank s l T ne q ind⟩
  · rw [Fintype.card_option,ni]
  · rw [Fintype.card_sum,size,ma,ni]
  · rw [Fintype.card_option,rw]
  · intro a
    unfold V P
    rw [total]
    cases a with
    | inl a => simpa [newContact,cost] using cv a
    | inr U =>
      have lt := card_lt_card (show U.val ⊂ univ from ⟨subset_univ _,fun h => U.property (Subset.antisymm (subset_univ _) h)⟩)
      rw [card_univ] at lt
      change cost T (bit U.val,1) < T
      rw [bit_cost]
      omega
  · intro w
    unfold Q P
    rw [total]
    cases w with
    | none =>
      change cost T (bit (univ : Finset I),1) = T
      rw [bit_cost,card_univ]
      omega
    | some w => simpa [newWin,cost] using cq w
  · intro a b h
    unfold V
    rw [calcG]
    exact private_pos T pt g _ v vp cv pos a b h
  · intro a w
    unfold Q
    rw [calcG]
    exact win T pt g _ q qp cq hi a w
  intro y budget strict
  have hcost : cost T (unpack s l T y) ≤ T := by
    rw [←total s l,forth s l T ne]
    exact budget
  obtain ⟨w,eq⟩ := exclude T npos (by omega) g q w₀ cq only _ hcost strict
  exact ⟨w,(forth s l T ne y).symm.trans (congrArg P eq)⟩

#print axioms one_more


/-- Exact arithmetic of repeated lifts. The first winning cost stays T. -/
public theorem raise_many {T : ℤ} {n m r k : ℕ}
    (time : 2*((n:ℤ) + k) < T) (hr : 0 < r)
    (full : m + 1 + r = 2^n) (seed : Layer T n m r k) :
    Layer T (n+k) (2^(n+k)-1-(r+k)) (r+k) 0 := by
  induction k generalizing n m r with
  | zero =>
    simpa only [Nat.add_zero,show 2^n-1-r=m by omega] using seed
  | succ k ih =>
    have step := one_more (k:=k) (by push_cast at time;linarith) hr seed
    have budget : 2*((↑(n+1 : ℕ):ℤ) + k) < T := by
      push_cast at time ⊢
      linarith
    have count : m + (2^n-1) + 1 + (r+1) = 2^(n+1) := by
      rw [pow_succ]
      omega
    have h := ih budget (Nat.succ_pos _) count step
    simpa only [show n+1+k=n+k.succ by omega,show r+1+k=r+k.succ by omega] using h

/-- The four starting families suffice for all dimensions and ranks in
the stated range. Existence of the starting layers is assumed here. -/
public theorem four_starts {T : ℤ} {d : ℕ} (dim : 4 ≤ d)
    (time : 9*(d:ℤ)+21 ≤ T)
    (one : ∀ n, 4 ≤ n → n ≤ d → Layer T n (2^n-2) 1 (d-n))
    (two : Layer T 4 13 2 (d-4))
    (three : Layer T 3 5 2 (d-3))
    (all : Layer T 3 4 3 (d-3))
    (r : ℕ) (low : 1 ≤ r) (high : r ≤ d) :
    Layer T d (2^d-1-r) r 0 := by
  have go (n m j : ℕ) (le : n ≤ d) (hp : 0 < j) (size : m+1+j = 2^n)
      (count : j+(d-n)=r) (start : Layer T n m j (d-n)) :
      Layer T d (2^d-1-r) r 0 := by
    have h := raise_many (T:=T) (n:=n) (k:=d-n) (by omega) hp size start
    rwa [Nat.add_sub_of_le le,count] at h
  by_cases h : r ≤ d-3
  · let n := d-r+1
    have hn : 4 ≤ n := by unfold n; omega
    have le : n ≤ d := by unfold n; omega
    have big : 2^4 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
    exact go n _ 1 le (by decide) (by omega) (by unfold n;omega) (one n hn le)
  by_cases ht : r = d-2
  · exact go 4 13 2 dim (by decide) (by decide) (by omega) two
  by_cases ht' : r = d-1
  · exact go 3 5 2 (by omega) (by decide) (by decide) (by omega) three
  exact go 3 4 3 (by omega) (by decide) (by decide) (by omega) all

/-- A family of nonnegative integer profiles whose root first wins
against the entire premise at T. Prefixes use positive total costs. -/
@[expose] public def Realized (T : ℤ) (n m r : ℕ) : Prop :=
  ∃ (I A W : Type) (_i : Fintype I) (_a : Fintype A) (_w : Fintype W),
  ∃ (c : Option A → I → ℕ) (q : W → I → ℤ),
    let score := fun (a : Option A) (p : I → ℤ) => ∑ i, (c a i : ℤ) * p i
    let word := fun (N : ℤ) (p : I → ℤ) =>
      (∀ i, 0 ≤ p i) ∧ 0 < (∑ i, p i) ∧ (∑ i, p i) ≤ N
    let cl := fun (N : ℤ) (S : Set (Option A)) =>
      {a | ∀ p, word N p → ∃ b ∈ S, score a p ≤ score b p}
    Fintype.card I = n ∧ Fintype.card A = m ∧ Fintype.card W = r ∧
    (∀ w, (∀ i, 0 < q w i) ∧ (∑ i, q w i) = T) ∧
    LinearIndependent ℝ (fun w i => (q w i : ℝ)) ∧
    (∀ p, word T p → ((∀ a, score (some a) p < score none p) ↔ ∃ w, p = q w)) ∧
    (∀ p, word T p → Function.Injective (fun a => score a p)) ∧
    (∀ S a, a ∈ cl (T-1) S ↔ a ∈ S ∨ (a = none ∧ ∀ i, some i ∈ S)) ∧
    (∀ N, T ≤ N → ∀ S, cl N S = S) ∧
    ∀ N, 0 < N →
      cl N ∅ = ∅ ∧ (∀ S, S ⊆ cl N S) ∧ Monotone (cl N) ∧
      (∀ S, cl N (cl N S) = cl N S) ∧
      ∀ S a b, a ∉ cl N S → b ∉ cl N S →
        a ∈ cl N (insert b S) → b ∈ cl N (insert a S) → a = b

namespace Rounding
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]

def label : Option A → ℤ
  | none => 0
  | some a => ((Fintype.equivFin A a).val:ℤ) + 1

lemma lab (a : A) : 0 < label (some a) ∧ label (some a) ≤ Fintype.card A := by
  have := (Fintype.equivFin A a).isLt
  simp only [label]
  omega

lemma unique : Function.Injective (label : Option A → ℤ) := by
  rintro (_|a) (_|b) e
  · rfl
  · exact ((lab b).1.ne e).elim
  · exact ((lab a).1.ne' e).elim
  · apply congrArg some
    apply (Fintype.equivFin A).injective
    apply Fin.ext
    simp only [label] at e
    omega

lemma table (T : ℤ) (pt : 0 < T) (g : A → Vec I →ₗ[ℤ] ℤ) :
    ∃ c : Option A → I → ℕ,
    let score := fun (a : Option A) (p : I → ℤ) => ∑ i, (c a i:ℤ)*p i
    ∀ p, 0 < (∑ i, p i) → (∑ i, p i) ≤ T →
      Function.Injective (fun a => score a p) ∧
      (∀ a, score (some a) p < score none p ↔ 0 < g a p) ∧
      (∀ a, score none p < score (some a) p ↔ g a p ≤ 0) := by
  let L := (Fintype.card A:ℤ) * T + 1
  have pl : 0 < L := by
    have := mul_nonneg (Int.natCast_nonneg (Fintype.card A)) pt.le
    unfold L
    omega
  let G : Option A → Vec I →ₗ[ℤ] ℤ := fun a => a.elim 0 g
  let D (a : Option A) (i : I) := L * G a (Pi.single i 1) - label a
  let U (i : I) := ∑ a : Option A, max 0 (D a i)
  let c := fun a i => (U i - D a i).toNat
  have ce (a : Option A) (i : I) : (c a i:ℤ) = U i - D a i := by
    have h : D a i ≤ U i := le_trans (le_max_right 0 (D a i))
      (single_le_sum (f := fun b => max 0 (D b i)) (fun _ _ => le_max_left _ _) (mem_univ a))
    exact Int.toNat_of_nonneg (sub_nonneg.mpr h)
  refine ⟨c,?_⟩
  intro score p size cap
  have eq (a : Option A) :
      score a p = (∑ i, U i * p i) - L * G a p + label a * ∑ i, p i := by
    have base : (∑ i, p i • (Pi.single i 1 : Vec I)) = p := by
      funext j
      simp [Pi.single_apply]
    have exp : G a p = ∑ i, G a (Pi.single i 1) * p i := by
      conv_lhs => rw [←base]
      simp only [map_sum,map_smul,smul_eq_mul]
      exact sum_congr rfl (fun _ _ => mul_comm _ _)
    simp only [score,ce,D,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,←exp]
    ring
  have rng (a : Option A) : 0 ≤ label a * (∑ i, p i) ∧ label a * (∑ i, p i) < L := by
    cases a with
    | none => simpa [label]
    | some a =>
      have h := lab a
      have b := mul_le_mul h.2 cap size.le (Int.natCast_nonneg _)
      exact ⟨(mul_pos h.1 size).le,by unfold L;omega⟩
  have inject : Function.Injective (fun a => score a p) := by
    intro a b h
    change score a p = score b p at h
    rw [eq,eq] at h
    have u := rng a
    have v := rng b
    rcases lt_trichotomy (G a p) (G b p) with l|e|l
    · have aux := mul_le_mul_of_nonneg_left (show G a p + 1 ≤ G b p by omega) pl.le
      rw [mul_add,mul_one] at aux
      omega
    · rw [e] at h
      exact unique (mul_right_cancel₀ size.ne' (by omega : label a * (∑ i, p i) = label b * ∑ i, p i))
    · have aux := mul_le_mul_of_nonneg_left (show G b p + 1 ≤ G a p by omega) pl.le
      rw [mul_add,mul_one] at aux
      omega
  have order (a : A) : score (some a) p < score none p ↔ 0 < g a p := by
    rw [eq,eq]
    have h := rng (some a)
    simp only [G,Option.elim_none,Option.elim_some,LinearMap.zero_apply,mul_zero,sub_zero]
    rw [show label (none : Option A) = 0 from rfl,zero_mul,add_zero]
    constructor
    · intro good
      by_contra! bad
      have := mul_nonpos_of_nonneg_of_nonpos pl.le bad
      omega
    · intro good
      have aux := mul_le_mul_of_nonneg_left (show 1 ≤ g a p by omega) pl.le
      rw [mul_one] at aux
      omega
  refine ⟨inject,order,fun a => ?_⟩
  have ne : score none p ≠ score (some a) p := inject.ne (by simp)
  rw [← not_lt,← order,not_lt]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h ne⟩

end Rounding

/-- Strict integer priorities realize the advertised rule and first
layer on nonnegative physical words. In particular the anti-exchange
statement includes every positive budget, even above the exit. -/
public theorem realize {T : ℤ} {n m r k : ℕ} (time : 1 < T) (hr : 0 < r)
    (seed : Layer T n m r k) : Realized T n m r := by
  classical
  obtain ⟨I,A,W,fi,fa,fw,s,l,g,v,q,ni,ma,rw,_,vp,qp,_,_,cv,cq,zero,pos,hi,only,ind⟩ := seed
  have hw : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let w₀ := Classical.choice hw
  have pi : (univ : Finset I).Nonempty := ⟨s,mem_univ _⟩
  obtain ⟨c,good⟩ := Rounding.table T (by omega) g
  refine ⟨I,A,W,fi,fa,fw,c,q,?_⟩
  intro score word cl
  have ws (a) : word (T-1) (v a) :=
    ⟨fun i => (vp a i).le,sum_pos (fun i _ => vp a i) pi,by have := cv a;omega⟩
  have up {N M : ℤ} {p : I → ℤ} (h : word N p) (le : N ≤ M) : word M p :=
    ⟨h.1,h.2.1,h.2.2.trans le⟩
  have gt (a) := good (v a) (ws a).2.1 (cv a).le
  have root (a) : score none (v a) < score (some a) (v a) :=
    ((gt a).2.2 a).mpr (zero a).le
  have outrun (a b) (h : b ≠ a) : score (some b) (v a) < score none (v a) :=
    ((gt a).2.1 b).mpr (pos b a h)
  have rival {N : ℤ} (nt : T-1 ≤ N) (S : Set (Option A)) (a : A)
      (h : some a ∈ cl N S) : some a ∈ S := by
    obtain ⟨_|b,ins,le⟩ := h _ (up (ws a) nt)
    · exact ((root a).not_ge le).elim
    by_cases e : b = a
    · exact e ▸ ins
    exact (((outrun _ _ e).trans (root a)).not_ge le).elim
  have ext (N : ℤ) (S : Set (Option A)) : S ⊆ cl N S :=
    fun a ha _ _ => ⟨a,ha,le_rfl⟩
  have exits (p) (wp : word T p) :
      (∀ a, score (some a) p < score none p) ↔ ∃ w, p = q w := by
    have gc := good p wp.2.1 wp.2.2
    constructor
    · exact fun h => only p wp.2.2 (fun a => (gc.2.1 a).mp (h a))
    rintro ⟨w,rfl⟩ a
    exact (gc.2.1 a).mpr (hi a w)
  have after (N : ℤ) (tn : T ≤ N) (S : Set (Option A)) : cl N S = S := by
    refine Set.Subset.antisymm ?_ (ext _ _)
    rintro (_|a) h
    · have w : word T (q w₀) :=
        ⟨fun i => (qp w₀ i).le,sum_pos (fun i _ => qp w₀ i) pi,(cq w₀).le⟩
      obtain ⟨_|a,ins,le⟩ := h _ (up w tn)
      · exact ins
      · exact (((exits _ w).mpr ⟨w₀,rfl⟩ a).not_ge le).elim
    exact rival (by omega) _ _ h
  refine ⟨ni,ma,rw,fun w => ⟨qp w,cq w⟩,ind,exits,
    fun p w => (good p w.2.1 w.2.2).1,?_,after,?_⟩
  · intro S a
    constructor
    · intro h
      by_cases given : a ∈ S
      · exact Or.inl given
      cases a with
      | some i => exact Or.inl (rival le_rfl S i h)
      | none =>
        refine Or.inr ⟨rfl,fun i => ?_⟩
        obtain ⟨_|b,ins,le⟩ := h _ (ws i)
        · exact (given ins).elim
        by_cases e : b = i
        · exact e ▸ ins
        exact ((outrun _ _ e).not_ge le).elim
    rintro (mem|⟨rfl,all⟩)
    · exact ext _ _ mem
    intro p wp
    by_contra bad
    have win (a) : score (some a) p < score none p :=
      lt_of_not_ge (fun le => bad ⟨some a,all a,le⟩)
    obtain ⟨w,rfl⟩ := (exits _ (up wp (by omega))).mp win
    exact (by have := wp.2.2;have := cq w;omega)
  intro N hn
  refine ⟨?_,ext N,?_,?_,?_⟩
  · refine Set.eq_empty_of_forall_notMem ?_
    intro x h
    have ok : word N (Pi.single s 1) := by
      unfold word
      simp [Pi.single_apply]
      exact ⟨fun i => by split <;> omega,by omega⟩
    obtain ⟨y,mem,_⟩ := h _ ok
    exact mem
  · intro S U sub a h p wp
    obtain ⟨b,m,u⟩ := h p wp
    exact ⟨b,sub m,u⟩
  · intro S
    refine Set.Subset.antisymm ?_ (ext _ _)
    intro a h p wp
    obtain ⟨b,m,u⟩ := h p wp
    obtain ⟨d,n,t⟩ := m p wp
    exact ⟨d,n,u.trans t⟩
  intro S a b ha hb h₁ h₂
  by_cases tn : T ≤ N
  · simp only [after N tn,Set.mem_insert_iff] at ha hb h₁ h₂
    exact h₁.resolve_right ha
  change ¬ ∀ p, word N p → ∃ b ∈ S, score a p ≤ score b p at ha
  push Not at ha
  obtain ⟨p,wp,strict⟩ := ha
  obtain ⟨x,mem,ax⟩ := h₁ p wp
  rcases Set.mem_insert_iff.mp mem with rfl|m
  · obtain ⟨z,mz,xz⟩ := h₂ p wp
    rcases Set.mem_insert_iff.mp mz with rfl|m
    · exact (good p wp.2.1 (wp.2.2.trans (by omega))).1 (le_antisymm ax xz)
    exact ((strict z m).not_ge (ax.trans xz)).elim
  exact ((strict x m).not_ge ax).elim

/-- The construction side of the all-ranks statement, conditional
only on the four seed families at the prescribed time. -/
public theorem all_ranks {T : ℤ} {d : ℕ} (dim : 4 ≤ d)
    (time : 9*(d:ℤ)+21 ≤ T)
    (one : ∀ n, 4 ≤ n → n ≤ d → Layer T n (2^n-2) 1 (d-n))
    (two : Layer T 4 13 2 (d-4))
    (three : Layer T 3 5 2 (d-3))
    (all : Layer T 3 4 3 (d-3))
    (r : ℕ) (low : 1 ≤ r) (high : r ≤ d) :
    Realized T d (2^d-1-r) r := by
  exact realize (by omega) low (four_starts dim time one two three all r low high)

#print axioms all_ranks
end Graviterra.Extension

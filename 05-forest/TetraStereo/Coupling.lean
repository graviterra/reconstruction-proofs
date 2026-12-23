module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finite tree coupling by gluing across edge cuts

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The assumption on the graph is that each edge has a cut separating
its endpoints with every other edge entirely on one side. For any
calibrated nonnegative interactions on a forest, their product against
the independent base law preserves all vertex marginals. Removing
one interaction renders the two sides independent. This gives a
direct expression for every mixed moment in the original law.
-/

noncomputable section
open Finset
namespace Graviterra.Delay
namespace Coupling
variable {I S E : Type*} [Fintype I] [Fintype S] [DecidableEq I]

def joint (l r : E → I) (m : I → S → ℝ) (w : E → S → S → ℝ)
    (T : Finset E) (u : I → S) :=
  (∏ i, m i (u i)) * ∏ e ∈ T, w e (u (l e)) (u (r e))

def merge (c : I → Bool) (u v : I → S) : I → S := fun i => if c i then u i else v i

def mask (c : I → Bool) (t : (I → S) × (I → S)) :=
  (merge c t.1 t.2, merge c t.2 t.1)

omit [Fintype I] [Fintype S] [DecidableEq I] in
lemma mask_inv (c : I → Bool) : Function.Involutive (mask (S := S) c) := by
  rintro ⟨u,v⟩
  apply Prod.ext <;> funext i <;> simp [mask,merge] <;> split <;> rfl

variable (l r : E → I) (m : I → S → ℝ) (w : E → S → S → ℝ)

omit [Fintype S] [DecidableEq I] in
lemma swap (T : Finset E) (c : I → Bool)
    (sep : ∀ e ∈ T, c (l e) = c (r e)) (u v : I → S) :
    joint l r m w T (merge c u v) * joint l r m w T (merge c v u) =
    joint l r m w T u * joint l r m w T v := by
  unfold joint
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ i, m i (u i))]
  simp only [← prod_mul_distrib]
  congr 1
  · apply prod_congr rfl
    intro i _
    simp only [merge]
    split <;> first | rfl | apply mul_comm
  · apply prod_congr rfl
    intro e he
    simp only [merge,sep e he]
    split <;> first | rfl | apply mul_comm

lemma expand (T : Finset E) (c : I → Bool) (sep : ∀ e ∈ T, c (l e) = c (r e))
    (mass : ∑ u, joint l r m w T u = 1) (f : (I → S) → ℝ) :
    let P := joint l r m w T
    ∑ u, P u * f u = ∑ u, ∑ v, P u * P v * f (merge c u v) := by
  intro P
  let e : ((I → S) × (I → S)) ≃ ((I → S) × (I → S)) :=
    ⟨mask c,mask c,mask_inv c,mask_inv c⟩
  calc
    _ = ∑ u, ∑ v, P u * P v * f u := by
      simp only [← sum_mul,← mul_sum,show ∑ u, P u = 1 from mass,mul_one]
    _ = _ := by
      rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
      apply Fintype.sum_equiv e
      rintro ⟨u,v⟩
      change P u * P v * f u =
        P (merge c u v) * P (merge c v u) * f (merge c (merge c u v) (merge c v u))
      have b : merge c (merge c u v) (merge c v u) = u := congrArg Prod.fst (mask_inv c (u,v))
      rw [b]
      exact congrArg (· * f u) (swap l r m w T c sep u v).symm

lemma independent (hm : ∀ i, ∑ s, m i s = 1) (i : I) (f : S → ℝ) :
    (∑ u : I → S, (∏ j, m j (u j)) * f (u i)) = ∑ a, m i a * f a := by
  let g := fun j a => m j a * if j = i then f a else 1
  calc
    _ = ∑ u : I → S, ∏ j, g j (u j) := by
      apply sum_congr rfl
      intro u _
      rw [show (∏ j, g j (u j)) =
        (∏ j, m j (u j)) * ∏ j, (if j = i then f (u j) else 1) from prod_mul_distrib]
      simp
    _ = ∏ j, ∑ a, g j a := (Fintype.prod_sum (κ := fun _ => S) g).symm
    _ = _ := by
      rw [prod_eq_single i]
      · simp [g]
      · intro j _ h
        simp [g,h,hm]
      · simp

variable [DecidableEq E] (c : E → I → Bool)
    (cl : ∀ e, c e (l e) = true)
    (cr : ∀ e, c e (r e) = false)
    (sep : ∀ e f, f ≠ e → c e (l f) = c e (r f))
    (hm : ∀ i, ∑ s, m i s = 1)
    (left : ∀ e a, ∑ b, m (r e) b * w e a b = 1)
    (right : ∀ e b, ∑ a, m (l e) a * w e a b = 1)

include cl cr sep hm left right in
lemma local_law (T : Finset E) :
    let P := joint l r m w T
    (∑ u, P u) = 1 ∧ ∀ i (f : S → ℝ), ∑ u, P u * f (u i) = ∑ a, m i a * f a := by
  induction T using Finset.induction_on with
  | empty =>
    constructor
    · simp only [joint,prod_empty,mul_one]
      rw [← Fintype.prod_sum (κ := fun _ => S) m]
      simp [hm]
    · simpa only [joint,prod_empty,mul_one] using independent m hm
  | @insert e T he ih =>
    let P := joint l r m w T
    have step (u : I → S) :
        joint l r m w (insert e T) u = P u * w e (u (l e)) (u (r e)) := by
      simp only [P,joint,prod_insert he]
      ring
    have sk : ∀ f ∈ T, c e (l f) = c e (r f) := fun f hf =>
      sep e f (fun h => he (h ▸ hf))
    have F (i : I) (f : S → ℝ) :
        ∑ u, joint l r m w (insert e T) u * f (u i) = ∑ a, m i a * f a := by
      rw [← ih.2 i f]
      simp only [step,mul_assoc]
      rw [expand l r m w T (c e) sk ih.1 (fun u => w e (u (l e)) (u (r e)) * f (u i))]
      cases h : c e i with
      | true =>
        simp only [merge,h,cl,cr,ite_true,Bool.false_eq_true,ite_false]
        apply sum_congr rfl
        intro u _
        have elem : ∑ v, P v * w e (u (l e)) (v (r e)) = 1 :=
          (ih.2 (r e) (w e (u (l e)))).trans (left e _)
        calc
          _ = P u * f (u i) * ∑ v, P v * w e (u (l e)) (v (r e)) := by
            rw [mul_sum]
            exact sum_congr rfl (fun v _ => by ring)
          _ = _ := by rw [elem,mul_one]
      | false =>
        simp only [merge,h,cl,cr,ite_true,Bool.false_eq_true,ite_false]
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        have elem : ∑ u, P u * w e (u (l e)) (v (r e)) = 1 :=
          (ih.2 (l e) (fun a => w e a (v (r e)))).trans (right e _)
        calc
          _ = P v * f (v i) * ∑ u, P u * w e (u (l e)) (v (r e)) := by
            rw [mul_sum]
            exact sum_congr rfl (fun u _ => by ring)
          _ = _ := by rw [elem,mul_one]
    exact ⟨by simpa [hm] using F (l e) (fun _ => 1),F⟩


end Coupling
open Coupling

/-- In an arbitrary finite forest the product of any calibrated edge
kernels preserves all vertex marginals. Every given cut becomes
independent on deleting its unique crossing edge. -/
public theorem tree_product {I S E : Type*} [Fintype I] [Fintype S] [Fintype E]
    [DecidableEq I] [DecidableEq E]
    (l r : E → I) (m : I → S → ℝ) (w : E → S → S → ℝ)
    (c : E → I → Bool) (cl : ∀ e, c e (l e) = true)
    (cr : ∀ e, c e (r e) = false)
    (sep : ∀ e f, f ≠ e → c e (l f) = c e (r f))
    (hm : ∀ i, ∑ s, m i s = 1)
    (left : ∀ e a, ∑ b, m (r e) b * w e a b = 1)
    (right : ∀ e b, ∑ a, m (l e) a * w e a b = 1) :
    let P := fun u : I → S => (∏ i, m i (u i)) * ∏ e, w e (u (l e)) (u (r e))
    (∑ u, P u) = 1 ∧ (∀ i (f : S → ℝ), ∑ u, P u * f (u i) = ∑ a, m i a * f a) ∧
    ∀ e : E, ∃ Q : (I → S) → ℝ,
      (∀ u, P u = Q u * w e (u (l e)) (u (r e))) ∧
      (∀ i (f : S → ℝ), ∑ u, Q u * f (u i) = ∑ a, m i a * f a) ∧
      ∀ d : I → Bool, (∀ f, f ≠ e → d (l f) = d (r f)) →
        ∀ F : (I → S) → ℝ, ∑ u, Q u * F u =
          ∑ u, ∑ v, Q u * Q v * F (fun i => if d i then u i else v i) := by
  intro P
  have loc := local_law l r m w c cl cr sep hm left right
  refine ⟨(loc univ).1,(loc univ).2,fun e =>
    ⟨joint l r m w (univ.erase e),?_,(loc _).2,?_⟩⟩
  · intro u
    simp only [P,joint]
    rw [mul_assoc,prod_erase_mul _ _ (mem_univ e)]
  · intro d hd F
    exact expand l r m w _ d (fun f hf => hd f (mem_erase.mp hf).1)
      (loc _).1 F

namespace Tree
variable {I S : Type*} (p : I → I → ℝ) (u : I → S → ℝ)

def incoming (i j : I) (s : S) : ℝ := if u j s < p i j then 1 else 0

def weight (i j : I) (s t : S) : ℝ :=
  ((1 - incoming p u j i s) * incoming p u i j t) / p i j +
  ((1 - incoming p u i j t) * incoming p u j i s) / p j i

lemma rev (i j : I) (s t : S) :
    weight p u i j s t = weight p u j i t s := add_comm _ _

lemma nonneg (hp : ∀ i j, 0 ≤ p i j) (i j : I) (s t : S) : 0 ≤ weight p u i j s t := by
  unfold weight incoming
  split <;> split <;> simp [hp]

lemma row [Fintype S] (m : I → S → ℝ) (hm : ∀ i, ∑ s, m i s = 1)
    (opp : ∀ i j, p i j + p j i = 1) (hu : ∀ i s, 0 ≤ u i s ∧ u i s < 1)
    (avg : ∀ i j, ∑ s, m j s * incoming p u i j s = p i j)
    (i j : I) (s : S) : ∑ t, m j t * weight p u i j s t = 1 := by
  by_cases h : u i s < p j i
  · have h1 : incoming p u j i s = 1 := by simp [incoming,h]
    have pos : 0 < p j i := (hu i s).1.trans_lt h
    simp only [weight,h1,sub_self,zero_mul,mul_one,zero_add,← mul_assoc,
      div_eq_mul_inv,← sum_mul,mul_sub,sum_sub_distrib,avg,hm]
    rw [show 1 - p i j = p j i by linarith [opp i j],mul_inv_cancel₀ pos.ne']
  · have h0 : incoming p u j i s = 0 := by simp [incoming,h]
    have pos : 0 < p i j := by linarith [opp i j,(hu i s).2]
    simp only [weight,h0,sub_zero,one_mul,mul_zero,zero_mul,add_zero,
      ← mul_assoc,div_eq_mul_inv,← sum_mul,avg,mul_inv_cancel₀ pos.ne']

lemma masked (i j : I) (s t : S) :
    weight p u i j s t * incoming p u i j t =
      (1 - incoming p u j i s) * incoming p u i j t / p i j := by
  unfold weight
  by_cases h : u j t < p i j
  · simp [show incoming p u i j t = 1 from by simp [incoming,h]]
  · simp [show incoming p u i j t = 0 from by simp [incoming,h]]

lemma agree (i j : I) (s t : S) (h : weight p u i j s t ≠ 0) :
    u j t < p i j ↔ ¬u i s < p j i := by
  unfold weight incoming at h
  split at h <;> split at h <;> simp_all


variable [Fintype I] [DecidableEq I] [Fintype S]

lemma moments (m : I → S → ℝ) (P Q : (I → S) → ℝ) (k i : I)
    (expansion : ∀ u' : I → S, P u' = Q u' * weight p u k i (u' k) (u' i))
    (loc : ∀ j (f : S → ℝ), ∑ a, Q a * f (a j) = ∑ s, m j s * f s)
    (d : I → Bool) (dk : d k = true) (di : d i = false)
    (cut : ∀ F : (I → S) → ℝ, ∑ a, Q a * F a =
      ∑ a, ∑ v, Q a * Q v * F (merge d a v))
    (X : (I → S) → ℝ)
    (sd : ∀ a v, (1 - incoming p u i k (a k)) * X (merge d a v) =
      (1 - incoming p u i k (a k)) * X a) (f : S → ℝ) :
    (∑ a, P a * (f (a i) * (incoming p u k i (a i) * X a))) =
    (∑ a, Q a * ((1 - incoming p u i k (a k)) * X a)) *
    (∑ s, m i s * (incoming p u k i s * f s)) / p k i := by
  calc
    _ = ∑ a, Q a * ((1 - incoming p u i k (a k)) * X a *
        (incoming p u k i (a i) * f (a i)) / p k i) := by
      apply sum_congr rfl
      intro a _
      rw [expansion]
      calc
        _ = Q a * ((weight p u k i (a k) (a i) * incoming p u k i (a i)) * f (a i) * X a) := by ring
        _ = _ := by rw [masked]; ring
    _ = _ := by
      rw [cut,← loc i (fun s => incoming p u k i s * f s),div_eq_mul_inv,
        sum_mul,sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro v _
      have si : merge d a v i = v i := by simp [merge,di]
      have sk : merge d a v k = a k := by simp [merge,dk]
      rw [si,sk,sd]
      ring

end Tree
open Graviterra.Delay.Tree

/-- A finite realization of nested local laws on a forest, with the
mixed moment identity for every function on the tail side of an edge.
The cut hypothesis says each edge is a bridge. -/
public theorem tree_law {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (q : I → I → ℕ) (p : I → I → ℝ) (m u : I → S → ℝ)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (forest : ∀ k i, 0 < q k i → ∃ c : I → Bool, c k = true ∧ c i = false ∧
      ∀ a b, 0 < q a b → c a = true → c b = false → a = k ∧ b = i)
    (hp : ∀ k i, 0 ≤ p k i) (opp : ∀ k i, p k i + p i k = 1)
    (nm : ∀ i s, 0 ≤ m i s) (hm : ∀ i, ∑ s, m i s = 1)
    (hu : ∀ i s, 0 ≤ u i s ∧ u i s < 1)
    (avg : ∀ k i, ∑ s, m i s * (if u i s < p k i then 1 else 0) = p k i) :
    ∃ P : (I → S) → ℝ, (∀ a, 0 ≤ P a) ∧ (∑ a, P a) = 1 ∧
      (∀ i (f : S → ℝ), ∑ a, P a * f (a i) = ∑ s, m i s * f s) ∧
      ∀ k i, 0 < q k i →
        (∀ a, P a ≠ 0 → (u i (a i) < p k i ↔ ¬u k (a k) < p i k)) ∧
        ∃ c : I → Bool, c k = true ∧ c i = false ∧
        (∀ a b, 0 < q a b → c a = true → c b = false → a = k ∧ b = i) ∧
        ∀ X : (I → S) → ℝ,
          (∀ a v : I → S, ¬u k (a k) < p i k → X (fun j => if c j then a j else v j) = X a) →
          ∀ f : S → ℝ, (∑ a, P a * (f (a i) * ((if u i (a i) < p k i then 1 else 0) * X a))) =
          (∑ s, m i s * ((if u i s < p k i then 1 else 0) * f s)) / p k i *
          ∑ a, P a * ((if u i (a i) < p k i then 1 else 0) * X a) := by
  classical
  let h := Fintype.equivFin I
  let E := {e : I × I // 0 < q e.1 e.2 ∧ h e.1 < h e.2}
  let l : E → I := fun e => e.1.1
  let r : E → I := fun e => e.1.2
  let w := fun e => weight p u (l e) (r e)
  have edge (e : E) : 0 < q (l e) (r e) := e.2.1
  have lt (e : E) : h (l e) < h (r e) := e.2.2
  have cross (k i : I) (d : I → Bool)
      (hd : ∀ a b, 0 < q a b → d a = true → d b = false → a = k ∧ b = i)
      (f : E) (hh : d (l f) ≠ d (r f)) :
      (l f = k ∧ r f = i) ∨ (l f = i ∧ r f = k) := by
    cases hl : d (l f) <;> cases hr : d (r f)
    · exact (hh (hl.trans hr.symm)).elim
    · exact Or.inr (hd _ _ ((symm _ _).symm ▸ edge f) hr hl).symm
    · exact Or.inl (hd _ _ (edge f) hl hr)
    · exact (hh (hl.trans hr.symm)).elim
  have ex (e : E) := forest _ _ (edge e)
  choose c cl cr H using ex
  have sep (e f : E) (ne : f ≠ e) : c e (l f) = c e (r f) := by
    by_contra bad
    rcases cross _ _ _ (H e) f bad with ⟨a,b⟩|⟨a,b⟩
    · exact ne (Subtype.ext (Prod.ext a b))
    · have z := lt f
      rw [a,b] at z
      exact (lt e).not_gt z
  have L (e : E) (a : S) := row p u m hm opp hu avg (l e) (r e) a
  have R (e : E) (b : S) : ∑ a, m (l e) a * w e a b = 1 := by
    simp only [w,rev p u (l e) (r e)]
    exact row p u m hm opp hu avg (r e) (l e) b
  let P := joint l r m w univ
  obtain ⟨mass,loc,ind⟩ := tree_product l r m w c cl cr sep hm L R
  refine ⟨P,fun a => mul_nonneg (prod_nonneg (fun i _ => nm _ _))
    (prod_nonneg (fun e _ => nonneg p u hp _ _ _ _)),mass,loc,?_⟩
  intro k i qi
  obtain ⟨d,dk,di,hd⟩ := forest k i qi
  obtain ⟨e,ek⟩ : ∃ e : E, (l e = k ∧ r e = i) ∨ (l e = i ∧ r e = k) := by
    rcases lt_trichotomy (h k) (h i) with a|a|a
    · exact ⟨⟨(k,i),qi,a⟩,Or.inl ⟨rfl,rfl⟩⟩
    · rw [h.injective a,diag] at qi
      exact (lt_irrefl _ qi).elim
    · exact ⟨⟨(i,k),by rwa [symm],a⟩,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨Q,he,qloc,qind⟩ := ind e
  have expan (a) : P a = Q a * weight p u k i (a k) (a i) := by
    refine (he a).trans ?_
    unfold w
    rcases ek with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    · rw [a,b,rev]
  refine ⟨fun a ha => agree p u _ _ _ _ (fun h0 => ha (by rw [expan,h0,mul_zero])),
    d,dk,di,hd,?_⟩
  have ds (f : E) (ne : f ≠ e) : d (l f) = d (r f) := by
    by_contra bad
    apply ne
    have z := lt f
    have y := lt e
    rcases cross _ _ _ hd f bad with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases ek with ⟨g,t⟩|⟨g,t⟩ <;> rw [a,b] at z <;> rw [g,t] at y
    · exact Subtype.ext (Prod.ext (a.trans g.symm) (b.trans t.symm))
    · exact (z.not_gt y).elim
    · exact (z.not_gt y).elim
    · exact Subtype.ext (Prod.ext (a.trans g.symm) (b.trans t.symm))
  intro X hX f
  have sd (a v) : (1 - incoming p u i k (a k)) * X (merge d a v) =
      (1 - incoming p u i k (a k)) * X a := by
    by_cases hs : u k (a k) < p i k
    · simp [incoming,hs]
    · rw [show X (merge d a v) = X a from hX a v hs]
  have Eqs := moments p u m P Q k i expan qloc d dk di (qind d ds) X sd
  have EA : ∑ s, m i s * incoming p u k i s = p k i := avg k i
  have t1 := Eqs (fun _ => 1)
  simp only [one_mul,mul_one,EA] at t1
  refine (Eqs f).trans ?_
  change _ = _ * ∑ a, P a * (incoming p u k i (a i) * X a)
  rw [t1]
  by_cases pk : p k i = 0
  · simp [pk]
  · rw [mul_div_cancel_right₀ _ pk]
    unfold incoming
    ring

end Graviterra.Delay

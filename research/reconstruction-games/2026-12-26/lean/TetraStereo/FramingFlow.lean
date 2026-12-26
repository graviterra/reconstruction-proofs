module
public import TetraStereo.FramingFixed
/-! # Graviterra · Routing row imbalance by directed paths of extreme rivals

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Flow
variable {d k l : ℕ}

open Prefixes

def edge (p : Idx k → ℤ) (a b : Idx k) :=
  p a < 0 ∧ 0 < p b ∧ ∀ c, p a ≤ p c ∧ p c ≤ p b

def linked (g : Gaps d k) (a b : Idx k) := ∃ i, edge (col g i) a b

def delta (a b : Idx k) : Idx k → ℝ := fun j =>
  (if j = b then 1 else 0) - (if j = a then 1 else 0)

def routed (g : Gaps d k) (s : Idx k → ℝ) :=
  ∃ F : Idx d → Idx k → ℝ,
    (∀ i, ∑ a, F i a = 0) ∧ (∀ a, ∑ i, F i a = s a) ∧
    ∀ i a b, ext g i a < ext g i b → a.elim 0 (F i) ≤ b.elim 0 (F i)

variable {g : Gaps d k} {a b c : Idx k} {s t : Idx k → ℝ}

theorem edge_order {p : Idx k → ℤ} (h : edge p a b) (u v : Option (Idx k))
    (e : u.elim 0 p < v.elim 0 p) : u.elim 0 (delta a b) ≤ v.elim 0 (delta a b) := by
  have h₁ : u ≠ some b := by
    rintro rfl
    cases v with
    | none => exact h.2.1.not_ge (le_of_lt e)
    | some j => exact (h.2.2 j).2.not_gt e
  have h₂ : v ≠ some a := by
    rintro rfl
    cases u with
    | none => exact h.1.not_ge (le_of_lt e)
    | some j => exact (h.2.2 j).1.not_gt e
  cases u <;> cases v <;> simp [delta] at h₁ h₂ ⊢ <;> split_ifs <;> grind

theorem route_step (h : linked g a b) : routed g (delta a b) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨fun j => if j = i then delta a b else 0,fun j => ?_,fun r => ?_,fun j u v e => ?_⟩
  · by_cases e : j = i <;> simp [e,delta,sum_sub_distrib]
  · simp [ite_apply]
  · by_cases he : j = i
    · subst j;simp only;rw [ext_col,ext_col] at e;exact edge_order hi u v e
    · cases u <;> cases v <;> simp [he]

theorem routed.add (hs : routed g s) (ht : routed g t) : routed g (s + t) := by
  obtain ⟨F,hf,he,ho⟩ := hs
  obtain ⟨G,hg,hr,hp⟩ := ht
  refine ⟨fun i j => F i j + G i j,fun i => ?_,fun a => ?_,fun i u v e => ?_⟩
  · simp [sum_add_distrib,hf,hg]
  · simp [sum_add_distrib,he,hr]
  · have H := add_le_add (ho i u v e) (hp i u v e)
    cases u <;> cases v <;> simp only [Option.elim_some,Option.elim_none,add_zero] at H ⊢ <;> exact H

theorem routed.mul (hs : routed g s) {q : ℝ} (hq : 0 ≤ q) : routed g (fun a => q*s a) := by
  obtain ⟨F,hf,he,ho⟩ := hs
  refine ⟨fun i j => q*F i j,fun i => ?_,fun a => ?_,fun i u v e => ?_⟩
  · rw [←mul_sum,hf,mul_zero]
  · rw [←mul_sum,he]
  · have H := mul_le_mul_of_nonneg_left (ho i u v e) hq
    cases u <;> cases v <;> simp only [Option.elim_some,Option.elim_none,mul_zero] at H ⊢ <;> exact H

theorem zero : routed g 0 := by
  refine ⟨fun _ _ => 0,by simp,by simp,fun _ u v _ => ?_⟩
  cases u <;> cases v <;> simp

theorem path (h : Relation.ReflTransGen (linked g) a b) : routed g (delta a b) := by
  induction h with
  | refl => simpa [show delta a a = 0 by ext j; simp [delta]] using (zero (g:=g))
  | @tail b c _ e ih =>
    have h₁ := ih.add (route_step e)
    rw [show delta a b + delta b c = delta a c by ext j; simp [delta]] at h₁
    exact h₁

theorem route (h : ∀ a b, Relation.ReflTransGen (linked g) a b) (hs : ∑ i, s i = 0) :
    routed g (fun i => -s i) := by
  let f := fun a j => s a * delta a none j
  have hf (a) : routed g (f a) := by
    rcases le_total 0 (s a) with ha|ha
    · exact (path (h a none)).mul ha
    have he := (path (h none a)).mul (neg_nonneg.mpr ha)
    rwa [show (fun j => -s a * delta none a j) = f a by ext j; simp [f,delta];ring] at he
  have he (t : Finset (Idx k)) : routed g (fun j => ∑ a ∈ t, f a j) := by
    induction t using Finset.induction_on with
    | empty => simp only [sum_empty];exact zero
    | insert a t ha ih => simp only [sum_insert ha]; exact (hf a).add ih
  have eq : (fun j => ∑ a, f a j) = fun j => -s j := by
    ext j
    simp only [f,delta,mul_sub,sum_sub_distrib,←sum_mul,hs,zero_mul]
    simp [mul_ite]
  exact eq ▸ he univ

end Graviterra.Isolation.Flow

module
public import TetraStereo.ClosureJoint
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log

@[expose] public section
/-!
# Graviterra • A finite counting argument for compressed cycle tests

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

No independence or asymptotic estimate is assumed. Counting bad arrays
gives an explicit number of tests via an elementary Bernoulli bound.
-/

noncomputable section
namespace Graviterra.Cycles.Compress
open Finset
open scoped Classical

theorem halve {m z n : ℕ} (hm : 0 < m) (small : z ≤ n) (le : n ≤ (n-z)*m) :
    2 * z^m ≤ n^m := by
  have aux (k : ℕ) : (m+k)*z^k ≤ m*n^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have each : (m+k.succ)*z ≤ (m+k)*n := by
        have fresh : n ≤ (n-z)*(m+k) := le.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
        rw [Nat.sub_mul] at fresh
        have enough : z*(m+k) ≤ n*(m+k) := Nat.mul_le_mul_right _ small
        have h : n + z*(m+k) ≤ n*(m+k) := by omega
        rw [Nat.succ_eq_add_one]
        nlinarith
      calc
        _ = (m+k.succ)*z * z^k := by rw [Nat.succ_eq_add_one]; ring
        _ ≤ (m+k)*n * z^k := Nat.mul_le_mul_right _ each
        _ = ((m+k)*z^k)*n := by ring
        _ ≤ (m*n^k)*n := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  exact (Nat.le_of_mul_le_mul_left (show m*(2*z^m) ≤ m*n^m from by
    rw [← mul_assoc,mul_two]
    exact aux m) hm)

def repeats (m tests : ℕ) := m * (Nat.log 2 tests + 1)

theorem sampling {J A : Type} [Fintype J] [Fintype A] [Nonempty A] (P : J → A → Prop)
    (m : ℕ) (hm : 0 < m) (hit : ∀ j, Fintype.card A ≤ Fintype.card {a // P j a} * m) :
    ∃ f : Fin (repeats m (Fintype.card J)) → A, ∀ j, ∃ i, P j (f i) := by
  let k := Nat.log 2 (Fintype.card J) + 1
  let N := Fintype.card A
  let r := m*k
  let Bad (j : J) := {a // ¬ P j a}
  let Fail := Σ j, Fin r → Bad j
  have bound (j : J) : 2^k * Fintype.card (Fin r → Bad j) ≤ N^r := by
    have eq : Fintype.card (Bad j) = N - Fintype.card {a // P j a} :=
      Fintype.card_subtype_compl (P j)
    have good : Fintype.card {a // P j a} ≤ N := Fintype.card_subtype_le _
    have small : Fintype.card (Bad j) ≤ N := by omega
    have le : N ≤ (N-Fintype.card (Bad j))*m := by rw [eq,Nat.sub_sub_self good]; exact hit j
    rw [Fintype.card_fun,Fintype.card_fin,show r = m*k from rfl,pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (halve hm small le) _
  have few : Fintype.card Fail < Fintype.card (Fin r → A) := by
    have hs := sum_le_sum (s := univ) (fun j _ => bound j)
    rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ] at hs
    have less : Fintype.card J < 2^k := Nat.lt_pow_succ_log_self (by decide) _
    have pos : 0 < N := Fintype.card_pos
    unfold Fail
    rw [Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin]
    exact Nat.lt_of_mul_lt_mul_left (hs.trans_lt (Nat.mul_lt_mul_of_pos_right less (pow_pos pos _)))
  by_contra! no
  let project (s : Fail) (i : Fin r) := (s.2 i).val
  have sur : Function.Surjective project := by
    intro f
    obtain ⟨j,hj⟩ := no f
    exact ⟨⟨j,fun i => ⟨f i,hj i⟩⟩,rfl⟩
  exact few.not_ge (Fintype.card_le_of_surjective project sur)

variable {I J U : Type}

theorem patterns [Fintype I] [Fintype J] [Fintype U]
    (whereAt : J → U → I) (request : J → I → Bool) :
    ∃ f : Fin (repeats (2 ^ Fintype.card U) (Fintype.card J)) → I → Bool,
      ∀ j, ∃ i, ∀ u, f i (whereAt j u) = request j (whereAt j u) := by
  apply sampling (fun j (g : I → Bool) => ∀ u, g (whereAt j u) = request j (whereAt j u)) _
    (by positivity)
  intro j
  let A := {g : I → Bool // ∀ u, g (whereAt j u) = request j (whereAt j u)}
  let code (g : I → Bool) : A × (U → Bool) :=
    (⟨fun a => if a ∈ Set.range (whereAt j) then request j a else g a,
      fun u => by simp⟩, g ∘ whereAt j)
  have inj : Function.Injective code := by
    intro g f eq
    funext a
    by_cases mem : a ∈ Set.range (whereAt j)
    · obtain ⟨u,rfl⟩ := mem
      exact congrFun (congrArg Prod.snd eq) u
    · have h := congrFun (congrArg (fun x => x.1.val) eq) a
      simpa [code,mem] using h
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fun,Fintype.card_bool] at h
  rw [Fintype.card_fun,Fintype.card_bool]
  refine h.trans (le_of_eq ?_)
  congr 2
  exact Subsingleton.elim _ _

def count (T L : ℕ) := repeats (2 ^ (2*T+1)) (L^T*L)

structure Enough (σ : I → I) (B : J → Set I) (T : ℕ) : Prop where
  apart : ∀ b v, v ∈ B b → σ v ∉ B b
  sep : ∀ v w, v ≠ w → ∃ b, v ∈ B b ∧ w ∉ B b
  cover : ∀ X : Finset I, X.Nonempty → X.card ≤ T → (∀ v ∈ X, σ v ∉ X) →
    ∃ b, (X : Set I) ⊆ B b

theorem enough [Fintype I] (σ : I → I) (free : ∀ v, σ v ≠ v) {T : ℕ} (ht : 0 < T) :
    ∃ B : Fin (count T (Fintype.card I)) → Set I, Enough σ B T := by
  let J := (Fin T → I) × I
  let U := Option (Bool × Fin T)
  let whereAt (j : J) (u : U) : I := match u with
    | none => j.2
    | some (false,i) => j.1 i
    | some (true,i) => σ (j.1 i)
  let request (j : J) (i : I) := decide (i ∈ Set.range j.1)
  have size : count T (Fintype.card I) = repeats (2 ^ Fintype.card U) (Fintype.card J) := by
    simp [count,U,J]
  rw [size]
  obtain ⟨f,all⟩ := patterns whereAt request
  let B (b) := {v | f b v = true ∧ f b (σ v) = false}
  refine ⟨B,?_,?_,?_⟩
  · intro b v h h'
    exact Bool.false_ne_true (h.2.symm.trans h'.1)
  · intro v w ne
    let j : J := (fun _ => v,w)
    let i : Fin T := ⟨0,ht⟩
    obtain ⟨b,hb⟩ := all j
    have yes : f b v = true := (hb (some (false,i))).trans (decide_eq_true ⟨i,rfl⟩)
    have no : f b (σ v) = false :=
      (hb (some (true,i))).trans (decide_eq_false (fun ⟨_,eq⟩ => free v eq.symm))
    have miss : f b w = false := (hb none).trans (decide_eq_false (fun ⟨_,eq⟩ => ne eq))
    exact ⟨b,⟨yes,no⟩,fun h => Bool.false_ne_true (miss.symm.trans h.1)⟩
  · intro X ne len ok
    let _ : Nonempty X := ⟨⟨ne.choose,ne.choose_spec⟩⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card X ≤ Fintype.card (Fin T) by simpa)
    let pick (i : Fin T) := (Function.invFun e i).val
    let j : J := (pick,ne.choose)
    obtain ⟨b,hb⟩ := all j
    refine ⟨b,?_⟩
    intro v hv
    let i := e ⟨v,hv⟩
    have eq : pick i = v := congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨v,hv⟩)
    rw [← eq]
    refine ⟨(hb (some (false,i))).trans (decide_eq_true ⟨i,rfl⟩),
      (hb (some (true,i))).trans (decide_eq_false ?_)⟩
    rintro ⟨k,hk⟩
    change pick k = σ (pick i) at hk
    exact ok _ (Function.invFun e i).property (hk ▸ (Function.invFun e k).property)

end Graviterra.Cycles.Compress

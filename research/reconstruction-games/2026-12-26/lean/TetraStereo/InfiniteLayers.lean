module
public import TetraStereo.InfiniteSpectrumAll
/-! # Graviterra · The real threshold, the ceiling recurrence and singleton sharpness

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}


theorem unique_profile {S : Finset I} {q : List ℕ} (h : Profile P N S p)
    (e : Profile P N S q) : p = q := by
  induction h generalizing q with
  | end' =>
    cases e with
    | end' => rfl
    | step h _ => simp [front] at h
  | step h _ ih =>
    cases e with
    | end' => simp [front] at h
    | step _ e => rw [ih e]

theorem ceiling {m : ℕ} (hm : 0 < m) :
    Allowed l (m::p) T Y ↔
      Y ≤ T ∧ ∃ Z, Allowed l p Y Z ∧ 1+(l+1)*((Y-Z) ⌈/⌉ m) ≤ T := by
  rw [Allowed]
  constructor
  · rintro ⟨le,Z,u,hz,hu,ht⟩
    exact ⟨le,Z,hz,le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ ((ceilDiv_le_iff_le_mul hm).mpr (by omega : Y-Z ≤ m*u))) 1) ht⟩
  rintro ⟨le,Z,hz,ht⟩
  have h : Y-Z ≤ m*((Y-Z) ⌈/⌉ m) := (ceilDiv_le_iff_le_mul hm).mp le_rfl
  exact ⟨le,Z,_,hz,by omega,ht⟩

theorem singletons (l m : ℕ) :
    cap l (List.replicate m 1) = ∑ j ∈ range m, (l+1)^j := by
  induction m with
  | zero => simp [cap]
  | succ m ih =>
    rw [List.replicate_succ,cap,ih,sum_range_succ']
    simp only [pow_succ',←mul_sum,pow_zero]
    ring

theorem all_real {V : Type} [Fintype V] {C : Set V → Set V} (hc : Closed C) (z : V) (A : Set V) :
    (∀ r : ℝ, 0 ≤ r → Released C z A r) ↔
      ∃! p, Profile (wins C z A) (losses C z A) univ p := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (release_profile hc z A).mp fun l => h l (Nat.cast_nonneg _)
    exact ⟨p,hp,fun _ e => unique_profile e hp⟩
  rintro ⟨p,hp,_⟩ r hr
  have := (bounds hp (fun _ => Set.disjoint_left.mpr
    (fun _ h h' => h' (hc.ext _ (Or.inr h)))) ⌈r⌉₊).1
  obtain ⟨x,cost,ok⟩ := Digits.tighten (Nat.le_ceil r) this
  refine ⟨_,(robust_iff hc hr z A _ _).mp ⟨x,cost,fun i hi => ?_⟩⟩
  have e (a : A) (j : Poles C z) :
      rowGap (wins C z A) (losses C z A) r a j = pencil C z r a.val j := by
    simp only [rowGap,wins,losses,Set.mem_ofPred,pencil,coeff]
    split_ifs <;> simp_all
  have hl := ok ⟨i,hi⟩ trivial
  simp_rw [e] at hl
  exact hl

end Graviterra.Capped.Depth


module
public import TetraStereo.ExactTimes

@[expose] public section
/-!
# Graviterra · Tie-free realization of a winning ray

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

For a fixed target, placing every rival ahead of it on ties preserves
exactly the strict comparisons that certify a win. This can be done
simultaneously for every rival set and every prefix of a finite horizon.
-/
noncomputable section
namespace Graviterra.Rigidity
open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Resolution
open Graviterra.DelaySpectrum
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D]
variable {s t : V → D → ℕ} {i : V} {A : Set V} {T : ℕ}

omit [Fintype V] in
private theorem same_unary (strict : StrictOrders s) (refined : Refines s t T)
    (pos : 1 ≤ T) : SameOrders s t := by
  intro d a b
  let e (j : D) := if j = d then 1 else 0
  have h : cost e = 1 := by simp [cost,e]
  have lt (a b : V) (l : s a d < s b d) : t a d < t b d := by
    have cmp := (refined ⟨e,by rw [h]; exact Nat.zero_lt_one,by rw [h]; exact pos⟩).2 a b
    change score (s a) e < score (s b) e → score (t a) e < score (t b) e at cmp
    simp [score,e] at cmp
    exact cmp l
  constructor
  · intro le
    rcases le.eq_or_lt with eq|h
    · exact (congrArg (fun j => t j d) (strict d eq)).le
    exact (lt a b h).le
  · exact fun le => le_of_not_gt (fun bad => (lt b a bad).not_ge le)

/-- Ties may all be resolved against one designated target. This preserves
its strict victories over every rival and all implications into the target
at every prefix, and yields anti-exchange throughout the horizon. -/
theorem target_refinement (strict : StrictOrders s) (i : V) (T : ℕ) (pos : 1 ≤ T) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      Refines s t T ∧ (∀ m ≤ T, anti t m) ∧
      (∀ w : Word D T, ∀ a, score (t a) w.val < score (t i) w.val ↔
        score (s a) w.val < score (s i) w.val) ∧
      ∀ m ≤ T, ∀ A, i ∈ closedBy t m A ↔ i ∈ closedBy s m A := by
  obtain ⟨t,refined,ties⟩ := prioritize s T (fun j => if j = i then 0 else 1)
  have same := same_unary strict refined pos
  have cmp (w : Word D T) (a : V) : score (t a) w.val < score (t i) w.val ↔
      score (s a) w.val < score (s i) w.val := by
    refine ⟨?_,(refined w).2 a i⟩
    intro lt
    have ne : a ≠ i := by rintro rfl; exact (Nat.lt_irrefl _) lt
    by_contra! le
    exact (ties w i a le (by simp [ne])).not_ge lt.le
  refine ⟨t,same,same.strict strict,same.base,refined,
    fun _ h => anti_of_refines refined h,cmp,?_⟩
  intro m hm A
  refine ⟨fun he => subset_of_refines refined hm A he,?_⟩
  intro he w
  obtain ⟨a,ha,le⟩ := he w
  exact ⟨a,ha,le_of_not_gt (fun bad => le.not_gt ((cmp
    ⟨w.val,w.property.1,w.property.2.trans hm⟩ a).mp bad))⟩

private theorem lift_wins {u : V → D → ℕ} {B : ℕ} (same : SameOrders s u)
    (strict : StrictOrders u) (i : V) (L : ℕ) (pos : 0 < B) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      (∀ w : Word D L, Function.Injective (fun a => score (t a) w.val)) ∧
      (∀ w : Word D B, ∀ A : Set V, (∀ a ∈ A, score (t a) w.val < score (t i) w.val) ↔
        ∀ a ∈ A, score (u a) w.val < score (u i) w.val) ∧
      ∀ m ≤ B, ∀ A, i ∈ closedBy t m A ↔ i ∈ closedBy u m A := by
  obtain ⟨t,h,st,base,refined,_,cmp,keep⟩ :=
    target_refinement strict i (max B L) (pos.trans_le (le_max_left _ _))
  have ht : SameOrders s t := fun d a b => (same d a b).trans (h d a b)
  refine ⟨t,ht,st,base.trans same.base,?_,?_,fun m hm => keep m (le_max_of_le_left hm)⟩
  · intro w
    exact (refined ⟨w.val,w.property.1,le_max_of_le_right w.property.2⟩).1
  intro w A
  exact forall_congr' fun a => forall_congr' fun (_ : a ∈ A) =>
    cmp ⟨w.val,w.property.1,le_max_of_le_left w.property.2⟩ a

/-- The winning frequency can be prescribed with complete score
separation through an independently selected finite horizon. -/
theorem strict_winning_ray (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (S : Finset D)
    (cover : ∀ a ∈ A, ∃ d ∈ S, s a d < s i d)
    (priv : ∀ d ∈ S, ∃ a ∈ A, ∀ e ∈ S, e ≠ d → s i e < s a e)
    (x : D → ℕ) (supp : ∀ d, d ∈ S ↔ x d ≠ 0)
    (pos : 0 < cost x) (B : ℕ) (hb : cost x ≤ B) (L : ℕ) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      (∀ w : Word D L, Function.Injective (fun a => score (t a) w.val)) ∧
      ∀ w : Word D B, (∀ a ∈ A, score (t a) w.val < score (t i) w.val) ↔
        ∀ d, cost x * w.val d = cost w.val * x d := by
  obtain ⟨u,same,st,_,ray⟩ := winning_ray strict out hit S cover priv x supp pos B hb
  obtain ⟨t,ht,st',base,inj,win,_⟩ := lift_wins same st i L (pos.trans_le hb)
  exact ⟨t,ht,st',base,inj,fun w => (win w A).trans (ray w)⟩

/-- The unique primitive first winning count vector, all of its wins
through B, and a tie-free score ranking through L are simultaneous. -/
theorem strict_primitive_delay (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (S : Finset D)
    (cover : ∀ a ∈ A, ∃ d ∈ S, s a d < s i d)
    (priv : ∀ d ∈ S, ∃ a ∈ A, ∀ e ∈ S, e ≠ d → s i e < s a e)
    (x : D → ℕ) (supp : ∀ d, d ∈ S ↔ x d ≠ 0)
    (pos : 0 < cost x) (B : ℕ) (hb : cost x ≤ B) (prim : univ.gcd x = 1) (L : ℕ) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      (∀ w : Word D L, Function.Injective (fun a => score (t a) w.val)) ∧
      i ∈ closedBy t (cost x - 1) A ∧ i ∉ closedBy t (cost x) A ∧
      ∀ w : Word D B, (∀ a ∈ A, score (t a) w.val < score (t i) w.val) ↔
        ∃ k : ℕ, 0 < k ∧ ∀ d, w.val d = k * x d := by
  obtain ⟨u,same,st,_,early,exit,ray⟩ :=
    primitive_delay strict out hit S cover priv x supp pos B hb prim
  obtain ⟨t,ht,st',base,inj,win,keep⟩ := lift_wins same st i L (pos.trans_le hb)
  exact ⟨t,ht,st',base,inj,(keep _ ((Nat.sub_le _ 1).trans hb) A).mpr early,
    fun h => exit ((keep _ hb A).mp h),fun w => (win w A).trans (ray w)⟩

#print axioms target_refinement
#print axioms strict_winning_ray
#print axioms strict_primitive_delay

end Graviterra.Rigidity
end

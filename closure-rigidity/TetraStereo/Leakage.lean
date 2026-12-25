module
public import TetraStereo.StrictRays

@[expose] public section
/-!
# Graviterra · The cost of isolating a winning ray

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A strict win has a positive integer margin. After enough copies, a
one-letter perturbation cannot remove that win. The two directions give
separate necessary bounds on the upward and downward score gaps of every
support probe, measured in units of the initial margin.
-/
noncomputable section
namespace Graviterra.Rigidity
open Finset Replication.FiniteBudget Graviterra.Scores
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D]
variable {s : V → D → ℕ} {i : V} {A : Set V} {x w : D → ℕ} {d e : D}
variable {ρ k B : ℕ}

/-- The largest loss against a rival caused by deleting one copy of d. -/
def deleteGap (s : V → D → ℕ) (i : V) (A : Set V) (d : D) : ℕ :=
  (univ.filter (fun a => a ∈ A)).sup (fun a => s i d - s a d)

/-- The largest loss against a rival caused by adding one copy of d. -/
def addGap (s : V → D → ℕ) (i : V) (A : Set V) (d : D) : ℕ :=
  (univ.filter (fun a => a ∈ A)).sup (fun a => s a d - s i d)

private theorem perturbed (he : 0 < x e) (same : w e = k * x e)
    (ne : cost w ≠ k * cost x) : ¬ ∀ j, cost x * w j = cost w * x j := by
  intro ray
  apply ne
  apply Nat.eq_of_mul_eq_mul_right he
  rw [← ray,same]
  ring

private theorem add_letter {y : D → ℕ} (d : D)
    (delta : ∀ j, w j + (if j = d then 1 else 0) = y j) :
    cost w + 1 = cost y ∧ ∀ v : D → ℕ, score v w + v d = score v y := by
  have eq : y = fun j => w j + (if j = d then 1 else 0) := funext fun j => (delta j).symm
  rw [eq]
  constructor
  · simp [cost,sum_add_distrib]
  intro v
  simp [score,add_mul,sum_add_distrib]

private theorem count_scale (x : D → ℕ) (k : ℕ) :
    cost (fun j => k * x j) = k * cost x ∧
    ∀ v, score v (fun j => k * x j) = k * score v x := by
  simp only [cost,score,mul_sum,Nat.mul_assoc,forall_const,and_self]

/-- Delete one letter after enough copies. The new winning direction
has exactly one less unit of cost than those copies. -/
theorem deletion_escape (margin : ∀ a ∈ A, score (s a) x + ρ ≤ score (s i) x)
    (positive : 0 < ρ) (hd : 0 < x d) (he : 0 < x e) (ne : e ≠ d) :
    ∃ w : D → ℕ, cost w + 1 = (deleteGap s i A d / ρ + 1) * cost x ∧
      0 < cost w ∧ (∀ a ∈ A, score (s a) w < score (s i) w) ∧
      ¬ ∀ j, cost x * w j = cost w * x j := by
  let k := deleteGap s i A d / ρ + 1
  let w (j : D) := k * x j - (if j = d then 1 else 0)
  have diff (j : D) : w j + (if j = d then 1 else 0) = k * x j := by
    apply Nat.sub_add_cancel
    split
    · subst j
      exact Nat.mul_pos (Nat.succ_pos _) hd
    exact Nat.zero_le _
  obtain ⟨cw,ev⟩ := add_letter (y := fun j => k * x j) d diff
  rw [(count_scale x k).1] at cw
  have we : w e = k * x e := by simp [w,ne]
  have pw : 0 < cost w := lt_of_lt_of_le
    (show 0 < w e by rw [we]; exact Nat.mul_pos (Nat.succ_pos _) he)
    (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ e))
  refine ⟨w,cw,pw,?_,perturbed he we (by omega)⟩
  intro a ha
  have bound : s i d - s a d ≤ deleteGap s i A d :=
    le_sup (f := fun b => s i d - s b d) (mem_filter.mpr ⟨mem_univ _,ha⟩)
  have gap : s i d - s a d < k * ρ := by
    rw [Nat.mul_comm k]
    exact bound.trans_lt (Nat.lt_mul_div_succ _ positive)
  have lead := Nat.mul_le_mul_left k (margin a ha)
  rw [Nat.mul_add] at lead
  have row (j : V) : score (s j) w + s j d = k * score (s j) x :=
    (ev (s j)).trans ((count_scale x k).2 _)
  have := row i
  have := row a
  omega

/-- Add one letter, allowing d to lie outside the support of x. -/
theorem addition_escape (margin : ∀ a ∈ A, score (s a) x + ρ ≤ score (s i) x)
    (positive : 0 < ρ) (he : 0 < x e) (ne : e ≠ d) :
    ∃ w : D → ℕ, cost w = (addGap s i A d / ρ + 1) * cost x + 1 ∧
      (∀ a ∈ A, score (s a) w < score (s i) w) ∧
      ¬ ∀ j, cost x * w j = cost w * x j := by
  let k := addGap s i A d / ρ + 1
  let w (j : D) := k * x j + (if j = d then 1 else 0)
  obtain ⟨cw,ev⟩ := add_letter (w := fun j => k * x j) (y := w) d (fun _ => rfl)
  rw [(count_scale x k).1] at cw
  have we : w e = k * x e := by simp [w,ne]
  refine ⟨w,cw.symm,?_,perturbed he we (by omega)⟩
  intro a ha
  have bound : s a d - s i d ≤ addGap s i A d :=
    le_sup (f := fun b => s b d - s i d) (mem_filter.mpr ⟨mem_univ _,ha⟩)
  have gap : s a d - s i d < k * ρ := by
    rw [Nat.mul_comm k]
    exact bound.trans_lt (Nat.lt_mul_div_succ _ positive)
  have lead := Nat.mul_le_mul_left k (margin a ha)
  rw [Nat.mul_add] at lead
  have row (j : V) : score (s j) w = k * score (s j) x + s j d := by
    rw [← ev,(count_scale x k).2]
  rw [row,row]
  omega

/-- For every probe with a different positive coordinate, isolation
through B forces this lower bound on the largest adverse gap.
If d itself occurs, the opposite gap also has a lower bound. A bound can vanish for small B. -/
theorem isolation_price (margin : ∀ a ∈ A, score (s a) x + ρ ≤ score (s i) x)
    (positive : 0 < ρ) (he : 0 < x e) (ne : e ≠ d)
    (isolates : ∀ w : Word D B, (∀ a ∈ A, score (s a) w.val < score (s i) w.val) →
      ∀ j, cost x * w.val j = cost w.val * x j) :
    ((B-1) / cost x) * ρ ≤ addGap s i A d ∧
    (0 < x d → ((B+1) / cost x) * ρ ≤ deleteGap s i A d) := by
  have pos : 0 < cost x := lt_of_lt_of_le he
    (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ e))
  constructor
  · obtain ⟨w,cw,win,off⟩ := addition_escape margin positive he ne
    have more : B < cost w := by
      by_contra! h
      exact off (isolates ⟨w,by omega,h⟩ win)
    apply (Nat.le_div_iff_mul_le positive).mp
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_eq_add_one]
    have := Nat.mul_pos (Nat.succ_pos (addGap s i A d / ρ)) pos
    rw [Nat.succ_eq_add_one] at this
    omega
  intro hd
  obtain ⟨w,cw,pw,win,off⟩ := deletion_escape margin positive hd he ne
  have more : B < cost w := by
    by_contra! h
    exact off (isolates ⟨w,pw,h⟩ win)
  apply (Nat.le_div_iff_mul_le positive).mp
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.succ_eq_add_one]
  omega

/-- With at least two probes, no winning direction can stay isolated at
every horizon for one fixed score table. -/
theorem no_global_ray [Nontrivial D] (pos : 0 < cost x)
    (win : ∀ a ∈ A, score (s a) x < score (s i) x) :
    ∃ w : D → ℕ, 0 < cost w ∧ (∀ a ∈ A, score (s a) w < score (s i) w) ∧
      ¬ ∀ j, cost x * w j = cost w * x j := by
  obtain ⟨e,he⟩ : ∃ e, 0 < x e := by
    by_contra! none
    simp [cost,fun e => Nat.eq_zero_of_le_zero (none e)] at pos
  obtain ⟨d,ne⟩ := exists_ne e
  obtain ⟨w,cw,hw,off⟩ := addition_escape (s := s) (i := i) (A := A)
    (ρ := 1) win Nat.zero_lt_one he ne.symm
  exact ⟨w,by omega,hw,off⟩

#print axioms deletion_escape
#print axioms addition_escape
#print axioms isolation_price
#print axioms no_global_ray

end Graviterra.Rigidity
end

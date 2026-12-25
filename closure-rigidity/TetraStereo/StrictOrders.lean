module
public import TetraStereo.Spectrum

@[expose] public section
/-!
# Graviterra · The full delay spectrum on fixed strict probe rankings

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Only the numerical gaps change. The probe set and the complete ordering on
every probe are held fixed, with no extra hypotheses on the number of probes.
-/

noncomputable section
namespace Graviterra.DelaySpectrum
open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Resolution
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D]
variable {s t : V → D → ℕ} {i x : V} {A : Set V}

def SameOrders (s t : V → D → ℕ) : Prop :=
  ∀ d a b, s a d ≤ s b d ↔ t a d ≤ t b d

def StrictOrders (s : V → D → ℕ) : Prop :=
  ∀ d, Function.Injective (fun j => s j d)

omit [Fintype V] in
theorem SameOrders.base (same : SameOrders s t) : closedBy t 1 = closedBy s 1 := by
  funext B
  ext j
  constructor
  · intro h w
    obtain ⟨d, ev⟩ := sole_probe (s := s) w
    obtain ⟨a,ha,le⟩ := coordinate_of_forced h d
    exact ⟨a,ha,by rw [ev,ev]; exact (same d j a).mpr le⟩
  · intro h w
    obtain ⟨d, ev⟩ := sole_probe (s := t) w
    obtain ⟨a,ha,le⟩ := coordinate_of_forced h d
    exact ⟨a,ha,by rw [ev,ev]; exact (same d j a).mp le⟩

omit [Fintype V] [Fintype D] in
theorem SameOrders.strict (same : SameOrders s t) (strict : StrictOrders s) :
    StrictOrders t := by
  intro d a b eq
  exact strict d (le_antisymm ((same d a b).mpr (le_of_eq eq))
    ((same d b a).mpr (le_of_eq eq.symm)))

private def scale (s : V → D → ℕ) : ℕ :=
  univ.sup (fun j => univ.sup (s j)) + 1

private theorem below_scale (s : V → D → ℕ) (j : V) (d : D) :
    s j d < scale s :=
  Nat.lt_succ_of_le ((le_sup (f := s j) (mem_univ d)).trans
    (le_sup (f := fun k => univ.sup (s k)) (mem_univ j)))

private def gap (s : V → D → ℕ) (i : V) (L : ℕ) (B : D → ℕ) (a : V) (d : D) : ℕ :=
  if s a d < s i d then s a d else if s a d = s i d then L else B d + s a d + 1

omit [Fintype V] [Fintype D] in
private theorem gap_self (s : V → D → ℕ) (i : V) (L : ℕ) (B : D → ℕ) (d : D) :
    gap s i L B i d = L := by simp [gap]

private theorem gap_same {L : ℕ} {B : D → ℕ} (h : scale s ≤ L) (u : ∀ d, L ≤ B d) :
    SameOrders s (gap s i L B) := by
  intro d a b
  have hi := below_scale s i d
  have hu := u d
  unfold gap
  split_ifs <;> omega

omit [Fintype V] in
private theorem high (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (d : D) :
    ∃ a ∈ A, s i d < s a d := by
  obtain ⟨a,ha,le⟩ := coordinate_of_forced hit d
  exact ⟨a,ha,lt_of_le_of_ne le (fun eq => out ((strict d eq).symm ▸ ha))⟩

omit [Fintype V] in
private theorem wins_column {B : Set V} (out : i ∉ closedBy s 1 B) :
    ∃ d : D, ∀ a ∈ B, s a d < s i d := by
  by_contra! all
  apply out
  intro w
  obtain ⟨d, ev⟩ := sole_probe (s := s) w
  obtain ⟨a,ha,le⟩ := all d
  exact ⟨a,ha,by rw [ev,ev]; exact le⟩

omit [Fintype V] in
private theorem lower_fixed (Y : D) (k L : ℕ) (self : ∀ d, t i d = L)
    (solo : ∃ a ∈ A, t i Y ≤ t a Y)
    (large : ∀ d, d ≠ Y → ∃ a ∈ A, k * L ≤ t a d) :
    i ∈ closedBy t k A := by
  intro w
  by_cases h : ∃ d, d ≠ Y ∧ w.val d ≠ 0
  · obtain ⟨d,ne,hw⟩ := h
    obtain ⟨a,ha,heavy⟩ := large d ne
    refine ⟨a,ha,le_trans ?_ (heavy.trans (large_column d w.val hw (t a)))⟩
    simp only [score,self,← sum_mul]
    exact Nat.mul_le_mul_right _ w.property.2
  obtain ⟨a,ha,le⟩ := solo
  refine ⟨a,ha,sum_le_sum ?_⟩
  intro d _
  by_cases e : d = Y
  · subst d
    exact Nat.mul_le_mul_left _ le
  have zero : w.val d = 0 := Classical.byContradiction fun ne => h ⟨d,e,ne⟩
  simp [zero]

omit [Fintype V] in
private theorem upper_fixed (X Y : D) (k : ℕ)
    (bounds : ∀ a ∈ A, t a X + k * t a Y < t i X + k * t i Y) :
    i ∉ closedBy t (k+1) A := by
  let unit (d j : D) := if j = d then 1 else 0
  let word (j : D) := unit X j + k * unit Y j
  have eval (a : V) : score (t a) word = t a X + k * t a Y := by
    simp [score,word,unit,add_mul,sum_add_distrib]
  have size : cost word = k+1 := by
    simp [cost,word,unit,sum_add_distrib,add_comm]
  intro force
  obtain ⟨a,ha,le⟩ := force ⟨word,by omega,by omega⟩
  change score (t i) word ≤ score (t a) word at le
  rw [eval,eval] at le
  exact (bounds a ha).not_ge le

/-- A prescribed first win, with the original strict ordering on every probe. -/
theorem strict_prescribed (strict : StrictOrders s) (w : Witness (closedBy s 1) i x A)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ closedBy t 1 = closedBy s 1 ∧
      i ∈ closedBy t k A ∧ i ∉ closedBy t (k+1) A := by
  obtain ⟨X,hX⟩ := wins_column w.2.2.2.1
  obtain ⟨Y,hY⟩ := wins_column w.2.2.2.2
  have low : s x Y < s i Y := hY x rfl
  let N := scale s
  let L := (k+1) * N
  let B (d : D) := if d = Y then L else k * L
  let t := gap s i L B
  have nle : N ≤ L := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  have kle : L ≤ k * L := Nat.le_mul_of_pos_left _ hk
  have same : SameOrders s t := gap_same nle (fun d => by unfold B; split <;> omega)
  have self (d) : t i d = L := gap_self _ _ _ _ d
  refine ⟨t,same,same.base,?_,?_⟩
  · apply lower_fixed Y k L self
    · apply coordinate_of_forced
      rw [same.base]
      exact w.2.2.1
    intro d ne
    obtain ⟨a,ha,hi⟩ := high strict w.1 w.2.2.1 d
    refine ⟨a,ha,?_⟩
    simp only [t,gap,B,ite_eq_right hi.not_gt,ite_eq_right hi.ne',ite_eq_right ne]
    omega
  · have bound (a : V) (d : D) : t a d ≤ B d + N := by
      have ha : s a d < N := below_scale _ _ _
      have hB : L ≤ B d := by unfold B; split <;> omega
      unfold t gap
      split_ifs <;> omega
    have decomp : L = k * N + N := Nat.succ_mul _ _
    apply upper_fixed X Y k
    intro a ha
    rw [self,self]
    by_cases eq : a = x
    · subst a
      have bx : t x X ≤ k * L + N := by
        have u := bound x X
        unfold B at u
        split at u <;> omega
      have by' : t x Y < N := by
        rw [show t x Y = s x Y by simp [t,gap,low]]
        exact below_scale _ _ _
      have lt := Nat.mul_lt_mul_of_pos_left by' hk
      omega
    have lowX := hX a ⟨ha,eq⟩
    have bx : t a X < N := by
      rw [show t a X = s a X by simp [t,gap,lowX]]
      exact below_scale _ _ _
    have by' : t a Y ≤ L + N := by simpa only [B,ite_true] using bound a Y
    have le := Nat.mul_le_mul_left k by'
    rw [Nat.mul_add] at le
    omega

/-- The same probe orders also permit all implications into the given label
to persist simultaneously. This is a root-specific version of the stable
embedding consequence of Richter and Rogers, Theorem 3. -/
theorem strict_forever (strict : StrictOrders s) (i : V) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ closedBy t 1 = closedBy s 1 ∧
      ∀ n, 1 ≤ n → ∀ A, i ∈ closedBy t n A ↔ i ∈ closedBy s 1 A := by
  let L := scale s
  let B := fun _ : D => (Fintype.card V + 1) * L
  let t := gap s i L B
  have same : SameOrders s t :=
    gap_same le_rfl (fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine ⟨t,same,same.base,?_⟩
  intro n hn S
  constructor
  · intro h
    have hit := decrease t hn S h
    rw [same.base] at hit
    exact hit
  intro h w
  by_cases mem : i ∈ S
  · exact ⟨i,mem,le_rfl⟩
  let T := univ.filter (fun a => a ∈ S)
  have test (a : V) : a ∈ T ↔ a ∈ S := by simp [T]
  have mass (d : D) : T.card * t i d ≤ ∑ a ∈ T, t a d := by
    obtain ⟨a,ha,hi⟩ := high strict mem h d
    apply le_trans _ (single_le_sum (f := fun j => t j d)
      (fun _ _ => Nat.zero_le _) ((test a).mpr ha))
    have cap : T.card ≤ Fintype.card V + 1 := (card_le_univ T).trans (Nat.le_succ _)
    have bound : T.card * L ≤ B d := Nat.mul_le_mul_right L cap
    rw [show t i d = L from gap_self _ _ _ _ d]
    simp only [t,gap,ite_eq_right hi.not_gt,ite_eq_right hi.ne']
    omega
  have total : (∑ _a ∈ T, score (t i) w.val) ≤ ∑ a ∈ T, score (t a) w.val := by
    unfold score
    rw [sum_comm,sum_comm (s := T)]
    apply sum_le_sum
    intro d _
    rw [sum_const,smul_eq_mul,← mul_sum,mul_left_comm]
    exact Nat.mul_le_mul_left _ (mass d)
  obtain ⟨d,_⟩ : ∃ d, w.val d ≠ 0 := by
    by_contra! zero
    have pos := w.property.1
    simp [cost,zero] at pos
  obtain ⟨a,ha,_⟩ := high strict mem h d
  by_contra! bad
  apply not_lt_of_ge total
  exact sum_lt_sum_of_nonempty ⟨a,(test a).mpr ha⟩ (fun j hj => bad j ((test j).mp hj))

/-- Fix *any* strict realization and any forcing witness with an indispensable
but insufficient member. Every later first-win cost, as well as no win at all,
occurs while keeping every probe ordering of the input. -/
theorem strict_spectrum (strict : StrictOrders s) (w : Witness (closedBy s 1) i x A) :
    (∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      ∀ n, 1 ≤ n → i ∈ closedBy t n A) ∧
    ∀ k, 1 ≤ k → ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧
      closedBy t 1 = closedBy s 1 ∧ i ∈ closedBy t k A ∧ i ∉ closedBy t (k+1) A := by
  constructor
  · obtain ⟨t,same,base,stable⟩ := strict_forever strict i
    exact ⟨t,same,same.strict strict,base,fun n hn => (stable n hn A).mpr w.2.2.1⟩
  · intro k hk
    obtain ⟨t,same,base,low,win⟩ := strict_prescribed strict w k hk
    exact ⟨t,same,same.strict strict,base,low,win⟩

#print axioms strict_prescribed
#print axioms strict_forever
#print axioms strict_spectrum

end Graviterra.DelaySpectrum
end

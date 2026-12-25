module
public import TetraStereo.NoCharge

/-!
# Graviterra · Deterministic path orders for simultaneous hit capacities

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

An activation orientation determines one order that pays all support-path
counts row by row. Each edge has a further integral bill shared between its
endpoints. On a graph with unit weights this gives an exact description of
the feasible capacities. The minimal vectors distinguish edge orientations.
-/
@[expose] public section
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
universe u v
variable {I : Type u} [Fintype I]

/-- Replace each positive weight by one. -/
def unitSupport (G : Graph I) : Graph I where
  q i j := min 1 (G.q i j)
  symm i j := by rw [G.symm]
  diag i := by simp [G.diag]

/-- Finite alphabets of any size are allowed. Capacities count positive
occurrences, with multiplicity, separately for each row. -/
def HitFeasible (G : Graph I) (N : I → ℕ) : Prop :=
  ∃ (J : Type u) (_inst : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧ hits g w ≤ N

private theorem breakTies (r : I → ℕ) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i j, r i < r j → f i < f j := by
  let e := Fintype.equivFin I
  let f := fun i => r i * Fintype.card I + (e i).val
  have lt (i j : I) (h : r i < r j) : f i < f j := by
    have bound := Nat.mul_le_mul_right (Fintype.card I) h
    rw [Nat.succ_mul] at bound
    have := (e i).isLt
    unfold f
    omega
  refine ⟨f, ?_, lt⟩
  intro i j eq
  rcases lt_trichotomy (r i) (r j) with l|l|l
  · exact ((lt i j l).ne eq).elim
  · unfold f at eq
    rw [l] at eq
    exact e.injective (Fin.ext (Nat.add_left_cancel eq))
  · exact ((lt j i l).ne eq.symm).elim

/-- One order and a nonnegative integral allocation of residual edge
charges work simultaneously for all rows. The counts in this statement
use the simple support, even for a graph with larger edge weights. -/
theorem activation_order {J : Type v} [Fintype J]
    (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ (f : I → ℕ) (e : I → I → ℕ), Function.Injective f ∧
      (∀ i j, G.q i j = 0 → e i j = 0) ∧
      (∀ i, paths (unitSupport G) f i + ∑ j, e i j ≤ hits g w i) ∧
      ∀ i j, f i < f j →
        e i j + e j i = (G.q i j - 1) * paths (unitSupport G) f i := by
  obtain ⟨d,r,nz,budget,sep,edge⟩ := activation_supported G g hg w hw
  obtain ⟨f,inj,lt⟩ := breakTies r
  let a := paths (unitSupport G) f
  let y := fun i j => if f j < f i ∧ 0 < G.q i j then a j else 0
  have recA (i : I) : a i = 1 + ∑ j, y i j := by
    change paths _ _ i = _
    rw [paths]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases p : 0 < G.q i j
    · by_cases h : f j < f i <;> simp [unitSupport, y, p, h, min_eq_left (show 1 ≤ G.q i j by omega), a]
    · have z := Nat.eq_zero_of_not_pos p
      simp [unitSupport, y, z]
  have forward (i j : I) (p : 0 < G.q i j) (h : f i < f j) : r i < r j :=
    lt_of_le_of_ne (le_of_not_gt (fun b => h.not_ge (lt j i b).le)) (sep i j p)
  -- At every outgoing edge the tail's *other* charges already pay
  -- for all incoming paths, including the singleton.
  have bound (i : I) : ∀ j, f i < f j → 0 < G.q i j →
      a i ≤ d j i ∧ G.q i j * a i ≤ d i j + d j i := by
    induction i using (measure f).wf.induction with
    | h i ih =>
      intro j hij p
      have low : a i + d i j ≤ 1 + ∑ k, d i k := by
        rw [recA, Nat.add_assoc, ← sum_erase_add _ (y i) (mem_univ j),
            ← sum_erase_add _ (d i) (mem_univ j)]
        have zero : y i j = 0 := by simp [y, not_lt.mpr hij.le]
        rw [zero, Nat.add_zero]
        apply Nat.add_le_add_left
        apply Nat.add_le_add_right
        apply sum_le_sum
        intro k _
        unfold y
        split
        · rename_i h
          exact (ih k h.1 i h.1 (by rw [G.symm]; exact h.2)).1
        · exact Nat.zero_le _
      obtain ⟨h₁,h₂⟩ := edge i j p (forward i j p hij)
      dsimp only at h₁ h₂
      exact ⟨by omega, (Nat.mul_le_mul_left _ (show a i ≤ 1 + (∑ k, d i k) - d i j by
        omega)).trans h₂⟩
  let z := fun i j => d i j - y i j
  have decomp (i j : I) : y i j + z i j = d i j := by
    apply Nat.add_sub_of_le
    unfold y
    split
    · rename_i h
      exact (bound j i h.1 (by rw [G.symm]; exact h.2)).1
    · exact Nat.zero_le _
  let cost := fun i j => (G.q i j - 1) * a i
  have paid (i j : I) (h : f i < f j) : cost i j ≤ z i j + z j i := by
    by_cases p : 0 < G.q i j
    · have rev : 0 < G.q j i := by rwa [G.symm]
      have first := decomp i j
      have second := decomp j i
      rw [show y i j = 0 by simp [y, not_lt.mpr h.le]] at first
      rw [show y j i = a i by simp [y, h, rev]] at second
      have full := (bound i j h p).2
      unfold cost
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    · simp [cost,Nat.eq_zero_of_not_pos p]
  -- Trim any unused residual at the later endpoint after taking as
  -- much as possible from the earlier one.
  let e := fun i j => if f i < f j then min (z i j) (cost i j) else cost j i - z j i
  have small (i j : I) : e i j ≤ z i j := by
    rcases lt_trichotomy (f i) (f j) with h|h|h
    · simp [e, h]
    · obtain rfl := inj h
      simp [e, cost, G.diag]
    · have := paid j i h
      rw [show e i j = cost j i - z j i by simp [e, not_lt.mpr h.le]]
      omega
  refine ⟨f,e,inj,?_,?_,?_⟩
  · intro i j zero
    apply Nat.eq_zero_of_le_zero
    exact (small i j).trans (by simp [z,nz i j zero])
  · intro i
    change a i + _ ≤ _
    rw [recA,Nat.add_assoc,← sum_add_distrib]
    apply le_trans _ (budget i)
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro j _
    exact (Nat.add_le_add_left (small i j) _).trans_eq (decomp i j)
  · intro i j h
    change e i j + e j i = cost i j
    simp only [e,ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
    omega

/-- A feasible capacity vector on a simple graph contains a single
deterministic order vector, and each such vector is attained. -/
theorem unit_hit_iff (G : Graph I) (unit : ∀ i j, G.q i j ≤ 1) (N : I → ℕ) :
    HitFeasible G N ↔ ∃ f : I → ℕ, Function.Injective f ∧ paths G f ≤ N := by
  constructor
  · rintro ⟨J,_,g,w,legal,win,budget⟩
    obtain ⟨f,e,inj,_,fit,_⟩ := activation_order G g legal w win
    have same : unitSupport G = G := by
      unfold unitSupport
      simp [min_eq_right (unit _ _)]
    rw [same] at fit
    refine ⟨f,inj,fun i => ?_⟩
    exact (Nat.le_add_right _ _).trans ((fit i).trans (budget i))
  · rintro ⟨f,inj,fit⟩
    let g := gains (ordered G f)
    have legal := legal_gains (order_form G f inj)
    refine ⟨I,inferInstance,g,paths G f,legal,fun i => ?_,fun i => ?_⟩
    · change 0 < ∑ j, gains (ordered G f) i j * (paths G f j : ℝ)
      rw [unit_totals]
      exact zero_lt_one
    have diag (j : I) : 0 < g j j := by simp [g,gains,ordered]
    have eq : hits g (paths G f) i = paths G f i := by
      unfold hits
      rw [sum_eq_single i, ite_eq_left (diag i)]
      · intro j _ ne
        exact ite_eq_right (fun h => ne (legal.single _ _ _ (diag j) h))
      · simp
    exact eq.le.trans (fit i)

/-- On any weighted graph the ordered path vectors form an antichain.
A coordinatewise comparison forces agreement on every edge. -/
theorem paths_antichain (G : Graph I) (f t : I → ℕ)
    (hf : Function.Injective f) (ht : Function.Injective t)
    (le : paths G f ≤ paths G t) :
    paths G f = paths G t ∧ ∀ i j, 0 < G.q i j → (f i < f j ↔ t i < t j) := by
  let bill (s : I → ℕ) (i j : I) := if s j < s i then G.q i j * paths G s j else 0
  have row (s : I → ℕ) (i : I) : paths G s i = 1 + ∑ j, bill s i j := by
    rw [paths]
    rfl
  have preserved (i : I) : paths G f i = paths G t i ∧
      ∀ j, 0 < G.q i j → t i < t j → f i < f j := by
    induction i using (measure t).wf.induction with
    | h i ih =>
      have ge (j : I) : bill t i j ≤ bill f i j := by
        by_cases p : 0 < G.q i j
        · by_cases lt : t j < t i
          · obtain ⟨same,dir⟩ := ih j lt
            have fj := dir i (by rwa [G.symm]) lt
            simp [bill,lt,fj,same]
          · simp [bill,lt]
        · simp [bill,Nat.eq_zero_of_not_pos p]
      have eq : (∑ j, bill t i j) = ∑ j, bill f i j := by
        have bound := le i
        rw [row f i,row t i] at bound
        exact le_antisymm (sum_le_sum fun j _ => ge j) (Nat.le_of_add_le_add_left bound)
      refine ⟨by rw [row f i,row t i,eq], ?_⟩
      intro j p lt
      have same := (sum_eq_sum_iff_of_le (fun j _ => ge j)).mp eq j (mem_univ _)
      have ne : f i ≠ f j := fun e => lt.ne (congrArg t (hf e))
      apply lt_of_not_ge
      intro rev
      have pj : 0 < paths G f j := by rw [row]; omega
      have pos := Nat.mul_pos p pj
      simp only [bill,ite_eq_right (not_lt.mpr lt.le),
        ite_eq_left (lt_of_le_of_ne rev ne.symm)] at same
      exact pos.ne same
  refine ⟨funext (fun i => (preserved i).1),fun i j p => ⟨?_,(preserved i).2 j p⟩⟩
  intro lt
  have ne : t i ≠ t j := fun e => lt.ne (congrArg f (ht e))
  apply lt_of_not_ge
  intro rev
  exact lt.not_ge ((preserved j).2 i (by rwa [G.symm]) (lt_of_le_of_ne rev ne.symm)).le

/-- The minimal feasible row budgets are *exactly* the path vectors. -/
theorem unit_minimal_hits (G : Graph I) (unit : ∀ i j, G.q i j ≤ 1) (N : I → ℕ) :
    (HitFeasible G N ∧ ∀ M, HitFeasible G M → M ≤ N → N = M) ↔
      ∃ f : I → ℕ, Function.Injective f ∧ N = paths G f := by
  constructor
  · rintro ⟨ok,minimal⟩
    obtain ⟨f,inj,le⟩ := (unit_hit_iff G unit N).mp ok
    exact ⟨f,inj,minimal _ ((unit_hit_iff G unit _).mpr ⟨f,inj,le_rfl⟩) le⟩
  · rintro ⟨f,inj,rfl⟩
    refine ⟨(unit_hit_iff G unit _).mpr ⟨f,inj,le_rfl⟩, ?_⟩
    intro M ok le
    obtain ⟨t,ht,b⟩ := (unit_hit_iff G unit M).mp ok
    have same := (paths_antichain G t f ht inj (b.trans le)).1
    exact le_antisymm (same.ge.trans b) le

/-- The weighted obstruction already occurs on a single edge. Both
capacities are at most t+1, yet every full-weight order needs 2t at
one endpoint. The witness has minimum total length 2t+1. -/
theorem weighted_hit_gap (t : ℕ) (ht : 2 ≤ t) :
    ∃ G : Graph (Fin 2), G.q 0 1 = 2*t-1 ∧
      HitFeasible G ![t,t+1] ∧
      (∀ N, HitFeasible G N → 2*t+1 ≤ N 0 + N 1) ∧
      ∀ f : Fin 2 → ℕ, Function.Injective f →
        ∃ i, 2*t ≤ paths G f i ∧ ![t,t+1] i < paths G f i := by
  let G : Graph (Fin 2) := {
    q := fun i j => if i = j then 0 else 2*t-1
    symm := by intro i j; simp [eq_comm]
    diag := by simp
  }
  have edge : G.q 0 1 = 2*t-1 := by simp [G]
  have other : G.q 1 0 = 2*t-1 := by rw [G.symm,edge]
  have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have big : 1 < (t:ℝ) := by exact_mod_cast ht
  let r := ((t:ℝ)-1) / t
  let g : Fin 2 → Fin 2 → ℝ := ![![1,-r],![-1,1]]
  have rp : 0 < r := div_pos (by linarith) tp
  have block (w : Fin 2 → ℕ) (short : w 0 + w 1 ≤ 2*t) :
      (w 0:ℝ) + -r * w 1 ≤ 0 ∨ -(w 0:ℝ) + w 1 ≤ 0 := by
    by_contra! h
    have more : w 0 + 1 ≤ w 1 := by
      have : (w 0:ℝ) < w 1 := by linarith
      exact_mod_cast (show w 0 < w 1 by exact_mod_cast this)
    have x : (w 0:ℝ) ≤ (t:ℝ)-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show w 0 + 1 ≤ t by omega)
    have y : (w 0:ℝ) + 1 ≤ w 1 := by exact_mod_cast more
    have h₁ : r * w 1 < (w 0:ℝ) := by linarith
    unfold r at h₁
    rw [div_mul_eq_mul_div, div_lt_iff₀ tp] at h₁
    nlinarith [mul_le_mul_of_nonneg_left y (sub_nonneg.mpr big.le)]
  have legal : Legal G g := by
    refine ⟨?_,?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [g]
      linarith
    · intro i k j a b
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [g] at * <;> linarith
    · intro i k ne w h
      have short : w 0 + w 1 ≤ 2*t := by
        simp [G,ne,Fin.sum_univ_two] at h
        omega
      fin_cases i <;> fin_cases k
      · exact (ne rfl).elim
      · simpa [g,Fin.sum_univ_two] using block w short
      · simpa [g,Fin.sum_univ_two] using (block w short).symm
      · exact (ne rfl).elim
  refine ⟨G,edge,?_,?_,?_⟩
  · refine ⟨Fin 2,inferInstance,g,![t,t+1],legal,?_,?_⟩
    · intro i
      fin_cases i
      · simp [g,Fin.sum_univ_two,r]
        field_simp
        nlinarith
      · simp [g,Fin.sum_univ_two]
    · intro i
      fin_cases i <;> simp [hits,g,Fin.sum_univ_two,rp.le]
  · rintro N ⟨J,_,u,w,leg,win,cap⟩
    obtain ⟨f,e,inj,_,fits,bill⟩ := activation_order G u leg w win
    let a := paths (unitSupport G) f
    have a0 : 1 ≤ a 0 := by unfold a; rw [paths]; omega
    have a1 : 1 ≤ a 1 := by unfold a; rw [paths]; omega
    have c0 := (fits 0).trans (cap 0)
    have c1 := (fits 1).trans (cap 1)
    rw [Fin.sum_univ_two] at c0 c1
    have ne : f 0 ≠ f 1 := inj.ne (by decide)
    rcases lt_or_gt_of_ne ne with h|h
    · have b := bill 0 1 h
      rw [edge] at b
      have p := Nat.mul_le_mul_left (2*t-1-1) a0
      have low : 2 ≤ a 1 := by
        unfold a
        rw [paths, Fin.sum_univ_two]
        simp [unitSupport,other,h,min_eq_left (show 1 ≤ 2*t-1 by omega)]
        exact Nat.add_le_add_left a0 1
      unfold a at *
      omega
    · have b := bill 1 0 h
      rw [other] at b
      have p := Nat.mul_le_mul_left (2*t-1-1) a1
      have low : 2 ≤ a 0 := by
        unfold a
        rw [paths, Fin.sum_univ_two]
        simp [unitSupport,edge,h,min_eq_left (show 1 ≤ 2*t-1 by omega)]
        exact Nat.add_le_add_left a1 1
      unfold a at *
      omega
  · intro f inj
    have ne : f 0 ≠ f 1 := inj.ne (by decide)
    have high (i j : Fin 2) (e : G.q i j = 2*t-1) (lt : f j < f i) :
        2*t ≤ paths G f i := by
      have one : 1 ≤ paths G f j := by rw [paths]; omega
      have charge := single_le_sum
        (f := fun k => if f k < f i then G.q i k * paths G f k else 0)
        (fun k _ => Nat.zero_le _) (mem_univ j)
      rw [ite_eq_left lt, e] at charge
      have p := Nat.mul_le_mul_left (2*t-1) one
      rw [paths]
      change 2*t ≤ 1 + ∑ k, if f k < f i then G.q i k * paths G f k else 0
      omega
    rcases lt_or_gt_of_ne ne with h|h
    · have b := high 1 0 other h
      exact ⟨1,b,by simp; omega⟩
    · have b := high 0 1 edge h
      exact ⟨0,b,by simp; omega⟩

/-- The same deterministic order works for every vector of row prices.
An edge pays the residual at the cheaper endpoint's price. -/
theorem support_all_prices {J : Type v} [Fintype J]
    (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ f : I → ℕ, Function.Injective f ∧
      ∀ c : I → ℕ, let a := paths (unitSupport G) f
        (∑ i, c i * a i) +
          (∑ i, ∑ j, if f i < f j then min (c i) (c j) * ((G.q i j - 1) * a i) else 0)
          ≤ ∑ i, c i * hits g w i := by
  obtain ⟨f,e,inj,_,budget,bill⟩ := activation_order G g hg w hw
  refine ⟨f,inj,?_⟩
  intro c a
  let pay := fun i j => c i * e i j
  let own := fun i j => if f i < f j then pay i j else 0
  let rev := fun i j => if f i < f j then pay j i else 0
  have le (i j : I) :
      (if f i < f j then min (c i) (c j) * ((G.q i j - 1) * a i) else 0)
      ≤ own i j + rev i j := by
    by_cases h : f i < f j
    · change (if f i < f j then min (c i) (c j) *
        ((G.q i j - 1) * paths (unitSupport G) f i) else 0) ≤ _
      rw [ite_eq_left h, ← bill i j h, Nat.mul_add]
      simp only [own,rev,ite_eq_left h]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_left _ _))
        (Nat.mul_le_mul_right _ (min_le_right _ _))
    · simp [h,own,rev]
  apply le_trans (Nat.add_le_add_left (sum_le_sum fun i _ => sum_le_sum fun j _ => le i j) _)
  simp only [sum_add_distrib]
  rw [sum_comm (f := rev),← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply le_trans _ (Nat.mul_le_mul_left (c i) (budget i))
  rw [Nat.mul_add,mul_sum]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  rcases lt_trichotomy (f i) (f j) with h|h|h
  · simp [own,rev,pay,h,not_lt.mpr h.le]
  · simp [own,rev,h]
  · simp [own,rev,pay,h,not_lt.mpr h.le]

/-- Different linear extensions of one orientation have the same counts.
Conversely, equality identifies every oriented positive edge. -/
theorem paths_orientation_iff (G : Graph I) (f t : I → ℕ)
    (hf : Function.Injective f) (ht : Function.Injective t) :
    paths G f = paths G t ↔ ∀ i j, 0 < G.q i j → (f i < f j ↔ t i < t j) := by
  refine ⟨fun eq => (paths_antichain G f t hf ht eq.le).2, ?_⟩
  intro same
  funext i
  induction i using (measure f).wf.induction with
  | h i ih =>
    conv_lhs => rw [paths]
    conv_rhs => rw [paths]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases p : 0 < G.q i j
    · have cmp := same j i (by rwa [G.symm])
      by_cases l : f j < f i
      · simp [l, cmp.mp l, ih j l]
      · simp [l, mt cmp.mpr l]
    · simp [Nat.eq_zero_of_not_pos p]

#print axioms activation_order
#print axioms support_all_prices
#print axioms unit_hit_iff
#print axioms paths_antichain
#print axioms paths_orientation_iff
#print axioms unit_minimal_hits
#print axioms weighted_hit_gap
end Replication.GraphMargin

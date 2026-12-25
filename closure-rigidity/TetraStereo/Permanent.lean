module
public import TetraStereo.Universality

@[expose] public section
/-!
# Graviterra · A certificate for permanent hiding
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Rigidity
open Finset Replication.FiniteBudget Graviterra.Resolution
open Graviterra.Filtration Graviterra.Scores Graviterra.DelaySpectrum
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] {C : Set V → Set V}
variable {A B X : Set V} {i : V} {s : V → D → ℕ}

private theorem promote (miss : i ∉ closedBy s 1 X)
    (safe : B ⊆ closedBy s 1 (insert i X)) (n : ℕ)
    (win : i ∉ closedBy s n (B \ X)) : ∃ m, i ∉ closedBy s m B := by
  have letter : ∃ d, ∀ a ∈ X, s a d < s i d := by
    by_contra! all
    apply miss
    intro w
    obtain ⟨d,ev⟩ := sole_probe (s := s) w
    obtain ⟨a,ha,le⟩ := all d
    exact ⟨a,ha,by rw [ev,ev]; exact le⟩
  obtain ⟨d,hd⟩ := letter
  unfold closedBy at win
  simp only [Set.mem_ofPred_eq,not_forall,not_exists,not_and,not_le] at win
  obtain ⟨w,hw⟩ := win
  let k := (∑ a, score (s a) w.val) + 1
  let y (j : D) := w.val j + if j = d then k else 0
  have eq (a : V) : score (s a) y = score (s a) w.val + k * s a d := by
    simp [score,y,add_mul,sum_add_distrib]
  have positive : 0 < cost y := by
    have : y d ≤ cost y := single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem_univ d)
    apply lt_of_lt_of_le _ this
    simp [y,k]
  refine ⟨cost y,?_⟩
  intro contrary
  obtain ⟨a,ha,le⟩ := contrary ⟨y,positive,le_rfl⟩
  change score (s i) y ≤ score (s a) y at le
  rw [eq,eq] at le
  by_cases hx : a ∈ X
  · have low : score (s a) w.val < k := Nat.lt_succ_of_le
      (single_le_sum (f := fun v => score (s v) w.val) (fun _ _ => Nat.zero_le _) (mem_univ a))
    have gap := Nat.mul_le_mul_left k (show s a d + 1 ≤ s i d from hd a hx)
    rw [Nat.mul_add, mul_one] at gap
    omega
  obtain ⟨b,hb,h⟩ := coordinate_of_forced (safe ha) d
  have weak : s a d ≤ s i d := by
    rcases hb with rfl | hb
    · exact h
    · exact h.trans (hd b hb).le
  exact (add_lt_add_of_lt_of_le (hw a ⟨ha,hx⟩) (Nat.mul_le_mul_left k weak)).not_ge le

theorem obstruction_of_hidden (cl : Closed C) (base : closedBy s 1 = C)
    (hide : ∀ n, i ∈ closedBy s n A) : Obstructed C i A := by
  let F : Set (Set V) := {B | B ⊆ A ∧ ∀ n, i ∈ closedBy s n B}
  obtain ⟨B,hB,minimal⟩ := F.toFinite.exists_minimal ⟨A,Set.Subset.rfl,hide⟩
  obtain ⟨sub,h⟩ : B ⊆ A ∧ ∀ n, i ∈ closedBy s n B := hB
  refine ⟨B,sub,?_,?_⟩
  · apply Set.ne_empty_iff_nonempty.mp
    intro e
    have hh := h 1
    rw [e,base,cl.1] at hh
    exact hh
  intro X miss safe a ha hx
  have small : B \ X ∈ F := by
    refine ⟨fun _ u => sub u.1, fun n => ?_⟩
    by_contra win
    rw [← base] at miss safe
    obtain ⟨m,w⟩ := promote miss safe n win
    exact w (h m)
  have keep : B ⊆ B \ X := minimal small (fun _ u => u.1)
  exact (keep ha).2 hx

theorem obstruction_table (cl : Closed C) (o : Obstructed C i A) (n : ℕ) :
    i ∈ closedBy (table C i (fun _ => Fintype.card V + 1)) n A := by
  obtain ⟨B,sub,ne,fail⟩ := o
  let t := table C i (fun _ => Fintype.card V + 1)
  let F := univ.filter (fun a => a ∈ B)
  have mem (a) : a ∈ F ↔ a ∈ B := by simp [F]
  have more (d : Column C) : F.card * t i d ≤ ∑ a ∈ F, t a d := by
    by_cases e : i ∈ d.val
    · simp [t,table,e]
    have miss : i ∉ C d.val := by rwa [d.property]
    have le : F.card * t i d ≤ F.card := by
      simpa using Nat.mul_le_mul_left F.card (table_self cl i (fun _ => Fintype.card V + 1) d)
    apply le.trans
    by_cases u : B ⊆ C (insert i d.val)
    · have one (a) (ha : a ∈ F) : t a d = 1 := by
        have h := (mem a).mp ha
        simp [t,table,fail _ miss u a h,u h]
      rw [sum_congr rfl one]
      simp
    · obtain ⟨a,ha,hb⟩ := Set.not_subset.mp u
      have h : a ∉ d.val := fun z => hb (cl.2.1 _ (Or.inr z))
      have single := single_le_sum (s := F) (f := fun a => t a d)
        (fun _ _ => Nat.zero_le _) ((mem a).mpr ha)
      apply le_trans _ single
      simp [t,table,h,hb]
      exact (card_le_univ F).trans (Nat.le_succ _)
  intro w
  have mass : (∑ _a ∈ F, score (t i) w.val) ≤ ∑ a ∈ F, score (t a) w.val := by
    unfold score
    rw [sum_comm,sum_comm (s := F)]
    apply sum_le_sum
    intro d _
    rw [sum_const,smul_eq_mul,← mul_sum,mul_left_comm]
    exact Nat.mul_le_mul_left _ (more d)
  by_contra! bad
  obtain ⟨a,ha⟩ := ne
  apply not_lt_of_ge mass
  exact sum_lt_sum_of_nonempty ⟨a,(mem a).mpr ha⟩ (fun j hj => bad j (sub ((mem j).mp hj)))

theorem permanent_iff (cl : Closed C) :
    Obstructed C i A ↔ ∃ (E : Type) (_ : Fintype E) (t : V → E → ℕ),
      closedBy t 1 = C ∧ ∀ n, i ∈ closedBy t n A := by
  constructor
  · exact fun o => ⟨Column C,inferInstance,table C i (fun _ => Fintype.card V + 1),
      table_one cl _ _ (fun _ => Nat.succ_pos _),obstruction_table cl o⟩
  rintro ⟨E,inst,t,base,hide⟩
  exact obstruction_of_hidden cl base hide

end Graviterra.Rigidity
end

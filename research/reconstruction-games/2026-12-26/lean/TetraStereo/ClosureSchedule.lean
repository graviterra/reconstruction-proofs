module
public import TetraStereo.ClosureSpectrum

@[expose] public section
/-!
# Graviterra • Programming every finite delay vector

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A schedule t is the requested delay in excess of two. Heights are made
with either reset value two (fixed probe orders) or one (allow binary
splits). Both admit one length lower bound and one winning construction.
-/

noncomputable section
namespace Graviterra.Cycles
open Graviterra.Capped Finset
open scoped Classical
variable {P D : Type} {K : Set (Set P)} {t : P → ℕ} {r : ℕ}

def penalty (t : P → ℕ) (v : Inc K) := (own v).elim 0 t
def allowed (K : Set (Set P)) (t : P → ℕ) := {i | 0 < t i} ∈ K

variable [Fintype P]

def compute (r : ℕ) (t : P → ℕ) : ℕ → Inc K → ℕ
  | 0, _ => r
  | n+1, v => if penalty t v = 0 then r else 1 + penalty t v * compute r t n (step v)

theorem reset_exists (h : allowed K t) (v : Inc K) :
    ∃ n : ℕ, penalty t (step^[n] v) = 0 := by
  obtain ⟨n,miss⟩ := reset h v
  refine ⟨n,?_⟩
  unfold penalty
  cases eq : own (step^[n] v) with
  | none => rfl
  | some a =>
    have h : ¬ 0 < t a := fun ha => miss ⟨a,ha,eq.symm⟩
    exact Nat.eq_zero_of_not_pos h

theorem stable (r : ℕ) {v : Inc K} {m n d : ℕ} (hv : penalty t (step^[d] v) = 0)
    (hm : d ≤ m) (hn : d ≤ n) : compute r t m v = compute r t n v := by
  induction d generalizing v m n with
  | zero =>
    change penalty t v = 0 at hv
    cases m <;> cases n <;> simp [compute,hv]
  | succ d ih =>
    obtain _|m := m
    · omega
    obtain _|n := n
    · omega
    rw [Function.iterate_succ_apply] at hv
    rw [compute,compute,ih hv (by omega : d ≤ m) (by omega : d ≤ n)]

def height (r : ℕ) (h : allowed K t) (v : Inc K) :=
  compute r t (reset_exists h v).choose v

theorem recurrence (r : ℕ) (h : allowed K t) (v : Inc K) :
    height r h v = if penalty t v = 0 then r else
      1 + penalty t v * height r h (step v) := by
  let d := (reset_exists h v).choose
  let e := (reset_exists h (step v)).choose
  have eq : height r h v = compute r t (d+e+1) v :=
    stable _ (reset_exists h v).choose_spec le_rfl (by unfold d;omega)
  rw [eq,compute,stable r (reset_exists h (step v)).choose_spec
    (by unfold e; omega : (reset_exists h (step v)).choose ≤ d+e) le_rfl]
  rfl

theorem lower (r : ℕ) (h : allowed K t) (v : Inc K) : r ≤ height r h v := by
  have aux (n : ℕ) (u : Inc K) : r ≤ compute r t n u := by
    induction n generalizing u with
    | zero => exact le_rfl
    | succ n ih =>
      rw [compute]
      split
      · exact le_rfl
      · rename_i he
        exact (ih _).trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)).trans
          (Nat.le_add_left _ _))
  exact aux _ _

variable {M : Inc K → ℕ} {f : D → Inc K} {u : D → ℝ}

def scores (M : Inc K → ℕ) (f : D → Inc K) (u : D → ℝ) : Label K → D → ℝ
  | .inl i, d => if High i (f d) then M (f d) else if own (f d) = some i then u d else 0
  | .inr I, d => if f d ∈ I.val then M (f d) else 0

def Complete (f : D → Inc K) (u : D → ℝ) :=
  ∀ v, ∃ d, f d = v ∧ u d = 1

theorem score_eq {d : D} {i : P} (owning : own (f d) = some i) :
    scores M f u (.inl i) d = u d := by
  simp [scores,disjoint owning,owning]

theorem no_active (hu : ∀ d, u d = 0 ∨ u d = 1) (i : P) (d : D)
    (h : ¬ (own (f d) = some i ∧ u d = 1)) :
    scores M f u (.inl i) d ≤ scores M f u (.inr (highRival i)) d := by
  by_cases hi : High i (f d)
  · simp [scores,highRival,hi]
  · by_cases hd : own (f d) = some i
    · have eq := (hu d).resolve_right (fun e => h ⟨hd,e⟩)
      simp [scores,highRival,hi,hd,eq]
    · simp [scores,highRival,hi,hd]

theorem upper_gain (hu : ∀ d, u d = 0 ∨ u d = 1) {i : P} {v : Inc K}
    (hv : own v = some i) (M : Inc K → ℕ) (m : 1 ≤ M (step v)) (d : D) :
    scores M f u (.inl i) d - scores M f u (.inr (switched i v)) d ≤ M (step v) := by
  have h : (1 : ℝ) ≤ M (step v) := by exact_mod_cast m
  by_cases hi : High i (f d)
  · by_cases eq : grp (f d) = grp v
    · have same : f d = step v := one_high i _ hi _ (next_high hv) eq
      rw [scores,scores,ite_eq_left hi,same]
      split_ifs <;> linarith
    · have mem : f d ∈ (switched i v).val := Or.inr ⟨hi,eq⟩
      simp [scores,hi,mem]
  · have pos : (0 : ℝ) ≤ M (f d) := Nat.cast_nonneg _
    rw [scores,scores,ite_eq_right hi]
    rcases hu d with zero|one <;> split_ifs <;> linarith

theorem window (hr : 0 < r) (h : allowed K t) {v : Inc K} {i : P}
    (hv : own v = some i) :
    1 + t i * height r h (step v) ≤ height r h v ∧
    height r h v < 1 + (t i + 1) * height r h (step v) := by
  have m := lower r h (step v)
  have eq := recurrence r h v
  have key : penalty t v = t i := by simp [penalty,hv]
  rw [key] at eq
  rw [add_mul,one_mul]
  split at eq
  · rename_i zero
    rw [zero,zero_mul] at *
    omega
  · omega

variable [Fintype D]

theorem active {i : P} {x : D → ℕ}
    (hu : ∀ d, u d = 0 ∨ u d = 1)
    (win : ∀ a ∈ rivals K, 0 < margin (scores M f u) (.inl i) x a) :
    ∃ d, 1 ≤ x d ∧ own (f d) = some i ∧ u d = 1 := by
  by_contra h
  apply (win _ ⟨highRival i,rfl⟩).not_ge
  apply sum_nonpos
  intro d _
  by_cases zero : x d = 0
  · simp [zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.mpr (no_active hu _ _ (fun hd => h ⟨d,Nat.pos_of_ne_zero zero,hd⟩)))

def Window (M : Inc K → ℕ) (t : P → ℕ) :=
  ∀ {v : Inc K} {i : P}, own v = some i →
    1 + t i * M (step v) ≤ M v ∧ M v < 1 + (t i + 1) * M (step v)

theorem length_general (hu : ∀ d, u d = 0 ∨ u d = 1)
    (posM : ∀ v, 1 ≤ M v) (hw : Window M t) {i : P} {n : ℕ}
    (win : Win (scores M f u) (.inl i) (rivals K) n) : t i + 2 ≤ n := by
  obtain ⟨x,sz,beat⟩ := win
  obtain ⟨d,count,owning,val⟩ := active hu beat
  let v := f d
  let I := switched i v
  let m : ℝ := M v
  let w : ℝ := M (step v)
  let a := scores M f u
  have pos : 1 ≤ M (step v) := posM _
  have wp : 1 ≤ w := by unfold w;exact_mod_cast pos
  have ep : 1 + (t i : ℝ) * w ≤ m := by
    unfold m w v
    exact_mod_cast (hw owning).1
  have mp : 1 ≤ m := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (t i)) (by linarith : 0 ≤ w)]
  have each (e : D) : (x e : ℝ) * (a (.inl i) e - a (.inr I) e) ≤
      (x e : ℝ) * w - (if e = d then m - 1 + w else 0) := by
    by_cases eq : e = d
    · subst e
      have mem : f d ∈ I.val := Set.mem_insert _ _
      have ab : a (.inl i) d = 1 := (score_eq owning).trans val
      have bb : a (.inr I) d = m := by simp [a,scores,mem,m,v]
      have xd : (1 : ℝ) ≤ x d := by exact_mod_cast count
      rw [ab,bb,ite_eq_left rfl]
      linarith [mul_nonneg (sub_nonneg.mpr xd) (show 0 ≤ m - 1 + w by linarith)]
    · rw [ite_eq_right eq,sub_zero]
      exact mul_le_mul_of_nonneg_left (upper_gain hu owning _ pos e) (Nat.cast_nonneg _)
  have total := sum_le_sum (s := univ) (fun e _ => each e)
  rw [sum_sub_distrib,← sum_mul] at total
  simp only [sum_ite_eq',mem_univ,ite_true,← Nat.cast_sum] at total
  have gt : (0 : ℝ) < (↑(∑ e, x e) : ℝ) * w - (m - 1 + w) :=
    (beat _ ⟨I,rfl⟩).trans_le total
  by_contra! lt
  have few : (↑(∑ e, x e) : ℝ) ≤ (t i : ℝ) + 1 := by
    exact_mod_cast (show ∑ e, x e ≤ t i + 1 by omega)
  linarith [mul_le_mul_of_nonneg_right few (show 0 ≤ w by linarith)]

theorem attain_general (full : Complete f u)
    (hw : Window M t) {i : P} {n : ℕ}
    (le : t i + 2 ≤ n) : Win (scores M f u) (.inl i) (rivals K) n := by
  obtain ⟨v,hv⟩ := includes (K := K) i
  obtain ⟨d,hd,md⟩ := full v
  obtain ⟨e,he,_⟩ := full (step v)
  refine word d e (k := t i + 1) (by omega) ?_
  rintro _ ⟨I,rfl⟩
  have positive : (0 : ℝ) ≤ (↑(t i + 1 : ℕ) : ℝ) * M (step v) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_cases mem : v ∈ I.val
  · have ent : (M v : ℝ) <
        1 + (↑(t i + 1 : ℕ) : ℝ) * M (step v) := by
      exact_mod_cast (hw hv).2
    simp only [scores,hd,he,disjoint hv,ite_false,hv,ite_true,md,next_high hv,mem,
      apart v mem,sub_zero]
    linarith
  · simp only [scores,hd,he,disjoint hv,ite_false,hv,ite_true,md,next_high hv,mem,sub_zero]
    split_ifs <;> linarith

theorem length_bound (hu : ∀ d, u d = 0 ∨ u d = 1)
    (hr : 0 < r) (h : allowed K t) {i : P} {n : ℕ}
    (win : Win (scores (height r h) f u) (.inl i) (rivals K) n) : t i + 2 ≤ n :=
  length_general hu (fun v => hr.trans_le (lower _ _ v)) (fun h' => window hr h h') win

theorem attainable (full : Complete f u)
    (hr : 0 < r) (h : allowed K t) {i : P} {n : ℕ}
    (le : t i + 2 ≤ n) : Win (scores (height r h) f u) (.inl i) (rivals K) n :=
  attain_general full (fun h' => window hr h h') le

theorem programmed (full : Complete f u) (hu : ∀ d, u d = 0 ∨ u d = 1)
    (hr : 0 < r) (h : allowed K t) :
    First (scores (height r h) f u) (fun i => t i + 2) :=
  fun _ _ => ⟨length_bound hu hr h,attainable full hr h⟩

end Graviterra.Cycles

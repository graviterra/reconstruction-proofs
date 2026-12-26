module
public import TetraStereo.ClosureMark

@[expose] public section
/-!
# Graviterra • Rigidity and strict two-versus-forever failure

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The alphabet need not be finite. A word is indexed by a finite type of
positions, so repeated letters are allowed.
-/

noncomputable section
namespace Graviterra.History
open Graviterra.Capped Finset
open scoped Classical
variable {W E D : Type} {C : Set W → Set W} {A : Set W} {i : W} {n : ℕ} {s : W → E → ℝ}

def Victory (s : W → E → ℝ) (i : W) (A : Set W) (n : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (f : I → E), Fintype.card I ≤ n ∧
    ∀ a ∈ A, 0 < ∑ j, (s i (f j) - s a (f j))

def Rigid (C : Set W → Set W) :=
  ∀ (E D : Type) (s : W → E → ℝ) (u : W → D → ℝ), Models C s → Models C u →
    ∀ i A n, Victory s i A n ↔ Victory u i A n

theorem victory_needs (cl : Closed C) (model : Models C s) (w : Victory s i A n) :
    i ∉ Power C n A := by
  obtain ⟨I,_,_,f,le,win⟩ := w
  rw [← single C cl]
  refine necessary (s := fun _ : Unit => s) (fun _ => cl) (fun _ => model)
    (t := fun _ => univ.image f) (fun _ => card_image_le.trans le) ?_
  intro a ha
  obtain ⟨j,hj⟩ : ∃ j, s a (f j) < s i (f j) := by
    by_contra! h
    exact (win _ ha).not_ge (sum_nonpos fun j _ => sub_nonpos.mpr (h j))
  exact ⟨(),f j,mem_image_of_mem _ (mem_univ _),hj⟩

theorem victory_iff (coat : Coatomistic C) (model : Models C s) :
    Victory s i A n ↔ 0 < n ∧ i ∉ Power C n A := by
  constructor
  · intro win
    refine ⟨?_,victory_needs coat.1 model win⟩
    obtain ⟨I,_,_,_,le,_⟩ := win
    exact Fintype.card_pos.trans_le le
  · rintro ⟨pos,out⟩
    rw [← single C coat.1] at out
    obtain ⟨t,cost,ne,beats,top⟩ := sufficient_mixed
      (s := fun _ : Unit => s) (fun _ => coat) (fun _ => model) out
    let I := {e // e ∈ t ()}
    obtain ⟨e,he⟩ := ne () pos
    refine ⟨I,inferInstance,⟨⟨e,he⟩⟩,Subtype.val,by simpa [I] using cost (),?_⟩
    intro a ha
    obtain ⟨_,d,hd,h⟩ := beats _ ha
    exact sum_pos' (fun j _ => sub_nonneg.mpr (top _ _ j.property a))
      ⟨⟨d,hd⟩,mem_univ _,sub_pos.mpr h⟩

theorem rigid_of_coat (coat : Coatomistic C) : Rigid C := by
  intro E D s u ms mu i A n
  rw [victory_iff coat ms,victory_iff coat mu]

theorem rigid_singleton (simple : ∀ i A, i ∈ C A → ∃ a ∈ A, i ∈ C {a}) : Rigid C := by
  have key {D : Type} {u : W → D → ℝ} (mu : Models C u) :
      ∀ i A n, Victory u i A n ↔ 0 < n ∧ i ∉ C A := by
    intro i A n
    constructor
    · rintro ⟨I,_,_,f,le,win⟩
      refine ⟨Fintype.card_pos.trans_le le,fun inside => ?_⟩
      obtain ⟨a,ha,imp⟩ := simple i A inside
      apply (win a ha).not_ge
      apply sum_nonpos
      intro j _
      obtain ⟨x,hx,score⟩ := (mu _ _).mp imp (f j)
      rw [Set.mem_singleton_iff] at hx
      exact sub_nonpos.mpr (hx ▸ score)
    · rintro ⟨pos,out⟩
      obtain ⟨e,strict⟩ := probe mu out
      exact ⟨Unit,inferInstance,inferInstance,fun _ => e,by simpa,fun a ha => by simpa using strict a ha⟩
  intro E D s u ms mu i A n
  rw [key ms,key mu]

def FailureAt (C : Set W → Set W) (i : W) (D : Type) :=
  ∃ (s u : W → D → ℝ) (A : Set W), Models C s ∧ Models C u ∧ A.Finite ∧ A.Nonempty ∧
    ¬ Victory s i A 1 ∧ Victory s i A 2 ∧ ∀ n, ¬ Victory u i A n

theorem failure_not_rigid (fail : FailureAt C i D) : ¬ Rigid C := by
  obtain ⟨s,u,A,ms,mu,_,_,_,w,h⟩ := fail
  exact fun r => h 2 ((r D D s u ms mu _ _ _).mp w)

theorem split_failure (cl : Closed C) {U : D → Set W} (gen : Generates C U)
    (bad : Cell.SplitAt C i) : FailureAt C i D := by
  obtain ⟨A,finite,ne,inside,⟨X,Y,cx,cy,ix,iy,inc⟩,block⟩ := bad
  let B := finite.toFinset
  let g (d : D) : Cut C := ⟨_,generator_closed cl gen d⟩
  let s (a : W) (d : D) := binary C a (g d)
  let u (a : W) (d : D) := worst C i B.card a (g d)
  have pos : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have info := admissible cl i A pos
  have ms : Models C s := by
    intro F x
    constructor
    · exact fun h d => (realizes_binary cl _ _).mp h (g d)
    · intro h
      by_contra out
      obtain ⟨d,sub,no⟩ := (gen _ _).mp out
      obtain ⟨a,ha,le⟩ := h d
      simp [s,binary,g,sub ha,no] at le
      linarith
  have mu : Models C u := by
    intro F x
    constructor
    · exact fun h d => (info.model _ _).mp h (g d)
    · intro h
      by_contra out
      obtain ⟨d,sub,no⟩ := (gen _ _).mp out
      obtain ⟨a,ha,le⟩ := h d
      simp only [u,worst,g,ite_eq_left (sub ha),ite_eq_right no] at le
      split at le <;> linarith
  refine ⟨s,u,A,ms,mu,finite,ne,?_,?_,?_⟩
  · rintro ⟨I,_,_,f,le,win⟩
    obtain ⟨j,all⟩ := Fintype.card_eq_one_iff.mp
      (le_antisymm le (Nat.succ_le_of_lt Fintype.card_pos))
    obtain ⟨a,ha,dom⟩ := (ms _ _).mp inside (f j)
    apply (win a ha).not_ge
    exact sum_nonpos fun l _ => by rw [all l]; exact sub_nonpos.mpr dom
  · obtain ⟨d,sub,miss⟩ := (gen X i).mp (by rw [cx];exact ix)
    obtain ⟨e,sub',miss'⟩ := (gen Y i).mp (by rw [cy];exact iy)
    refine ⟨Bool,inferInstance,inferInstance,fun b => if b then d else e,by simp,?_⟩
    intro a ha
    rcases inc ha with h|h
    · simp [s,binary,g,sub h,miss,miss']
      split <;> norm_num
    · simp [s,binary,g,sub' h,miss,miss']
      split <;> norm_num
  · intro n
    have mean (d : D) : ∑ a ∈ B, (u i d - u a d) ≤ 0 := by
      by_cases mem : i ∈ U d
      · have hz : u i d = 0 := by simp [u,worst,g,mem]
        rw [hz]
        exact sum_nonpos fun a _ => sub_nonpos.mpr (info.bounds a (g d)).1
      have one : u i d = 1 := by
        simp [u,worst,g,mem,cl.ext (insert i (U d)) (Set.mem_insert _ _)]
      obtain ⟨a,ha,out⟩ := block _ (generator_closed cl gen d) mem
      have no : a ∉ U d := fun h => out (cl.ext _ (Or.inr h))
      have top : u a d = 1 + (B.card : ℝ) := by simp [u,worst,g,no,out]
      have memB : a ∈ B := by simpa [B]
      have high := single_le_sum (f := fun a => u a d) (fun x _ => (info.bounds x (g d)).1) memB
      rw [top] at high
      rw [sum_sub_distrib,one]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      linarith
    rintro ⟨I,_,_,f,_,win⟩
    have positive : 0 < ∑ a ∈ B, ∑ j, (u i (f j) - u a (f j)) :=
      sum_pos (fun a ha => win a (by simpa [B] using ha)) (by simpa [B])
    rw [sum_comm] at positive
    exact positive.not_ge (sum_nonpos fun j _ => mean (f j))

end Graviterra.History

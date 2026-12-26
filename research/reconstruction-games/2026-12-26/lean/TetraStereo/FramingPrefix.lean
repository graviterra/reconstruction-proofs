module
public import TetraStereo.FramingUpper
/-! # Graviterra · The normalized prefix rays of a strict ordinal column

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Prefixes
variable {d k l : ℕ}

variable {α : Type*} [Fintype α] {p : α → ℤ} {μ f : α → ℝ}

def side (p : α → ℤ) := univ.filter fun i => 0 < p i

theorem onside (a) : a ∈ side p ↔ 0 < p a := by simp [side]

def mass (μ : α → ℝ) (p : α → ℤ) (i : α) : ℝ :=
  ∑ j, if p i ≤ p j then μ j else 0

def cut (μ : α → ℝ) (p : α → ℤ) (i j : α) : ℝ :=
  if p i ≤ p j then (mass μ p i)⁻¹ else 0

theorem mass_pos (hu : ∀ a, 0 < μ a) (p : α → ℤ) (i : α) : 0 < mass μ p i := by
  unfold mass
  apply sum_pos' _ ⟨i,mem_univ _,by simpa using hu i⟩
  intro j _
  split
  · exact (hu _).le
  · exact le_rfl

theorem cut_mass (hu : ∀ a, 0 < μ a) (p : α → ℤ) (i : α) :
    ∑ j, μ j * cut μ p i j = 1 := by
  rw [←mul_inv_cancel₀ (mass_pos hu p i).ne']
  unfold mass cut
  rw [sum_mul]
  apply sum_congr rfl;intro j _
  split <;> simp [mass]

theorem steps (hu : ∀ a, 0 < μ a) (hp : Function.Injective p)
    (hf : ∀ a b, p a < p b → f a < f b) (s : Finset α) (h : ∀ i ∈ s, 0 < f i) :
    ∃ c : α → ℝ, (∀ i ∈ s, 0 < c i) ∧ ∀ a ∈ s, (∑ i ∈ s, c i * cut μ p i a) = f a := by
  induction s using Finset.induction_on_max_value p with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | insert a s ha he ih =>
    obtain ⟨c,hc,ht⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    have lt (i) (hi : i ∈ s) : p i < p a :=
      (he i hi).lt_of_ne (fun eq => ha (hp eq ▸ hi))
    let m := ∑ i ∈ s, c i * cut μ p i a
    have hm : m < f a := by
      rcases s.eq_empty_or_nonempty with rfl|hs
      · simpa [m] using h a (mem_insert_self ..)
      obtain ⟨j,hj,hj'⟩ := s.exists_max_image p hs
      have eq : m = f j := by
        rw [←ht j hj]
        exact sum_congr rfl fun i hi => by simp only [cut,ite_eq_left (he i hi),ite_eq_left (hj' i hi)]
      rw [eq];exact hf j a (lt j hj)
    let C := (f a-m)*mass μ p a
    let c' := fun i => if i = a then C else c i
    have ec (i) (hi : i ∈ s) : c' i = c i :=
      ite_eq_right (fun e : i = a => ha (e ▸ hi))
    have ea : c' a = C := ite_eq_left rfl
    refine ⟨c',fun i hi => ?_,fun i hi => ?_⟩
    · rcases mem_insert.mp hi with rfl|hi
      · rw [ea];exact mul_pos (sub_pos.mpr hm) (mass_pos hu _ _)
      · rw [ec i hi];exact hc i hi
    · rw [sum_insert ha,ea,
        sum_congr (s₂:=s) rfl (g:=fun j => c j*cut μ p j i) (fun j hj => by rw [ec j hj])]
      rcases mem_insert.mp hi with rfl|hi
      · change C * cut μ p i i + m = f i
        rw [cut,ite_eq_left le_rfl]
        unfold C
        rw [mul_assoc,mul_inv_cancel₀ (mass_pos hu _ _).ne',mul_one,sub_add_cancel]
      · rw [ht i hi,cut,ite_eq_right (lt i hi).not_ge,mul_zero,zero_add]

theorem decompose (hu : ∀ a, 0 < μ a) (hp : Function.Injective p)
    (hf : ∀ a b, p a < p b → f a < f b) (hs : ∀ a, 0 < p a ↔ 0 < f a) :
    ∃ c : α → ℝ, (∀ i ∈ side p, 0 < c i) ∧
      ∀ a, (∑ i ∈ side p, c i * cut μ p i a) = max (f a) 0 := by
  obtain ⟨c,hc,ht⟩ := steps hu hp hf (side p) (fun i hi => (hs i).mp ((onside i).mp hi))
  refine ⟨c,hc,fun a => ?_⟩
  by_cases ha : 0 < p a
  · exact (ht a ((onside a).mpr ha)).trans (max_eq_left ((hs a).mp ha).le).symm
  rw [max_eq_right (not_lt.mp (mt (hs a).mpr ha))]
  exact sum_eq_zero fun i hi => by
    rw [cut,ite_eq_right (not_le.mpr (lt_of_le_of_lt (not_lt.mp ha) ((onside i).mp hi))),mul_zero]

end Graviterra.Isolation.Prefixes

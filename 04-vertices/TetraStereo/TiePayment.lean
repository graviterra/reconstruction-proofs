module
public import TetraStereo.TieRank

/-!
# Graviterra · Strict measurements required by each tied profile
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {I D : Type} [Fintype I] [Fintype D]

def same {J : Type} (B : J → D → ℝ) (H : (D → ℕ) → ℝ) (w : D → ℕ) :=
  (∀ j, eval (B j) w ≤ H w) ∧ ∃ j, eval (B j) w = H w

def Determines (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ Fintype.card I →
    (∀ w ∈ E, same B H w) → ∃ e : I ≃ J, ∀ i, B (e i) = A i

def Forces (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ),
    (∀ w ∈ E, same B H w) → ∀ i, ∃ j, B j = A i

def shared (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (w : D → ℕ) :=
  ∃ i j, i ≠ j ∧ eval (A i) w = H w ∧ eval (A j) w = H w

def active (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (U : Finset (D → ℕ)) (i : I) :=
  {w | w ∈ U ∧ eval (A i) w = H w}

def payment (d r : ℕ) := d-r + if 0 < r then 1 else 0

def total (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (U : Finset (D → ℕ)) :=
  U.card + ∑ i, payment (Fintype.card D) (dim (active A H U i))

def joint (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (U : Finset (D → ℕ)) :=
  U.card + ∑ i, (Fintype.card D - dim (active A H U i) + 1)

variable {A : I → D → ℝ} {H : (D → ℕ) → ℝ} {E U : Finset (D → ℕ)}
  {i : I} {p : D → ℕ}

omit [Fintype I] in
lemma exclusive (h : same A H p) (g : high A i p) : eval (A i) p = H p := by
  obtain ⟨j,hj⟩ := h.2
  by_cases eq : j = i
  · exact eq ▸ hj
  exact ((g j eq).not_ge ((h.1 i).trans_eq hj.symm)).elim

omit [Fintype I] in
lemma split (h : same A H p) (e : eval (A i) p = H p) :
    high A i p ∨ shared A H p := by
  by_cases a : high A i p
  · exact .inl a
  unfold high at a
  push Not at a
  obtain ⟨j,ne,le⟩ := a
  exact .inr ⟨j,i,ne,le_antisymm (h.1 _) (e.ge.trans le),e⟩

omit [Fintype I] in
lemma unique {j : I} (a : high A i p) (b : high A j p) : i = j := by
  by_contra e
  exact (a j (Ne.symm e)).not_ge (b i e).le

omit [Fintype I] in
lemma unshared (h : same A H p) (g : high A i p) : ¬ shared A H p := by
  rintro ⟨a,b,ne,ea,eb⟩
  have f : ∀ j, eval (A j) p = H p → j = i := by
    intro j e
    by_contra n
    exact (g j n).not_ge ((h.1 i).trans_eq e.symm)
  exact ne ((f a ea).trans (f b eb).symm)

lemma payment_lower (U : Set (D → ℕ)) (S : Finset (D → ℕ))
    (tangent : ∀ v, (∀ w ∈ U, eval v w ≤ 0) → (∀ w ∈ S, eval v w = 0) → v = 0) :
    payment (Fintype.card D) (dim U) ≤ S.card := by
  let f : vanish U →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v w => eval v.val w.val
      map_add' := by intros;funext; simp [eval,mul_add,sum_add_distrib]
      map_smul' := by
        intro a v
        funext w
        simp only [eval,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
          RingHom.id_apply,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  have inj : Function.Injective f := by
    intro x y e
    apply sub_eq_zero.mp
    apply Subtype.ext
    have hz : f (x-y) = 0 := by rw [map_sub,e,sub_self]
    exact tangent (x-y).val (fun w hw => ((x-y).property w hw).le)
      (fun w hw => congrFun hz ⟨w,hw⟩)
  have n := dimension U
  have l := LinearMap.finrank_le_finrank_of_injective inj
  have c : finrank ℝ (S → ℝ) = S.card := by simp
  rw [c] at l
  unfold payment
  split
  · rename_i hu
    suffices finrank ℝ (vanish U) ≠ S.card by omega
    intro eq
    have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (eq.trans c.symm)).mp inj
    obtain ⟨x,hx⟩ := onto (fun w => eval (fun _ => 1) w.val)
    have z := tangent (x.val - fun _ => 1) (fun w hw => by
      have a : eval x.val w = 0 := x.property w hw
      simp only [eval,Pi.sub_apply,mul_sub,sum_sub_distrib] at *
      rw [a]
      exact sub_nonpos.mpr (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) zero_le_one))
      (fun w hw => by
        have a : eval x.val w = eval (fun _ => 1) w := congrFun hx ⟨w,hw⟩
        simp only [eval,Pi.sub_apply,mul_sub,sum_sub_distrib] at a ⊢
        rw [a,sub_self])
    have m : ∀ w ∈ U, vector w = 0 := by
      intro w hw
      have a : eval x.val w = 0 := x.property w hw
      rw [sub_eq_zero.mp z] at a
      simp only [eval,mul_one] at a
      exact funext fun j => (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.cast_nonneg (w i))).mp
        a j (mem_univ j)
    have bot : Submodule.span ℝ (vector '' U) = ⊥ := by
      apply le_bot_iff.mp
      apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      exact m w hw
    unfold dim at hu
    rw [bot,finrank_bot] at hu
    omega
  omega

lemma strict_lower (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p)
    (det : Determines A H E)
    (sharedE : ∀ w, w ∈ U ↔ w ∈ E ∧ shared A H w) (i : I)
    (S : Finset (D → ℕ)) (strict : ∀ w, w ∈ S ↔ w ∈ E ∧ high A i w) :
    payment (Fintype.card D) (dim (active A H U i)) ≤ S.card := by
  apply payment_lower
  intro v weak zero
  refine Capacity.tangent A H E (fun w _ => (law w).2) (fun j w _ => (law w).1 j)
    ha ?_ i v ?_ (fun w hw g => zero w ((strict w).mpr ⟨hw,g⟩))
  · intro B data j
    obtain ⟨e,eq⟩ := det I B le_rfl data
    exact ⟨e.symm j,by simpa using eq (e.symm j)⟩
  intro w hw e
  rcases split (law w) e with g|g
  · exact (zero _ ((strict w).mpr ⟨hw,g⟩)).le
  exact weak w ⟨(sharedE w).mpr ⟨hw,g⟩,e⟩

#print axioms strict_lower
end Graviterra.Ties
end

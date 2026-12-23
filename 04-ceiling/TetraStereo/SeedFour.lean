module
public import TetraStereo.Extension
public import TetraStereo.Replication.Geometry

/-!
# Graviterra · A rank-one initial layer in dimension four

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Use the unperturbed gains of the fourteen-contact configuration, so that
each private comparison is an equality. The shear reserves coordinate 2
against coordinate 3 for k further extensions. The signed descent bound
controls every winning lattice vector, without any positivity assumption.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Extension
namespace SeedFour
open Replication.Descent Replication.Fourteen

lemma parameters (t : ℤ) (k : ℕ) (time : 9*((4:ℤ)+k)+21 ≤ t) :
    ∃ b c : ℕ, k ≤ c ∧ T 0 b c = t := by
  let b := ((t-30)%3).toNat
  let c := ((t-30-7*b)/3).toNat
  refine ⟨b,c,?_⟩
  unfold T
  dsimp [b,c]
  omega

def form (a b c : ℕ) (i : Fin 14) : P →ₗ[ℤ] ℤ where
  toFun x := value (shifted a b c (gain i)) x
  map_add' x y := by simp only [value,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [value,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma original (a b c : ℕ) (i : Fin 14) (x : P) :
    form a b c i (move a b c x) = value (gain i) x := by
  change value (shifted a b c (gain i)) (move a b c x) = _
  rw [shift_eq,back_move]

lemma sum_len (x : P) : (∑ i, x i) = len x := by
  rw [length4]
  simp [Fin.sum_univ_succ,add_assoc]

lemma reserve (a b c k : ℕ) (h : k ≤ c) (x : P) (pos : ∀ i, 0 < x i) :
    (k:ℤ) * move a b c x 2 < move a b c x 3 := by
  have am := mul_le_mul_of_nonneg_right (show (k:ℤ) ≤ c by exact_mod_cast h) (pos 2).le
  have u := mul_nonneg (Int.natCast_nonneg b) (pos 1).le
  have v := mul_nonneg (Int.natCast_nonneg a) (pos 0).le
  simp [move,row,tilt]
  linarith only [v,u,am,pos 3]

lemma only (a b c : ℕ) (x : P) (size : (∑ i, x i) ≤ T a b c)
    (h : ∀ i, 0 < form a b c i x) : x = move a b c q := by
  have win : Strict gain (back a b c x) := by
    intro i
    rw [← shift_eq]
    exact h i
  have bound := move_mono a b c (coordinate_minimum win)
  rw [move_back] at bound
  rw [sum_len,← cost_q] at size
  rw [length4,length4] at size
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  have b3 := bound 3
  funext j
  fin_cases j <;> simp <;> omega

lemma single (x : P) (p : 0 < x 0) :
    LinearIndependent ℝ (fun (_ : Fin 1) i => (x i : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c e
  have h := congrFun e 0
  simp only [Fin.sum_univ_one,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  have a : (0:ℝ) < x 0 := by exact_mod_cast p
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact (mul_eq_zero.mp h).resolve_right a.ne'

end SeedFour
open SeedFour Replication.Fourteen

theorem seed_four_offsets (a b c k : ℕ) (h : k ≤ c) :
    Layer (T a b c) 4 14 1 k := by
  have cq : ∀ i, 0 < q i := by decide
  have cp : ∀ i j, 0 < contacts i j := by decide
  refine ⟨Fin 4,Fin 14,Fin 1,inferInstance,inferInstance,inferInstance,
    2,3,form a b c,(fun i => move a b c (contacts i)),(fun _ => move a b c q),
    Fintype.card_fin _,Fintype.card_fin _,Fintype.card_fin _,by decide,
    (fun i => move_pos a b c (cp i)),(fun _ => move_pos a b c cq),
    (fun i => reserve a b c k h _ (cp i)),(fun _ => reserve a b c k h _ cq),
    ?_,?_,?_,?_,?_,?_,single _ (move_pos a b c cq 0)⟩
  · intro i
    rw [sum_len]
    exact (cost_private a b c i).2.2
  · intro _
    rw [sum_len]
    exact cost_q _ _ _
  · intro i
    rw [original]
    exact (private_signs i i).1 rfl
  · intro i j e
    rw [original]
    exact (private_signs i j).2 e
  · intro i _
    rw [original]
    exact win_q i
  intro x cost strict
  exact ⟨0,only a b c x cost strict⟩

theorem seed_four (T : ℤ) (k : ℕ) (time : 9*((4:ℤ)+k)+21 ≤ T) :
    Layer T 4 14 1 k := by
  obtain ⟨b,c,h,rfl⟩ := parameters T k time
  exact seed_four_offsets 0 b c k h

theorem fourteen_offsets (a b c : ℕ) :
    Realized (30 + 11*(a:ℤ) + 7*b + 3*c) 4 14 1 := by
  exact realize (by omega) (by decide) (seed_four_offsets a b c 0 (Nat.zero_le _))

#print axioms seed_four
end Graviterra.Extension
end


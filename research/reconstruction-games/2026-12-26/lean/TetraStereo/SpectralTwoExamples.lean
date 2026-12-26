module
public import TetraStereo.SpectralTwoUpper

/-! # Graviterra. An explicit strict frame for every rational exponent and every rational ray -/
@[expose] public section
namespace Graviterra.Isolation
open Finset

variable {k l d : ℕ}

def diff (x : Word d) (i : Fin d) : Word d
  | none => -x (some i)
  | some u => if u=i then x none else 0

def scale (i : Fin k) : ℤ := 2 * i.val + 1

def row (k l : ℕ) (x : Word (k+l)) (i : Fin k) : Word (k+l) := fun j =>
  scale i * (∑ u, diff x u j) + diff x (i.castAdd l) j

def baseG (k l : ℕ) (x : Word (k+l)) : Gaps (k+l) k
  | none => fun j => -(∑ i, row k l x i j)
  | some i => row k l x i

def baseZ (k l : ℕ) (x : Word (k+l)) (i : Fin l) : Word (k+l) :=
  diff x (i.natAdd k)

theorem diff_eq (x w : Word d) (i : Fin d) :
    score (diff x i) w = w (some i)*x none - w none*x (some i) := by
  rw [score,Fintype.sum_option,sum_eq_single i]
  · simp [diff];ring
  · intro j _ hj; simp [diff,hj]
  · simp

theorem row_eq (x w : Word (k+l)) (i : Fin k) :
    score (row k l x i) w = scale i*(∑ u, score (diff x u) w) + score (diff x (i.castAdd l)) w := by
  simp only [score,row,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  simp only [sum_mul]
  rw [sum_comm]

theorem base_kernel (k l : ℕ) (x w : Word (k+l)) :
    ((∀ j, score (baseG k l x (some j)) w = 0) ∧ (∀ j, score (baseZ k l x j) w = 0)) ↔
    ray x w := by
  have hr : ray x w ↔ ∀ i, score (diff x i) w = 0 := by
    simp only [ray,diff_eq,sub_eq_zero]
  rw [hr]
  simp only [baseG,baseZ,row_eq]
  constructor
  · rintro ⟨hy,hz⟩
    let S := ∑ i, score (diff x i) w
    have he : (∑ j : Fin k, score (diff x (j.castAdd l)) w) = S := by
      unfold S
      conv_rhs => rw [Fin.sum_univ_add]
      simp only [hz,sum_const_zero,add_zero]
    have hu : 0 < (∑ j : Fin k, scale j)+1 := by
      have h : 0 ≤ ∑ j : Fin k, scale j := sum_nonneg fun j _ => by unfold scale;omega
      omega
    have hsum : (∑ j : Fin k, (scale j*S + score (diff x (j.castAdd l)) w)) = 0 :=
      sum_eq_zero (fun j _ => hy j)
    rw [sum_add_distrib,←sum_mul,he] at hsum
    have hs : S = 0 := (mul_eq_zero.mp (show ((∑ j : Fin k, scale j)+1)*S = 0 by linarith)).resolve_left hu.ne'
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have hh := hy j
      change scale j*S + _ = 0 at hh
      simpa only [hs,mul_zero,zero_add] using hh
    exact hz
  · intro he
    simp [he]

theorem base_frame {x : Word (k+l)} (hk : 0 < k) (hx : ∀ i, 0 < x i) :
    ∃ H, Frame x (baseG k l x) (baseZ k l x) (fun _ => 1) H 1 := by
  let f (a : Option (Fin k)) := ∑ j, |baseG k l x a j|
  let u (a : Fin l) := ∑ j, |baseZ k l x a j|
  have hf (a) : 0 ≤ f a := sum_nonneg fun _ _ => abs_nonneg _
  have hu (a) : 0 ≤ u a := sum_nonneg fun _ _ => abs_nonneg _
  have ha := sum_nonneg (s:=univ) fun a _ => hf a
  have hb := sum_nonneg (s:=univ) fun a _ => hu a
  refine ⟨(∑ a, f a)+(∑ a, u a)+1,hx,hk,by omega,fun _ => by decide,
    fun _ => le_rfl,?_,?_,fun i => ?_,base_kernel k l x⟩
  · intro a i
    have h1 : |baseG k l x a i| ≤ f a := single_le_sum (f:=fun j => |baseG k l x a j|) (fun _ _ => abs_nonneg _) (mem_univ _)
    have h2 := single_le_sum (fun j _ => hf j) (mem_univ a)
    omega
  · intro a i
    have h1 : |baseZ k l x a i| ≤ u a := single_le_sum (f:=fun j => |baseZ k l x a j|) (fun _ _ => abs_nonneg _) (mem_univ _)
    have h2 := single_le_sum (fun j _ => hu j) (mem_univ a)
    omega
  · simp [baseG]

theorem row_order {x : Word (k+l)} (hx : ∀ i, 0 < x i) (j : Option (Fin (k+l))) :
    ((∀ i, 0 < row k l x i j) ∧ StrictMono (fun i => row k l x i j)) ∨
    ((∀ i, row k l x i j < 0) ∧ StrictAnti (fun i => row k l x i j)) := by
  have gap (i u : Fin k) (h : i < u) : scale i + 2 ≤ scale u := by
    unfold scale; omega
  have sp (i : Fin k) : 0 < scale i := by unfold scale;omega
  cases j with
  | none =>
    let S := ∑ i : Fin (k+l), x (some i)
    have hu (i : Fin k) : x (some (i.castAdd l)) ≤ S :=
      single_le_sum (fun j _ => (hx (some j)).le) (mem_univ _)
    have he (i) : row k l x i none = scale i*(-S) - x (some (i.castAdd l)) := by
      simp [row,diff,S,sub_eq_add_neg]
    right
    constructor
    · intro i
      rw [he]
      have hp := (hx _).trans_le (hu i)
      nlinarith [sp i,hx (some (i.castAdd l))]
    · intro i u hi
      dsimp only
      rw [he,he]
      have hp := (hx _).trans_le (hu i)
      nlinarith [mul_le_mul_of_nonneg_right (gap i u hi) hp.le,hu i,hx (some (u.castAdd l))]
  | some j =>
    have he (i) : row k l x i (some j) =
        scale i*x none + if j=i.castAdd l then x none else 0 := by simp [row,diff]
    have ht := hx none
    left
    constructor
    · intro i
      rw [he]
      split <;> nlinarith [sp i]
    · intro i u hi
      dsimp only
      rw [he,he]
      split_ifs <;> nlinarith [mul_le_mul_of_nonneg_right (gap i u hi) ht.le]

theorem base_strict {x : Word (k+l)} (hk : 0 < k) (hx : ∀ i, 0 < x i)
    (j : Option (Fin (k+l))) : Function.Injective (ext (baseG k l x) j) := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  rcases row_order hx j with ⟨hp,hm⟩|⟨hp,hm⟩
  · have hn : -(∑ i, row k l x i j) < 0 := neg_neg_of_pos (sum_pos (fun i _ => hp i) hne)
    rintro (_|(_|i)) (_|(_|u)) he <;> simp only [ext,baseG] at he ⊢
    all_goals first | exact congrArg some (congrArg some (hm.injective he)) |
      grind
  · have hn : 0 < -(∑ i, row k l x i j) := neg_pos.mpr (sum_neg (fun i _ => hp i) hne)
    rintro (_|(_|i)) (_|(_|u)) he <;> simp only [ext,baseG] at he ⊢
    all_goals first | exact congrArg some (congrArg some (hm.injective he)) |
      grind

end Graviterra.Isolation

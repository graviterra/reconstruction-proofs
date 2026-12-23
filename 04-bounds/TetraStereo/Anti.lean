module
public import TetraStereo.TieRank
public import Mathlib.Analysis.Convex.Extreme

/-!
# Graviterra · The opposite vertex and a separating functional
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A finite count panel with an extreme point separates directions.
Reverse its nonzero inequalities and maximize the set of equalities.
The result is tight on a spanning family. A positive combination of
the counts can strictly order all chosen extreme points below it.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity Filter
open scoped Classical
variable {D : Type} [Fintype D]
set_option maxHeartbeats 1000000

private lemma eval_ray (x u : D → ℝ) (r : ℝ) (w : D → ℕ) :
    eval (x+r•u) w = eval x w + r * eval u w := by
  simp only [eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma no_descent {G : (D → ℕ) → ℝ} {Q : Finset (D → ℕ)}
    {x : D → ℝ} (v : x ∈ ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ)
    (u : D → ℝ) (a : ∀ w ∈ Q, eval (x+u) w ≤ G w)
    (b : ∀ w ∈ Q, eval (x-u) w ≤ G w) : u = 0 := by
  have e : x+u = x := by
    apply v.2 (x₁ := x+u) a (x₂ := x-u) b
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext j
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  exact add_eq_left.mp e

theorem vertex_full (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : V.Nonempty) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    ∀ u : D → ℝ, (∀ w ∈ Q, eval u w = 0) → u = 0 := by
  obtain ⟨x,hx⟩ := ne
  intro u h
  refine no_descent (vertices hx) u ?_ ?_
  · intro w hw
    have k : eval (x+u) w = eval x w + eval u w := by
      simp [eval,mul_add,sum_add_distrib]
    rw [k,h w hw,add_zero]
    exact (vertices hx).1 w hw
  intro w hw
  have k : eval (x-u) w = eval x w - eval u w := by
    simp [eval,mul_sub,sum_sub_distrib]
  rw [k,h w hw,sub_zero]
  exact (vertices hx).1 w hw

private lemma opposite_feasible (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) :
    ∃ z : D → ℝ, ∀ w ∈ Q, w ≠ 0 → G w ≤ eval z w := by
  let t := ∑ w ∈ Q, |G w|
  have pos : 0 ≤ t := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨fun _ => t,?_⟩
  intro w hw zw
  obtain ⟨j,hj⟩ := Function.ne_iff.mp zw
  have p : (1 : ℝ) ≤ w j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  calc
    _ ≤ |G w| := le_abs_self _
    _ ≤ t := single_le_sum (f := fun v => |G v|) (fun v _ => abs_nonneg _) hw
    _ ≤ (w j : ℝ) * t := le_mul_of_one_le_left pos p
    _ ≤ _ := single_le_sum (f := fun i => (w i : ℝ) * t)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) pos) (mem_univ j)

theorem anti_vertex (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ))
    (full : ∀ u : D → ℝ, (∀ w ∈ Q, eval u w = 0) → u = 0) :
    ∃ z : D → ℝ, (∀ w ∈ Q, w ≠ 0 → G w ≤ eval z w) ∧
      ∀ u : D → ℝ, (∀ w ∈ Q, w ≠ 0 → eval z w = G w → eval u w = 0) → u = 0 := by
  classical
  let E := Q.erase 0
  let good (z : D → ℝ) := ∀ w ∈ E, G w ≤ eval z w
  let hit (z : D → ℝ) := E.filter fun w => eval z w = G w
  let S := E.powerset.filter fun F => ∃ z, good z ∧ hit z = F
  have mem {z} (h : good z) : hit z ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),z,h,rfl⟩
  obtain ⟨a,ha⟩ := opposite_feasible G Q
  have ne : S.Nonempty := ⟨hit a,mem fun w hw => ha w (mem_erase.mp hw).2 (mem_erase.mp hw).1⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image S card ne
  obtain ⟨z,hz,rfl⟩ := (mem_filter.mp hF).2
  refine ⟨z,fun w hw e => hz w (mem_erase.mpr ⟨e,hw⟩),?_⟩
  have nonneg (u : D → ℝ) (null : ∀ w ∈ hit z, eval u w = 0) (p) (hp : p ∈ E) :
      0 ≤ eval u p := by
    by_contra! lt
    let T := E.filter fun w => eval u w < 0
    let step (w) := (eval z w - G w) / -eval u w
    obtain ⟨b,hb,min⟩ := exists_min_image T step ⟨p,mem_filter.mpr ⟨hp,lt⟩⟩
    obtain ⟨pb,ub⟩ := mem_filter.mp hb
    have nb : eval z b ≠ G b := fun e => ub.ne (null b (mem_filter.mpr ⟨pb,e⟩))
    have pos : 0 < step b := div_pos (sub_pos.mpr (lt_of_le_of_ne (hz b pb) nb.symm))
      (neg_pos.mpr ub)
    let y := z + step b • u
    have ok : good y := by
      intro w hw
      rw [show y = _ from rfl,eval_ray]
      by_cases l : eval u w < 0
      · have e := (le_div_iff₀ (neg_pos.mpr l)).mp (min w (mem_filter.mpr ⟨hw,l⟩))
        linarith only [e]
      exact (hz w hw).trans (le_add_of_nonneg_right (mul_nonneg pos.le (not_lt.mp l)))
    have increase : hit z ⊂ hit y := by
      constructor
      · intro w hw
        obtain ⟨q,r⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨q,by rw [show y = _ from rfl,eval_ray,null w hw,mul_zero,add_zero,r]⟩
      intro sub
      have new : b ∈ hit y := by
        refine mem_filter.mpr ⟨pb,?_⟩
        rw [show y = _ from rfl,eval_ray]
        have d : step b * -eval u b = eval z b - G b :=
          div_mul_cancel₀ _ (neg_pos.mpr ub).ne'
        linarith only [d]
      exact nb (mem_filter.mp (sub new)).2
    exact (card_lt_card increase).not_ge (hmax _ (mem ok))
  intro u ker
  have n : ∀ w ∈ hit z, eval u w = 0 := by
    intro w hw
    obtain ⟨q,e⟩ := mem_filter.mp hw
    exact ker w (mem_erase.mp q).2 (mem_erase.mp q).1 e
  apply full
  intro w hw
  by_cases eq : w = 0
  · simp [eq,eval]
  have m := mem_erase.mpr ⟨eq,hw⟩
  have neg (v) : eval (-u) v = -eval u v := by simp [eval,sum_neg_distrib]
  have r := nonneg (-u) (fun v h => by rw [neg,n v h,neg_zero]) w m
  rw [neg,neg_nonneg] at r
  exact le_antisymm r (nonneg u n w m)

/-- A single positive weighted sum preserves the distinction made by
the entire panel on any prescribed finite list. -/
theorem positive_weights (Q : Finset (D → ℕ)) (V : Finset (D → ℝ)) :
    ∃ p : (D → ℕ) → ℝ, (∀ w, 0 < p w) ∧
      ∀ x ∈ V, ∀ y ∈ V, (∑ w ∈ Q, p w * eval x w) = ∑ w ∈ Q, p w * eval y w →
        ∀ w ∈ Q, eval x w = eval y w := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => zero_lt_one,by simp⟩
  | @insert w Q hw ih =>
    obtain ⟨p,pos,sep⟩ := ih
    let f (x : D → ℝ) := ∑ v ∈ Q, p v * eval x v
    have large : ∀ᶠ n : ℕ in atTop, ∀ x ∈ V, ∀ y ∈ V,
        (f y - f x) / (eval x w - eval y w) < (n:ℝ) := by
      apply V.eventually_all.mpr
      intro x _
      apply V.eventually_all.mpr
      intro y _
      obtain ⟨k,h⟩ := exists_nat_gt ((f y - f x) / (eval x w - eval y w))
      filter_upwards [eventually_ge_atTop k] with n hn
      exact h.trans_le (Nat.cast_le.mpr hn)
    obtain ⟨n,l,z⟩ := (large.and (eventually_gt_atTop 0)).exists
    let q (v) := if v = w then (n:ℝ) else p v
    have eq (x) : (∑ v ∈ insert w Q, q v * eval x v) = (n:ℝ) * eval x w + f x := by
      rw [sum_insert hw]
      congr 1
      · simp [q]
      exact sum_congr rfl fun v hv => by
        simp [q,show v ≠ w from fun e => hw (e ▸ hv)]
    refine ⟨q,fun v => ?_,?_⟩
    · unfold q
      split
      · exact Nat.cast_pos.mpr z
      exact pos _
    intro x hx y hy e v hv
    rw [eq,eq] at e
    have hit : eval x w = eval y w := by
      by_contra a
      exact (l x hx y hy).ne ((div_eq_iff (sub_ne_zero.mpr a)).mpr (by linarith only [e]))
    rcases mem_insert.mp hv with rfl|h
    · exact hit
    rw [hit] at e
    exact sep x hx y hy (add_left_cancel e) v h

private lemma strict_eval (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : 2 ≤ V.card) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ)
    {z : D → ℝ} (hz : ∀ w ∈ Q, w ≠ 0 → G w ≤ eval z w) (x) (hx : x ∈ V) :
    ∃ w ∈ Q, eval x w < eval z w := by
  obtain ⟨y,hy,h⟩ := exists_mem_ne ne x
  by_contra! bad
  have dominate (w) (hw : w ∈ Q) : eval y w ≤ eval x w := by
    by_cases a : w = 0
    · simp [a,eval]
    exact ((vertices hy).1 w hw).trans ((hz w hw a).trans (bad w hw))
  have e : x-y = 0 := by
    refine no_descent (vertices hy) (x-y) ?_ ?_
    · intro w hw
      rw [add_sub_cancel]
      exact (vertices hx).1 w hw
    intro w hw
    have d : eval (y-(x-y)) w = eval y w - (eval x w - eval y w) := by
      simp [eval,mul_sub,sum_sub_distrib]
    rw [d]
    exact (sub_le_self _ (sub_nonneg.mpr (dominate w hw))).trans ((vertices hy).1 w hw)
  exact h (sub_eq_zero.mp e).symm

/-- The objective is a positive linear combination of all the original
normals, even when a zero count occurs or an inequality is redundant. -/
theorem anti_positive (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : 2 ≤ V.card) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    ∃ (c z : D → ℝ) (p : (D → ℕ) → ℝ), (∀ w, 0 < p w) ∧
      (∀ j, c j = ∑ w ∈ Q, p w * vector w j) ∧
      Function.Injective (fun x : ↥V => ∑ j, c j * x.val j) ∧
      (∀ x ∈ V, (∑ j, c j * x j) < ∑ j, c j * z j) ∧
      (∀ w ∈ Q, w ≠ 0 → G w ≤ eval z w) ∧
      (∀ u : D → ℝ, (∀ w ∈ Q, w ≠ 0 → eval z w = G w → eval u w = 0) → u = 0) ∧
      dim {w | w ∈ Q ∧ eval z w = G w} = Fintype.card D := by
  have full := vertex_full G Q V (card_pos.mp (by omega)) vertices
  obtain ⟨z,hz,span⟩ := anti_vertex G Q full
  obtain ⟨p,pos,sep⟩ := positive_weights Q V
  let c := fun j => ∑ w ∈ Q, p w * vector w j
  have eq (x : D → ℝ) : (∑ j, c j * x j) = ∑ w ∈ Q, p w * eval x w := by
    simp only [c,eval,vector,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  refine ⟨c,z,p,pos,fun _ => rfl,?_,?_,hz,span,?_⟩
  · intro x y e
    change (∑ j, c j * x.val j) = ∑ j, c j * y.val j at e
    rw [eq,eq] at e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply full
    intro w hw
    have a := sep x.val x.property y.val y.property e w hw
    simp only [eval,Pi.sub_apply,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr a
  · intro x hx
    rw [eq,eq]
    apply sum_lt_sum
    · intro w hw
      apply mul_le_mul_of_nonneg_left _ (pos w).le
      by_cases a : w = 0
      · simp [a,eval]
      exact ((vertices hx).1 w hw).trans (hz w hw a)
    obtain ⟨w,hw,e⟩ := strict_eval G Q V ne vertices hz x hx
    exact ⟨w,hw,mul_lt_mul_of_pos_left e (pos w)⟩
  let U := {w | w ∈ Q ∧ eval z w = G w}
  have b : vanish U = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    exact span u fun w hw _ e => hu w ⟨hw,e⟩
  have a := dimension U
  rw [Submodule.finrank_eq_zero.mpr b,add_zero] at a
  exact a

theorem anti (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : 2 ≤ V.card) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    ∃ c z : D → ℝ, Function.Injective (fun x : ↥V => ∑ j, c j * x.val j) ∧
      (∀ x ∈ V, (∑ j, c j * x j) < ∑ j, c j * z j) ∧
      (∀ w ∈ Q, w ≠ 0 → G w ≤ eval z w) ∧
      dim {w | w ∈ Q ∧ eval z w = G w} = Fintype.card D := by
  obtain ⟨c,z,_,_,_,a,b,d,_,f⟩ := anti_positive G Q V ne vertices
  exact ⟨c,z,a,b,d,f⟩

#print axioms anti_vertex
#print axioms anti_positive
#print axioms anti
end Graviterra.Ties
end

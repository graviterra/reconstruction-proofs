module
public import TetraStereo.Polar
public import TetraStereo.Anti
public import TetraStereo.Minimum

/-!
# Graviterra · From an inequality construction to a minimum panel
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

In a downward polyhedron with a bound on each coordinate, every point can
be improved for a fixed count objective until the active rows determine a
vertex. Taking the support function of the vertices then recovers the
whole polyhedron, even if some inequalities have slack at every vertex.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Facets
open Finset Capacity
open scoped Classical
variable {D : Type} [Fintype D]
set_option maxHeartbeats 1000000

private lemma advance_eval (x u : D → ℝ) (r : ℝ) (w : D → ℕ) :
    eval (x+r•u) w = eval x w + r * eval u w := by
  simp only [eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem improve (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ))
    (rows : ∀ j, coord j ∈ Q) (x : D → ℝ) (hx : ∀ w ∈ Q, eval x w ≤ G w) (p : D → ℕ) :
    ∃ z ∈ ({y : D → ℝ | ∀ w ∈ Q, eval y w ≤ G w} : Set _).extremePoints ℝ,
      eval x p ≤ eval z p := by
  let good (z : D → ℝ) := (∀ w ∈ Q, eval z w ≤ G w) ∧ eval x p ≤ eval z p
  let hit (z : D → ℝ) := Q.filter fun w => eval z w = G w
  let S := Q.powerset.filter fun F => ∃ z, good z ∧ hit z = F
  have mem {z} (h : good z) : hit z ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),z,h,rfl⟩
  have ne : S.Nonempty := ⟨hit x,mem ⟨hx,le_rfl⟩⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image S card ne
  obtain ⟨z,hz,rfl⟩ := (mem_filter.mp hF).2
  have descent (u : D → ℝ) (null : ∀ w ∈ hit z, eval u w = 0)
      (rise : 0 ≤ eval u p) (j : D) : u j ≤ 0 := by
    by_contra! lt
    let T := Q.filter fun w => 0 < eval u w
    let step (w) := (G w - eval z w) / eval u w
    obtain ⟨b,hb,min⟩ := exists_min_image T step
      ⟨coord j,mem_filter.mpr ⟨rows j,by rwa [read_coord]⟩⟩
    obtain ⟨pb,ub⟩ := mem_filter.mp hb
    have nb : eval z b ≠ G b := fun e => ub.ne' (null b (mem_filter.mpr ⟨pb,e⟩))
    have pos : 0 < step b := div_pos (sub_pos.mpr (lt_of_le_of_ne (hz.1 b pb) nb)) ub
    let y := z + step b • u
    have ok : good y := by
      refine ⟨?_,hz.2.trans ?_⟩
      · intro w hw
        rw [show y = _ from rfl,advance_eval]
        by_cases l : 0 < eval u w
        · have e := (le_div_iff₀ l).mp (min w (mem_filter.mpr ⟨hw,l⟩))
          linarith only [e]
        exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos.le (not_lt.mp l))).trans
          (hz.1 w hw)
      rw [show y = _ from rfl,advance_eval]
      exact le_add_of_nonneg_right (mul_nonneg pos.le rise)
    have increase : hit z ⊂ hit y := by
      constructor
      · intro w hw
        obtain ⟨q,r⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨q,by rw [show y = _ from rfl,advance_eval,null w hw,mul_zero,add_zero,r]⟩
      intro sub
      have new : b ∈ hit y := by
        refine mem_filter.mpr ⟨pb,?_⟩
        rw [show y = _ from rfl,advance_eval]
        have d : step b * eval u b = G b - eval z b := div_mul_cancel₀ _ ub.ne'
        linarith only [d]
      exact nb (mem_filter.mp (sub new)).2
    exact (card_lt_card increase).not_ge (hmax _ (mem ok))
  have ker (u : D → ℝ) (null : ∀ w ∈ hit z, eval u w = 0) : u = 0 := by
    have neg (w) : eval (-u) w = -eval u w := by simp [eval,sum_neg_distrib]
    have negNull : ∀ w ∈ hit z, eval (-u) w = 0 := by
      intro w hw
      rw [neg,null w hw,neg_zero]
    have nonpos (v : D → ℝ) (h : ∀ w ∈ hit z, eval v w = 0) : eval v p ≤ 0 := by
      by_contra! hp
      exact hp.not_ge (sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (descent v h hp.le i))
    have lo := nonpos (-u) negNull
    rw [neg,neg_nonpos] at lo
    funext i
    exact le_antisymm (descent u null lo i) (neg_nonpos.mp
      (descent (-u) negNull (by rw [neg];exact neg_nonneg.mpr (nonpos u null)) i))
  refine ⟨z,⟨hz.1,?_⟩,hz.2⟩
  rintro y hy v hv ⟨a,b,pa,pb,ab,e⟩
  apply sub_eq_zero.mp
  apply ker
  intro w hw
  obtain ⟨m,t⟩ := mem_filter.mp hw
  have combo : a * eval y w + b * eval v w = G w := by
    rw [← t,← e]
    simp only [eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> exact sum_congr rfl (fun _ _ => by ring)
  have same : eval y w = G w := by
    refine (hy w m).eq_of_not_lt ?_
    intro l
    have l' := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left l pa)
      (mul_le_mul_of_nonneg_left (hv w m) pb.le)
    rw [← add_mul,ab,one_mul,combo] at l'
    exact lt_irrefl _ l'
  have sub : eval (y-z) w = eval y w - eval z w := by simp [eval,mul_sub,sum_sub_distrib]
  rw [sub,same,t,sub_self]

theorem attainment (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : V.Nonempty) (rows : ∀ j, coord j ∈ Q)
    (vertices : (V : Set (D → ℝ)) =
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    ∃ H : (D → ℕ) → ℝ, covers H Set.univ V ∧
      (∀ a ∈ V, ∃ w, strictAt V a w ∧ ∀ j, 0 < w j) ∧ CompletePanel H Q := by
  choose a mem top using fun w : D → ℕ => exists_max_image V (fun x => eval x w) ne
  let H := fun w => eval (a w) w
  have data : covers H Set.univ V := ⟨fun x hx w _ => top w x hx,fun w _ => ⟨_,mem w,rfl⟩⟩
  have eq : P H = {x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} := by
    ext x
    constructor
    · intro hx w hw
      have h : a w ∈ (V : Set (D → ℝ)) := mem w
      rw [vertices] at h
      exact (hx w).trans (h.1 w hw)
    intro hx p
    obtain ⟨z,hz,le⟩ := improve G Q rows x hx p
    rw [← vertices] at hz
    exact le.trans (top p z hz)
  refine ⟨H,data,?_,?_⟩
  · intro x hx
    apply (expose_vertex data (a := x) ?_).2
    rw [eq,← vertices]
    exact hx
  intro x hx
  change x ∈ P H
  rw [eq]
  intro w hw
  have h : a w ∈ (V : Set (D → ℝ)) := mem w
  rw [vertices] at h
  exact (hx w hw).trans (h.1 w hw)

end Graviterra.Facets
end

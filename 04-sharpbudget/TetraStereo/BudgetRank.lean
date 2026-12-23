module
public import TetraStereo.Capacity
public import TetraStereo.Parity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Graviterra · Dimension and completion of active word measurements

Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {D : Type} [Fintype D]

def vector (p : D → ℕ) (j : D) := (p j : ℝ)

def dim (U : Set (D → ℕ)) : ℕ := finrank ℝ (Submodule.span ℝ (vector '' U))

def vanish (U : Set (D → ℕ)) : Submodule ℝ (D → ℝ) where
  carrier := {x | ∀ w ∈ U, eval x w = 0}
  zero_mem' := by intro p _;simp [eval]
  add_mem' := by
    intro x y a b p hp
    have hx := a p hp
    have hy := b p hp
    simp only [eval,Pi.add_apply,mul_add,sum_add_distrib] at *
    rw [hx,hy,add_zero]
  smul_mem' := by
    intro c x h p hp
    have e : eval (c • x) p = c * eval x p := by
      simp only [eval,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [e,h p hp,mul_zero]

lemma dimension (U : Set (D → ℕ)) : dim U + finrank ℝ (vanish U) = Fintype.card D := by
  classical
  let e := dotProductEquiv ℝ D
  let W := Submodule.span ℝ (vector '' U)
  have eq : (W.map e.toLinearMap).dualCoannihilator = vanish U := by
    unfold W
    rw [Submodule.map_span]
    apply SetLike.coe_injective
    rw [Submodule.coe_dualCoannihilator_span]
    ext x
    constructor
    · intro h p hp
      exact h _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    rintro (h : x ∈ vanish U) _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact h p hp
  have t := Subspace.finrank_add_finrank_dualCoannihilator_eq (W.map e.toLinearMap)
  rw [eq,e.finrank_map_eq,finrank_pi] at t
  exact t
end Graviterra.Ties

namespace Graviterra.Budgets
open Finset Module Capacity Ties Filter Replication.FiniteBudget
open scoped Classical

variable {D I J : Type} [Fintype D] [Fintype I] [Fintype J]
variable {A : I → D → ℝ} {B : J → D → ℝ} {H : (D → ℕ) → ℝ} {N : ℕ}

def panel (D : Type) [Fintype D] (N : ℕ) : Finset (D → ℕ) :=
  insert 0 (univ.image fun w : Word D N => w.val)

lemma mem_panel {p : D → ℕ} : p ∈ panel D N ↔ cost p ≤ N := by
  rw [panel,mem_insert,mem_image]
  constructor
  · rintro (rfl | ⟨x,_,rfl⟩)
    · simp [cost]
    exact x.property.2
  intro h
  by_cases z : p = 0
  · exact Or.inl z
  obtain ⟨i,hi⟩ := Function.ne_iff.mp z
  have pos : 0 < cost p := (Nat.pos_of_ne_zero hi).trans_le
    (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact Or.inr ⟨⟨p,pos,h⟩,mem_univ _,rfl⟩

def Records (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (p : D → ℕ) : Prop :=
  (∀ i, eval (A i) p ≤ H p) ∧ ∃ i, eval (A i) p = H p

def active (a : D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) :=
  {p | cost p ≤ N ∧ eval a p = H p}

def Ready (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) : Prop :=
  ∀ i, (∃ p, cost p ≤ N ∧ high A i p) ∧ dim (active (A i) H N) = Fintype.card D

def Known (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ Fintype.card I →
    (∀ p, cost p ≤ N → Records B H p) → ∃ e : I ≃ J, ∀ i, B (e i) = A i

theorem full_iff (a : D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) :
    dim (active a H N) = Fintype.card D ↔
      ∀ x : D → ℝ, (∀ p, cost p ≤ N → eval a p = H p → eval x p = H p) → x = a := by
  have dimEq := dimension (active a H N)
  constructor
  · intro h x hx
    have bot : vanish (active a H N) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have mem : x - a ∈ vanish (active a H N) := by
      intro p hp
      have e := hx _ hp.1 hp.2
      rw [← hp.2] at e
      simp only [eval,Pi.sub_apply,mul_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr e
    rw [bot,Submodule.mem_bot,sub_eq_zero] at mem
    exact mem
  intro det
  have bot : vanish (active a H N) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    refine add_right_cancel ((det (x+a) ?_).trans (zero_add a).symm)
    intro p hp ha
    have z : eval x p = 0 := hx p ⟨hp,ha⟩
    rw [← ha]
    simp only [eval,Pi.add_apply,mul_add,sum_add_distrib] at z ⊢
    rw [z,zero_add]
  rw [bot,finrank_bot,add_zero] at dimEq
  exact dimEq

omit [Fintype I] in
lemma records_high (data : ∀ p, Records A H p) {i : I} {p : D → ℕ} (win : high A i p) :
    eval (A i) p = H p := by
  obtain ⟨j,hj⟩ := (data p).2
  have e : j = i := Classical.byContradiction fun ne =>
    (win j ne).not_ge ((data p).1 i |>.trans_eq hj.symm)
  exact e ▸ hj

theorem rank_necessary [Nonempty D] (data : ∀ p, Records A H p) (basis : ∀ i, ∃ p, high A i p)
    (known : Known A H N) : Ready A H N := by
  have h := needed A H (panel D N) (fun p _ => (data p).2) (fun i p _ => (data p).1 i) basis
  have det (B : I → D → ℝ) (test : ∀ p ∈ panel D N, Records B H p) : ∀ i, ∃ j, B i = A j := by
    obtain ⟨e,he⟩ := known I B le_rfl fun p hp => test p (mem_panel.mpr hp)
    intro i
    exact ⟨e.symm i,by simpa using he (e.symm i)⟩
  intro i
  obtain ⟨⟨p,hp,hi⟩,d⟩ := h det i
  exact ⟨⟨p,mem_panel.mp hp,hi⟩,(full_iff _ _ _).mpr (fun x hx =>
    d x (fun q hq => hx q (mem_panel.mp hq)))⟩

theorem eventual_ready (data : ∀ p, Records A H p) (basis : ∀ i, ∃ p, high A i p) :
    ∃ N, Ready A H N := by
  choose p win using basis
  let q := fun i j (n : ℕ) (k : D) => n * p i k + if k = j then 1 else 0
  have val (x : D → ℝ) i j n : eval x (q i j n) = n * eval x (p i) + x j := by
    simp [eval,q,add_mul,mul_assoc,ite_mul,sum_add_distrib,mul_sum]
  have many : ∀ᶠ n in atTop, ∀ i j, high A i (q i j n) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    by_cases e : k = i
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    filter_upwards [large (sub_pos.mpr (win i k e)) (A i j - A k j)] with n hn
    intro _
    rw [val,val]
    linarith
  obtain ⟨n,hn⟩ := many.exists
  let U := univ.image (fun i => cost (p i)) ∪
    univ.image (fun ij : I × D => cost (q ij.1 ij.2 n))
  let N := U.sup id
  have hp i : cost (p i) ≤ N := le_sup (f := id) (s := U)
    (mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ i))))
  have hq i j : cost (q i j n) ≤ N := le_sup (f := id) (s := U)
    (mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ (i,j)))))
  refine ⟨N,fun i => ⟨⟨p i,hp i,win i⟩,(full_iff _ _ _).mpr ?_⟩⟩
  intro x hx
  funext j
  have eq := (hx _ (hp i) (records_high data (win i))).trans (records_high data (win i)).symm
  have eq' := (hx _ (hq i j) (records_high data (hn i j))).trans (records_high data (hn i j)).symm
  rw [val,val,eq] at eq'
  exact add_left_cancel eq'

end Graviterra.Budgets
end

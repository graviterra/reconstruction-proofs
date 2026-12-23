module
public import TetraStereo.BudgetRank

@[expose] public section

/-!
# Graviterra · An intrinsic decoder and the least copy budget
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Budgets
open Finset Capacity Ties Replication.FiniteBudget
open scoped Classical

variable {D I J : Type} [Fintype D] [Fintype I] [Fintype J]
variable {A : I → D → ℝ} {B : J → D → ℝ} {H : (D → ℕ) → ℝ} {N : ℕ}

def Clique (H : (D → ℕ) → ℝ) (N : ℕ) (p : I → D → ℕ) : Prop :=
  (∀ i, cost (p i) ≤ N) ∧ ∀ i k, i ≠ k → H (p i + p k) < H (p i) + H (p k)

def Fits (H : (D → ℕ) → ℝ) (N : ℕ) (p : D → ℕ) (x : D → ℝ) : Prop :=
  ∀ q, cost q ≤ N → H (p + q) = H p + H q → eval x q = H q

lemma joined (x : D → ℝ) (p q : D → ℕ) :
    eval x (p+q) = eval x p + eval x q := by simp [eval,add_mul,sum_add_distrib]

lemma joined_cost (p q : D → ℕ) : cost (p+q) = cost p + cost q := by
  simp [cost,sum_add_distrib]

omit [Fintype J] in
theorem joint_equality (data : ∀ w, cost w ≤ 2*N → Records B H w) {p q : D → ℕ}
    (hp : cost p ≤ N) (hq : cost q ≤ N) :
    H (p+q) ≤ H p + H q ∧
    (H (p+q) = H p + H q ↔ ∃ j, eval (B j) p = H p ∧ eval (B j) q = H q) := by
  have hs := data (p+q) (by rw [joined_cost]; omega)
  have lp := (data p (by omega)).1
  have lq := (data q (by omega)).1
  obtain ⟨k,hk⟩ := hs.2
  rw [joined] at hk
  have le : H (p+q) ≤ H p + H q := hk ▸ add_le_add (lp k) (lq k)
  refine ⟨le,?_,?_⟩
  · intro eq
    exact ⟨k,by linarith [lp k,lq k],by linarith [lp k,lq k]⟩
  rintro ⟨j,jp,jq⟩
  have h := hs.1 j
  rw [joined,jp,jq] at h
  exact le.antisymm h

omit [Fintype I] in
theorem has_clique (data : ∀ w, Records A H w) (ready : Ready A H N) :
    ∃ p : I → D → ℕ, Clique H N p := by
  choose p hp win using fun i => (ready i).1
  refine ⟨p,hp,?_⟩
  intro i k ne
  obtain ⟨le,eq⟩ := joint_equality (fun w _ => data w) (hp i) (hp k)
  apply lt_of_le_of_ne le
  intro e
  obtain ⟨j,ji,jk⟩ := eq.mp e
  have ei : j = i := Classical.byContradiction fun h =>
    (win i j h).not_ge (((data _).1 i).trans_eq ji.symm)
  have ek : j = k := Classical.byContradiction fun h =>
    (win k j h).not_ge (((data _).1 k).trans_eq jk.symm)
  exact ne (ei.symm.trans ek)

/-- Every clique of full size forces distinct unique maximizers, also for
a competing list. Equality of the doubled measurement identifies every
word won by its representative, ties included. -/
theorem clique_assignment (data : ∀ w, cost w ≤ 2*N → Records B H w)
    (size : Fintype.card J ≤ Fintype.card I) {p : I → D → ℕ} (cl : Clique H N p) :
    ∃ e : I ≃ J, (∀ i j, eval (B j) (p i) = H (p i) ↔ j = e i) ∧
      ∀ i q, cost q ≤ N → (H (p i + q) = H (p i) + H q ↔ eval (B (e i)) q = H q) := by
  choose f eq using fun i => (data (p i) (by have := cl.1 i; omega)).2
  have unique i k (h : eval (B (f k)) (p i) = H (p i)) : i = k := by
    by_contra ne
    exact (cl.2 i k ne).ne ((joint_equality data (cl.1 i) (cl.1 k)).2.mpr ⟨f k,h,eq k⟩)
  have inj : Function.Injective f := fun i k h => unique i k (by rw [← h]; exact eq i)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective _ inj) size⟩
  let e := Equiv.ofBijective f bij
  have only (i : I) (j : J) : eval (B j) (p i) = H (p i) ↔ j = e i := by
    constructor
    · intro h
      obtain ⟨k,rfl⟩ := bij.2 j
      rw [unique i k h]
      rfl
    intro h
    exact h.symm ▸ eq i
  refine ⟨e,only,fun i q hq => ?_⟩
  rw [(joint_equality data (cl.1 i) hq).2]
  constructor
  · rintro ⟨j,hj,hit⟩
    rwa [← (only i j).mp hj]
  exact fun h => ⟨e i,eq i,h⟩

theorem decode_any (data : ∀ w, Records A H w) (ready : Ready A H N)
    {p : I → D → ℕ} (cl : Clique H N p) :
    ∃ e : I ≃ I, ∀ i x, Fits H N (p i) x ↔ x = A (e i) := by
  obtain ⟨e,_,rel⟩ := clique_assignment (fun w _ => data w) le_rfl cl
  refine ⟨e,?_⟩
  intro i x
  constructor
  · intro fit
    exact (full_iff _ _ _).mp (ready (e i)).2 x fun q hq hit =>
      fit q hq ((rel i q hq).mpr hit)
  rintro rfl q hq eq
  exact (rel i q hq).mp eq

theorem doubled_suffices (data : ∀ w, Records A H w) (ready : Ready A H N) :
    Known A H (2*N) := by
  obtain ⟨p,hp⟩ := has_clique data ready
  obtain ⟨e,eq⟩ := decode_any data ready hp
  intro J _ B size test
  obtain ⟨f,_,rel⟩ := clique_assignment test size hp
  refine ⟨e.symm.trans f,fun i => ?_⟩
  have hit : Fits H N (p (e.symm i)) (B (f (e.symm i))) :=
    fun q hq h => (rel _ _ hq).mp h
  exact ((eq _ _).mp hit).trans (congrArg A (e.apply_symm_apply i))

/-- Both least budgets exist for every irredundant nonempty list.
The tests include the zero word, whose value for all such lists is zero. -/
theorem least_budgets [Nonempty D] (data : ∀ w, Records A H w)
    (basis : ∀ i, ∃ p, high A i p) :
    ∃ R L : ℕ, IsLeast {n | Ready A H n} R ∧ IsLeast {n | Known A H n} L ∧
      R ≤ L ∧ L ≤ 2*R := by
  let R := sInf {n | Ready A H n}
  let L := sInf {n | Known A H n}
  have hr : Ready A H R := Nat.sInf_mem (s := {n | Ready A H n}) (eventual_ready data basis)
  have h2 := doubled_suffices data hr
  have hl : Known A H L := Nat.sInf_mem (s := {n | Known A H n}) ⟨2*R,h2⟩
  exact ⟨R,L,⟨hr,fun _ h => Nat.sInf_le h⟩,⟨hl,fun _ h => Nat.sInf_le h⟩,
    Nat.sInf_le (show L ∈ {n | Ready A H n} from rank_necessary data basis hl),
    Nat.sInf_le (show 2*R ∈ {n | Known A H n} from h2)⟩

end Graviterra.Budgets
end

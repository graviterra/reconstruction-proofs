module
public import TetraStereo.NoExtra

@[expose] public section
/-!
# Graviterra · Complete parity coverage at equality
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Criterion
open Finset
open Replication.FiniteBudget
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {N : ℕ} {w : I → J → ℕ} {q : J → ℕ}
set_option maxHeartbeats 900000

theorem parity_full {g : I → J → ℝ}
    (size : Fintype.card I + 2 = 2 ^ Fintype.card J)
    (legal : ∀ i, 0 < cost (w i) ∧ cost (w i) ≤ N) (top : N < cost q)
    (zero : ∀ i, total (g i) (w i) = 0)
    (cross : ∀ i j, i ≠ j → 0 < total (g i) (w j)) (wins : ∀ i, 0 < total (g i) q)
    (priv : ∀ i x, 0 < cost x → cost x ≤ N → total (g i) x = 0 →
      (∀ j, j ≠ i → 0 < total (g j) x) → cost (w i) ≤ cost x)
    (cheap : ∀ x, 0 < cost x → (∀ i, 0 < total (g i) x) → cost q ≤ cost x) :
    ∀ p : Finset J, ∃ x ∈ D w q, oddSet x = p := by
  let wc := fun i => (⟨w i,legal i⟩ : Word J N)
  have positive (i) (x : Word J N) : 0 < avg g i x ↔ 0 < total (g i) x.val :=
    div_pos_iff_of_pos_right (pos_cost x)
  have tight : ∀ i, Contact (avg g) (fun _ => 0) i (wc i) := by
    intro i
    exact ⟨by simp [avg,wc,zero], fun j ne => (positive j _).mpr (cross j i ne)⟩
  have block : ∀ x : Word J N, ¬ ∀ i, 0 < avg g i x := by
    intro x hx
    have bound := cheap _ x.property.1 (fun i => (positive i _).mp (hx i))
    exact top.not_ge (bound.trans x.property.2)
  have inj : Function.Injective (fun i => oddSet (w i)) := contact_inj block tight
  have nz (i) : oddSet (w i) ≠ ∅ := by
    intro e
    obtain ⟨z,lt,eq⟩ := halve (w:=wc i) (I:=I) e
    apply lt.not_ge
    apply priv i _ z.property.1 z.property.2
    · have h := (eq g i).trans (tight i).1
      exact (div_eq_zero_iff.mp h).resolve_right (pos_cost z).ne'
    intro j ne
    exact (positive j _).mp (((tight i).2 j ne).trans_eq (eq g j).symm)
  let u : Word J (cost q) := ⟨q,by omega,le_rfl⟩
  have qne : oddSet q ≠ ∅ := by
    intro e
    obtain ⟨z,lt,eq⟩ := halve (w:=u) (I:=I) e
    apply lt.not_ge
    refine cheap _ z.property.1 (fun i => ?_)
    exact (div_pos_iff_of_pos_right (pos_cost z)).mp
      ((div_pos (wins i) (pos_cost u)).trans_eq (eq g i).symm)
  have sepa (i) : oddSet (w i) ≠ oddSet q := by
    intro e
    let t : Word J (cost q) := ⟨w i,(legal i).1,(legal i).2.trans top.le⟩
    obtain ⟨z,eq⟩ := midpoint_exists (u:=u) (w:=t) e.symm
    have bound := cheap z.val z.property.1 (by
      intro j
      have m := double_total (g j) eq
      have y : 0 ≤ total (g j) (w i) := by
        by_cases ne : j = i
        · subst j; exact (zero i).ge
        exact (cross j i ne).le
      dsimp only [u,t] at m
      linarith [wins j])
    have c := double_cost eq
    dsimp only [u,t] at c
    have := legal i
    omega
  intro p
  by_contra bad
  have pn : p ≠ ∅ := by
    intro e
    exact bad ⟨0,Or.inl rfl,by simp [oddSet,e]⟩
  have pq : p ≠ oddSet q := fun e => bad ⟨q,Or.inr (Or.inl rfl),e.symm⟩
  have bound := count_disjoint (s:={p,oddSet q}) inj nz
    (by simp [Ne.symm pn,Ne.symm qne]) (by
      intro i
      have h : oddSet (w i) ≠ p := fun e => bad ⟨w i,Or.inr (Or.inr ⟨i,rfl⟩),e⟩
      simp [h,sepa i])
  rw [card_pair pq] at bound
  omega

end Graviterra.Criterion


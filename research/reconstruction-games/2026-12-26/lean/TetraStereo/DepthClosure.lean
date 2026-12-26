module
public import TetraStereo.DepthBounds
public import TetraStereo.ClosureDegree

@[expose] public section
/-!
# Graviterra • Polynomial order of the universal release budget

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Capped.Depth
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {C : Set V → Set V} {i : V} {A : Set V}

def Guaranteed (C : Set V → Set V) (i : V) (A : Set V) (l T : ℕ) :=
  ∀ (D : Type) [Fintype D] [Nonempty D] (s : V → D → ℝ),
    Admits C i A l s → Feasible A (benefit s i) (fun _ => 1) T

theorem exact (cl : Closed C) (i : V) (A : Set V) (l T : ℕ) :
    Guaranteed C i A l T ↔ Budget (wins C i A) (losses C i A) l T := by
  unfold Guaranteed
  rw [← robust_iff cl (Nat.cast_nonneg l)]
  have eq (a : A) (z : Poles C i) :
      rowGap (wins C i A) (losses C i A) l a z = pencil C i l a.val z := by
    simp only [rowGap,wins,losses,Set.mem_ofPred,pencil,coeff]
    split_ifs <;> simp_all
  constructor
  · rintro ⟨x,cost,ok⟩
    refine ⟨x,cost,fun a _ => ?_⟩
    simp_rw [eq]
    exact ok a.val a.property
  · rintro ⟨x,cost,ok⟩
    refine ⟨x,cost,fun a ha => ?_⟩
    have win := ok ⟨a,ha⟩ trivial
    simp_rw [eq] at win
    exact win

theorem release_profile (cl : Closed C) (i : V) (A : Set V) :
    (∀ l, ∃ T, Guaranteed C i A l T) ↔
    ∃ p, Profile (wins C i A) (losses C i A) univ p := by
  simp_rw [exact cl]
  exact (profile_iff (P := wins C i A) (N := losses C i A) (fun _ => Set.disjoint_left.mpr
    (fun _ h h' => h' (cl.ext _ (Or.inr h))))).symm

theorem degree (cl : Closed C) (ne : A.Nonempty) {p : List ℕ}
    (profile : Profile (wins C i A) (losses C i A) univ p) (l : ℕ) :
    (∀ T, Guaranteed C i A l T →
      (l+1)^(p.length-1) ≤ (Fintype.card A)^(p.length-1)*T) ∧
    Guaranteed C i A l ((Fintype.card A+1)^p.length*(l+1)^(p.length-1)) := by
  let _ : Nonempty A := Set.nonempty_coe_sort.mpr ne
  simp_rw [exact cl]
  exact exponent profile (fun _ => Set.disjoint_left.mpr
    (fun _ h h' => h' (cl.ext _ (Or.inr h)))) _

end Graviterra.Capped.Depth

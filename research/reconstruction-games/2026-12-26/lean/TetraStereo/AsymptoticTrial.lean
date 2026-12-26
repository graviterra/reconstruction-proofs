module
public import TetraStereo.AsymptoticOptima
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I] {T j : ℕ}

/-- A positive charged run already certifies the exact cut, including
infeasibility at the trial value. It needs no infinitesimal input. -/
theorem Run.cut (hr : 0 < r) (run : Run P N r Set.univ n) (hn : 0 < n)
    (t : ℝ) (ht : 0 ≤ t) : Positive P N t ↔ t < r := by
  constructor
  · rintro ⟨x,nn,win⟩
    by_contra! le
    have ok : OK P N r Set.univ x := ⟨nn,fun i _ =>
      (win i).le.trans (score_mono le nn i)⟩
    cases run with
    | stop => omega
    | next ne _ =>
      obtain ⟨i,hi⟩ := ne
      exact ((win i).trans_le (score_mono le nn i)).not_ge (hi.2 x ok)
  intro lt
  obtain ⟨_,_,up⟩ := run.upper hr
  let a := max t (r-1)
  have ta : t ≤ a := le_max_left _ _
  obtain ⟨x,win,_⟩ := up a (ht.trans ta) (max_lt lt (by linarith))
    (by unfold a;linarith [le_max_right t (r-1)])
  exact ⟨x,win.1,fun i => one_pos.trans_le
    ((win.2 i trivial).trans (score_mono ta win.1 i))⟩

def Trial (P N : J → Set I) (seq : ℕ → ℝ) (M j n T : ℕ) :=
  j ≤ M ∧ n ≤ M ∧ 0 < seq j ∧ 0 < n ∧ Run P N (seq j) Set.univ n ∧ Pass P N (seq j) n M T

/-- Dovetail over a supplied list containing every positive algebraic
number. At stage M there are only finitely many candidate indices, charge
counts and integer objective tests. Every large enough stage succeeds. -/
theorem trial_termination [Nonempty I] [Nonempty J] (hr : 0 < r)
    (dis : ∀ j, Disjoint (P j) (N j))
    (cut : ∀ t : ℝ, 0 ≤ t → (Positive P N t ↔ t < r))
    (seq : ℕ → ℝ) (cover : ∀ a, 0 < a → IsAlgebraic ℚ a → ∃ j, seq j = a) :
    ∀ᶠ M : ℕ in atTop, ∃ j n T, Trial P N seq M j n T := by
  obtain ⟨ha,h,c,run,hp,_,_,lead⟩ := finite_threshold hr dis (fun t ht => (cut t ht).mpr)
    (fun h => (lt_irrefl r) ((cut r hr.le).mp h))
  obtain ⟨j,e⟩ := cover _ hr ha
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop h,lead.halts] with M a b w
  obtain ⟨T,pr⟩ := w
  exact ⟨j,h,T,a,b,e.symm ▸ hr,hp,e.symm ▸ run,e.symm ▸ pr⟩

/-- Any passing trial gives the true threshold, both orders of error,
the optimum of an explicit finite LP family and the optimum in ONE (6). -/
theorem Trial.sound [Nonempty I] [Nonempty J] (hr : 0 < r)
    (dis : ∀ j, Disjoint (P j) (N j))
    (cut : ∀ t : ℝ, 0 ≤ t → (Positive P N t ↔ t < r))
    {seq : ℕ → ℝ} (pass : Trial P N seq M j n T) :
    seq j = r ∧ IsAlgebraic ℚ r ∧ ∃ c,
      Leading P N r n c ∧
      Poly.Test (Poly.plane ℚ⟮r⟯) (Program P N r M n Set.univ) ∧
      IsLeast {a : ℝ | Program P N r M n Set.univ (0,fun _ => a)} c ∧
      IsLeast {a | ∃ y, Variational P N r n Set.univ y ∧ (∑ j, y j) = a} c := by
  obtain ⟨_,_,hp,hn,run,p⟩ := pass
  have eq : seq j = r := by
    rcases lt_trichotomy (seq j) r with h|h|h
    · exact ((lt_irrefl _) ((run.cut hp hn _ hp.le).mp ((cut _ hp.le).mpr h))).elim
    · exact h
    exact ((lt_irrefl _) ((cut _ hr.le).mp ((run.cut hp hn _ hr.le).mpr h))).elim
  rw [eq] at run p
  have ha := (critical_degree dis (fun t ht => (cut t ht).mpr) hr
    (fun h => (lt_irrefl r) ((cut r hr.le).mp h))).1
  obtain ⟨c,h⟩ := run.leading hr ha hn
  exact ⟨eq,ha,c,h,program_test P N ha M n _,p.exact hr ha h,h.variational hr ha⟩


end Graviterra.Capped.Peel

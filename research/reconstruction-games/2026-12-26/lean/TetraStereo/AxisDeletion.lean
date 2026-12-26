module
public import TetraStereo.AxisBounds
/-! Graviterra · Spectral packing for the price of isolation. -/
@[expose] public noncomputable section
open Matrix Finset
open scoped Classical
namespace Graviterra.Isolation.Axis
variable {d k R H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}
variable {A D : Mat k d} {U : Mat k k}


def normrow (g : Gaps d k) (x : Word d) (a : Idx k) (i : Fin d) :=
  (g a (some i):ℝ) / score (g a) x

def deleted (g : Gaps d k) (x : Word d) (e : Equiv.Perm (Idx k)) : Mat k d :=
  Matrix.of fun i => normrow g x (e (some i))

theorem isolates_test (h : isolates g x B) (hr : 0 < R)
    (hb : (R:ℤ)*(size x + d) ≤ B) {u v : Cube d R} (hne : u ≠ v) :
    ∃ a, ∑ j, normrow g x a j * ((digit u j:ℝ)-digit v j) ≤ -(R:ℝ) := by
  have no := mt (h.test _ (pert_valid h u v hr hb)).mp (pert_off h hne)
  unfold win at no
  push Not at no
  obtain ⟨a,ha⟩ := no
  rw [pert_score] at ha
  have hp : (0:ℝ) < score (g a) x := by exact_mod_cast (show 0 < score (g a) x from h.center a)
  refine ⟨a,?_⟩
  simp only [normrow,div_mul_eq_mul_div,← sum_div,mul_sub,sum_sub_distrib]
  rw [←sub_div,div_le_iff₀ hp]
  have e : form (g a) u - form (g a) v ≤ -(R:ℤ)*score (g a) x := by linarith
  unfold form at e
  exact_mod_cast e

theorem delete_any (h : isolates g x B) (hr : 0 < R)
    (hb : (R:ℤ)*(size x + d) ≤ B) (e : Equiv.Perm (Idx k)) :
    Spaced (deleted g x e) R := by
  intro u v hne
  let z (a : Idx k) := ∑ j, normrow g x (e a) j * ((digit u j:ℝ)-digit v j)
  have eq (i : Fin k) : entry (deleted g x e) u i - entry (deleted g x e) v i =
      z (some i) := by simp only [entry,deleted,Matrix.of_apply,z,mul_sub,sum_sub_distrib]
  obtain ⟨a,ha⟩ := isolates_test h hr hb hne
  obtain ⟨b,hb'⟩ := isolates_test h hr hb hne.symm
  obtain ⟨j,rfl⟩ := e.surjective a
  obtain ⟨l,rfl⟩ := e.surjective b
  have he : (R:ℝ) ≤ z l := by
    simp only [z,mul_sub,sum_sub_distrib] at hb' ⊢
    linarith
  change z j ≤ _ at ha
  cases j with
  | some j =>
    refine ⟨j,?_⟩
    rw [eq]
    exact le_trans (by linarith : (R:ℝ) ≤ -z (some j)) (neg_le_abs _)
  | none =>
    cases l with
    | none => linarith [show (0:ℝ) < R by positivity]
    | some l => exact ⟨l,by rw [eq];exact he.trans (le_abs_self _)⟩

theorem scaled (h : isolates g x B) (hg : bounded g H) (e : Equiv.Perm (Idx k)) (i j) :
    |deleted g x e i j| ≤ (H:ℝ)/score (g (e (some i))) x ∧
    |deleted g x e i j| ≤ (H:ℝ) := by
  let a := e (some i)
  have hp : (1:ℝ) ≤ score (g a) x := by exact_mod_cast h.center a
  change |(g a (some j):ℝ) / score (g a) x| ≤ _ ∧ _
  have aux : |deleted g x e i j| ≤ (H:ℝ)/score (g a) x := by
    simp only [deleted,Matrix.of_apply,normrow,a,abs_div]
    change |(g a (some j):ℝ)| / |(score (g a) x:ℝ)| ≤ (H:ℝ)/score (g a) x
    rw [abs_of_pos (by linarith : (0:ℝ) < score (g a) x)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hg a (some j)) (by linarith)
  exact ⟨aux,aux.trans (div_le_self (by positivity) hp)⟩

theorem spectral_packing (h : isolates g x B) (hr : 0 < R)
    (hb : (R:ℤ)*(size x + d) ≤ B) (hg : bounded g H) (hp : 0 < H) (hd : 0 < d)
    (e : Equiv.Perm (Idx k)) (i : Fin k) :
    ((R:ℝ)+1)^d ≤ (2*(k:ℝ)*d+1)^k * ∏ j, (1+singular (deleted g x e) j) ∧
    ∏ j, (1+singular (deleted g x e) j) ≤ (1+singular (deleted g x e) i) *
      (((d:ℝ)*k+1)*H)^(k-1) :=
  ⟨(delete_any h hr hb e).normalize hr,
   refinement hd (by exact_mod_cast (show 1 ≤ H from hp)) (fun j l => (scaled h hg e j l).2) i⟩

end Graviterra.Isolation.Axis

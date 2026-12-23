module
public import TetraStereo.Gaussian.AbstractRate

/-!
# Graviterra · Paths in an arbitrary observed quotient
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

All adjacent entries of an allowed path belong to the quotient relation.
The marked paths include a copy of every successful input.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {S : System W} {X : W →+ W} {J : Type}

def pos {k : ℕ} (i : Fin k) : J → J × Fin k := fun j => (j,i)
def sample {k : ℕ} (W : Type) [AddCommGroup W] (i : Fin k) :
    (J × Fin k → W) →+ (J → W) := select W (pos i)
def edge {n : ℕ} (i : Fin (n+1)) : Bool × J → J × Fin (n+2) :=
  duo (pos i.castSucc) (pos i.succ)

lemma edge_duo {n : ℕ} (v : J × Fin (n+2) → W) (i : Fin (n+1)) :
    select W (edge i) v = duo (sample W i.castSucc v) (sample W i.succ v) := by
  funext ⟨b,j⟩
  cases b <;> rfl

namespace Probe
variable (q : Probe S) (n : ℕ)

def paths := allOf fun i : Fin (n+1) => q.R.comap (select W (edge i))

lemma old_paths : (S.D _).old (q.paths n) :=
  closed_all _ (S.D _).top (S.D _).meet _ fun _ => (S.coord _).pull q.r

lemma adj {v : q.J × Fin (n+2) → W} (hv : v ∈ q.paths n) (i : Fin (n+1)) :
    duo (sample W i.castSucc v) (sample W i.succ v) ∈ q.R := by
  rw [← edge_duo]
  exact hv i

def route (X : W →+ W) (x : q.J → W) : q.J × Fin (n+2) → W :=
  fun z => X^[z.2.val] (x z.1)

lemma route_step (t : Mark S X) (x : q.J → W) (h : x ∈ q.correct X) (k : ℕ) :
    duo (fun j => X^[k] (x j)) (fun j => X^[k+1] (x j)) ∈ q.R := by
  induction k with
  | zero => exact (q.correct_iff _).mp h
  | succ k ih =>
    have m := t.preserve q.r _ ih
    have eq : diag X _ (duo (fun j => X^[k] (x j)) (fun j => X^[k+1] (x j))) =
        duo (fun j => X^[k+1] (x j)) (fun j => X^[k+2] (x j)) := by
      funext ⟨a,j⟩
      cases a
      · exact (Function.iterate_succ_apply' X k (x j)).symm
      exact (Function.iterate_succ_apply' X (k+1) (x j)).symm
    rwa [eq] at m

lemma route_path (t : Mark S X) (x : q.J → W) (h : x ∈ q.correct X) :
    q.route n X x ∈ q.paths n ⊓ parallel q.J (track X n) := by
  constructor
  · intro i
    change select W (edge i) (q.route n X x) ∈ q.R
    rw [edge_duo]
    exact q.route_step t x h i.val
  intro j
  change path X n (x j) ∈ (track X n : Set (Word W n))
  rw [tracks]
  exact ⟨_,rfl⟩

lemma hit_rank (t : Mark S X) :
    (S.R q.J).r (q.correct X) ≤ (S.R _).r (q.paths n ⊓ parallel q.J (track X n)) := by
  let P := q.paths n ⊓ parallel q.J (track X n)
  let f := pos (J := q.J) (0 : Fin (n+2))
  have p : (S.R _).good P := (S.R _).meet ((S.D _).named (q.old_paths n))
    (S.parallel_rank q.J (t.named n)).1
  have h : q.correct X ≤ P.map (select W f) :=
    fun x hx => ⟨_,q.route_path n t x hx,rfl⟩
  apply ((S.R _).mono (q.good t) ((S.coord f).image p) h).trans
  have a := (S.coord f).nullity p
  have k := (S.R _).mono (S.R _).base ((S.R _).meet p (S.coord f).kernel) bot_le
  rw [(S.R _).zero] at k
  exact (le_add_of_nonneg_right k).trans a.ge

lemma accepted (t : Mark S X) :
    q.wins X + (S.R q.J).r q.Z ≤
    (t.width n q.J).hits (t.columns.L n).T (rows (q.paths n)) := by
  unfold wins
  rw [sub_add_cancel]
  change _ ≤ (S.R _).r (flat (rows (q.paths n ⊓ parallel q.J (track X n))))
  rw [flat_rows]
  exact q.hit_rank n t

end Probe
end Graviterra.General.Reach
end

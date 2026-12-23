module
public import TetraStereo.Gaussian.AbstractDefect

/-!
# Graviterra · Fractional gain on actual projected successful inputs
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The success and prefix ranks in the theorem are ranks of images.
On trajectories the first coordinate is injective. Rank-nullity then
translates the gain into the two intersection terms used in optimization.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {S : System W} {X : W →+ W} {J : Type} {n : ℕ}

def accepted (X : W →+ W) (n : ℕ) (P : AddSubgroup (J × Fin (n+2) → W)) :=
  (P ⊓ parallel J (track X n)).map (sample W (0 : Fin (n+2)))

lemma accepted_iff (X : W →+ W) (n : ℕ) (P : AddSubgroup (J × Fin (n+2) → W)) (x : J → W) :
    x ∈ accepted X n P ↔ (fun p => X^[p.2.val] (x p.1)) ∈ P := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    have e : (fun p : J × Fin (n+2) => X^[p.2.val] (sample W (0 : Fin (n+2)) v p.1)) = v := by
      funext ⟨j,i⟩
      have h : slice W j v ∈ (track X n : Set (Word W n)) := hv.2 j
      rw [tracks] at h
      obtain ⟨a,ha⟩ := h
      change X^[i.val] (slice W j v 0) = slice W j v i
      rw [← ha]
      rfl
    exact e.symm ▸ hv.1
  intro hx
  refine ⟨_,⟨hx,?_⟩,rfl⟩
  intro j
  change path X n (x j) ∈ (track X n : Set (Word W n))
  rw [tracks]
  exact ⟨_,rfl⟩

variable [Fintype J]

def value (S : System W) (X : W →+ W) (n : ℕ) (x : ℝ)
    (P : AddSubgroup (J × Fin (n+2) → W)) :=
  let t := x - ((n:ℝ)+1)
  x * (S.R J).r (accepted X n P) -
    ((1-t) * (S.R _).r (P.map (select W (shorten n))) + t * (S.R _).r P)

lemma Mark.trajectory_rank (t : Mark S X) {P : AddSubgroup (J × Fin (n+2) → W)}
    (p : (S.D _).old P) :
    (S.R J).r (accepted X n P) = (S.R _).r (P ⊓ parallel J (track X n)) := by
  have g := (S.R _).meet ((S.D _).named p) (S.parallel_rank J (t.named n)).1
  symm
  apply (S.coord (pos 0)).toLinear.injective g
  intro v hv w hw e
  funext ⟨j,i⟩
  have a : slice W j v ∈ (track X n : Set (Word W n)) := hv.2 j
  have b : slice W j w ∈ (track X n : Set (Word W n)) := hw.2 j
  rw [tracks] at a b
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  have eq : x = y := (congrFun hx 0).trans ((congrFun e j).trans (congrFun hy 0).symm)
  exact congrFun (hx.symm.trans (eq.symm ▸ hy)) i

omit [Fintype J] in
lemma kernel_box (n : ℕ) :
    parallel J (front W n).ker = (select W (shorten n (J := J))).ker := by
  ext v
  constructor
  · intro h
    change select W (shorten n) v = 0
    funext ⟨j,i⟩
    exact congrFun (show front W n (slice W j v) = 0 from h j) i
  intro h j
  change front W n (slice W j v) = 0
  funext i
  exact congrFun (show select W (shorten n) v = 0 from h) (j,i)

lemma Mark.value_eq (t : Mark S X) (x : ℝ) {P : AddSubgroup (J × Fin (n+2) → W)}
    (p : (S.D _).old P) : value S X n x P = (t.width n J).gain n x (rows P) := by
  have a := (S.coord (shorten n)).nullity ((S.D _).named p)
  change _ = x * (S.R _).r (flat (rows (P ⊓ parallel J (track X n)))) +
    ((n:ℝ)+1+1-x) * (S.R _).r (flat (rows (P ⊓ parallel J (front W n).ker))) -
    (S.R _).r (flat (rows P))
  unfold value
  rw [flat_rows,flat_rows,flat_rows,kernel_box,t.trajectory_rank p,a]
  ring

theorem Mark.width_max (t : Mark S X) (n : ℕ) (x : ℝ)
    (hl : (n:ℝ)+1 ≤ x) (hr : x ≤ (n:ℝ)+2) (J : Type) [Fintype J] :
    IsGreatest {y : ℝ | ∃ P, (S.D (J × Fin (n+2))).old P ∧ value S X n x P = y}
      (Fintype.card J * optimum t.columns x) := by
  obtain ⟨⟨V,⟨P,p,rfl⟩,e⟩,upper⟩ := t.columns.optimal_width n x hl hr J (t.width n J)
  refine ⟨⟨P,p,(t.value_eq x p).trans e⟩,?_⟩
  rintro _ ⟨Q,q,rfl⟩
  exact upper ⟨rows Q,⟨_,q,rfl⟩,(t.value_eq x q).symm⟩

end Graviterra.General.Reach
end

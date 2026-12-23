module
public import TetraStereo.Gaussian.AbstractQuotient

/-!
# Graviterra · The genuine operational rate
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The infimum ranges over all observed quotient relations of arbitrary
finite width. A reference of rate zero agrees only on its zero class.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {S : System W} {X U : W →+ W}

namespace Probe
variable (q : Probe S)

def inputs := q.R.map q.B
def correct (X : W →+ W) := (success q.R q.B q.A (diag X _)).map q.B
def budget := (S.R _).r q.inputs - (S.R _).r q.Z
def wins (X : W →+ W) := (S.R _).r (q.correct X) - (S.R _).r q.Z

lemma inputs_iff (x : q.J → W) : x ∈ q.inputs ↔ ∃ y, duo x y ∈ q.R := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,(paired w).symm ▸ hw⟩
  rintro ⟨y,h⟩
  exact ⟨_,h,rfl⟩

lemma correct_iff (x : q.J → W) : x ∈ q.correct X ↔ duo x (diag X _ x) ∈ q.R := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    have t : q.A w = diag X _ (q.B w) := sub_eq_zero.mp hw.2
    rw [← t, show duo (q.B w) (q.A w) = w from paired w]
    exact hw.1
  intro h
  exact ⟨_,⟨h,sub_eq_zero.mpr rfl⟩,rfl⟩

lemma good (t : Mark S X) : (S.R _).good (q.correct X) :=
  (S.coord (Prod.mk false)).image ((S.R _).meet ((S.D _).named q.r)
    (t.linear (Prod.mk false) (Prod.mk true)).kernel)

lemma inside (t : Mark S X) : q.Z ≤ q.correct X :=
  fun x h => (q.correct_iff x).mpr (q.square ((both _ _).mpr ⟨h,t.preserve q.z x h⟩))

lemma bounds (t : Mark S X) : 0 ≤ q.wins X ∧ q.wins X ≤ q.budget :=
  ⟨sub_nonneg.mpr ((S.R _).mono ((S.D _).named q.z) (q.good t) (q.inside t)),
   sub_le_sub ((S.R _).mono (q.good t) ((S.coord (Prod.mk false)).image ((S.D _).named q.r))
    (AddSubgroup.map_mono inf_le_left)) le_rfl⟩

end Probe

def admissible (S : System W) (X : W →+ W) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ q : Probe S, q.wins X ≤ c * q.budget}

def prediction (S : System W) (X : W →+ W) := sInf (admissible S X)

lemma Mark.best (t : Mark S X) :
    IsLeast (admissible S X) (prediction S X) ∧ prediction S X ≤ 1 := by
  have b : BddBelow (admissible S X) := ⟨0,fun _ h => h.1⟩
  have a : 1 ∈ admissible S X :=
    ⟨zero_le_one,fun q => by rw [one_mul]; exact (q.bounds t).2⟩
  have n := Set.nonempty_of_mem a
  have h : 0 ≤ prediction S X := le_csInf n fun _ e => e.1
  refine ⟨⟨⟨h,?_⟩,fun _ e => csInf_le b e⟩,csInf_le b a⟩
  intro q
  rcases ((q.bounds t).1.trans (q.bounds t).2).eq_or_lt with e|e
  · simpa only [← e,mul_zero] using (q.bounds t).2
  apply (div_le_iff₀ e).mp
  exact le_csInf n fun _ k => (div_le_iff₀ e).mpr (k.2 q)

lemma Mark.avoids (t : Mark S U) (e : prediction S U = 0) (q : Probe S)
    (x : q.J → W) (a : duo x (diag U _ x) ∈ q.R) : x ∈ q.Z := by
  have b := t.best.1.1.2 q
  rw [e,zero_mul] at b
  have k := (S.R _).identify ((S.D _).named q.z) (q.good t) (q.inside t) (sub_nonpos.mp b)
  exact k.ge ((q.correct_iff x).mpr a)

namespace Run
variable (t : Mark S X) (u : Mark S U) (e : prediction S U = 0)
  (d : Run S)

def experiment (t : Mark S X) (u : Mark S U) (e : prediction S U = 0) (d : Run S) :
    Experiment where
  E := d.I → W
  V := d.J → W
  M := S.R _
  N := S.R _
  P := d.P
  B := d.B
  A := d.A
  Z := d.Z
  p := (S.D _).named d.p
  b := (S.coord _).toLinear
  a := (S.coord _).toLinear
  l := d.lim
  T := diag X _
  U := diag U _
  linear := by rintro _ (rfl|rfl); exact t.linear _ _; exact u.linear _ _
  preserves := by
    have h := stages d.p (S.coord d.b) (S.coord d.a)
    rintro _ (rfl|rfl) n
    · exact t.preserve (h n)
    exact u.preserve (h n)
  keep := by rintro _ (rfl|rfl); exact t.preserve d.z; exact u.preserve d.z
  avoids := fun x h => u.avoids e d.probe x ((d.iff_test _ _).mpr h)

lemma domain_eq : d.probe.inputs = d.P.map d.B ⊔ d.Z := by
  ext x
  rw [Probe.inputs_iff]
  refine Iff.trans ?_ (domain d.P d.B d.A d.Z x)
  exact exists_congr fun y => d.iff_test x y

lemma hit_eq (t : Mark S X) :
    d.probe.correct X = (success d.P d.B d.A (diag X _)).map d.B ⊔ d.Z := by
  ext x
  rw [Probe.correct_iff]
  have a := d.lim.quotient ((S.D _).named d.p) (S.coord d.b).toLinear (S.coord d.a).toLinear
  exact (d.iff_test _ _).trans
    ((a.2.2.2 (diag X _) (t.linear _ _) (fun n => t.preserve (stages d.p (S.coord _)
      (S.coord _) n)) (t.preserve d.z)).1 x)

lemma cost_eq (t : Mark S X) (u : Mark S U) (e : prediction S U = 0) :
    d.probe.budget = (experiment t u e d).budget := by
  unfold Probe.budget
  rw [d.domain_eq]
  rfl

lemma wins_eq (t : Mark S X) (u : Mark S U) (e : prediction S U = 0) :
    d.probe.wins X = (experiment t u e d).wins := by
  unfold Probe.wins
  rw [d.hit_eq t]
  rfl

end Run

theorem same_rate (t : Mark S X) (u : Mark S U) (e : prediction S U = 0) :
    prediction S X = rate (Run.experiment t u e) := by
  apply congrArg sInf
  ext c
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,fun d => ?_⟩
    rw [← d.cost_eq t u e,← d.wins_eq t u e]
    exact b d.probe
  rintro ⟨a,b⟩
  refine ⟨a,fun q => ?_⟩
  have k := b q.run
  rw [← q.run.cost_eq t u e,← q.run.wins_eq t u e] at k
  have eq : q.run.probe = q := by
    unfold Run.probe
    simp only [q.saturated]
    rfl
  rwa [eq] at k

#print axioms same_rate
end Graviterra.General.Reach
end

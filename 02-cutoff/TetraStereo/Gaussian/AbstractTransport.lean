module
public import TetraStereo.Gaussian.AbstractPrefix

/-!
# Graviterra · The operational threshold and all projected scores
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Every finite experiment and every restriction to a readout kernel
produces a ranked reachable relation. Neither the path estimate nor the
comparison between reference and target trajectories is an axiom here.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {S : System W} {X U : W →+ W}

def Run.make {I J : Type} [Fintype I] [Fintype J] {P : AddSubgroup (I → W)}
    (p : (S.D I).old P) (b a : J → I) : Run S :=
  let h := reached p (S.coord b) (S.coord a)
  { I := I, J := J, P := P, p := p, b := b, a := a, Z := h.choose,
    z := h.choose_spec.1, lim := h.choose_spec.2.1 }

theorem path_lift (t : Mark S X) (u : Mark S U) (e : prediction S U = 0) :
    Paths t.columns (Run.experiment t u e) Run.width := by
  constructor
  intro d n
  let q := d.probe
  refine ⟨q.J,q.finite,t.width n q.J,rows (q.paths n),q.cost n,rfl,⟨_,q.old_paths n,rfl⟩,
    ?_,?_,fun _ h => q.extended n h,q.previous_cost n t,q.final_cost n t⟩
  · rw [← d.wins_eq t u e]
    exact q.accepted n t
  have a := d.probe.start n
  rw [d.domain_eq] at a
  exact a

def unary_lift (t : Mark S X) (u : Mark S U) (e : prediction S U = 0) :
    Unary t.columns (Run.experiment t u e) where
  u n p := (u.columns.L n).hits p
  start p := le_sub_iff_add_le.mpr ((u.columns.L 0).budget p)
  trim := u.columns.trim
  coordinates n p := by
    let d := Run.make (S := S) p.property Fin.castSucc Fin.succ
    have v := (S.D _).meet d.p ((S.coord d.b).pull d.z)
    exact ⟨d,⟨_,v⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Mark.onset (t : Mark S X) (u : Mark S U) (e : prediction S U = 0) (x : ℝ) :
    optimum t.columns x = 0 ↔ x * prediction S X ≤ 1 := by
  rw [same_rate t u e]
  exact cutoff (path_lift t u e) (unary_lift t u e) x

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : AddSubgroup (I → W)}

def record (S : System W) (P : AddSubgroup (I → W)) (b a : J → I) (l : K → I) (X : W →+ W) :=
  (S.R _).r ((success P (select W b) (select W a) (diag X _)).map (select W l))

theorem Mark.score (t : Mark S X) (u : Mark S U) (e : prediction S U = 0)
    (p : (S.D I).old P) (b a : J → I) (l : K → I) (x : ℝ) (hx : 1 ≤ x) :
    x * |record S P b a l X - record S P b a l U| ≤
      (S.R J).r (P.map (select W b)) + Fintype.card J * optimum t.columns x := by
  let i := Run.make p b a
  let j := Run.make ((S.D I).meet p (S.coord l).ker_old) b a
  let R : Readout (Run.experiment t u e) Run.width i j :=
    { D := K → W, O := S.R K, L := select W l, linear := (S.coord l).toLinear
      size := rfl, restricted := rfl, mark := rfl, reference := rfl }
  exact estimate (path_lift t u e) R hx

#print axioms Mark.onset
#print axioms Mark.score
end Graviterra.General.Reach
end

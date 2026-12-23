module
public import TetraStereo.Gaussian.AbstractExpense

/-!
# Graviterra · Terminal expense of the initial readout
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A final-entry fibre injects into the preceding final-entry fibre by
deleting the first coordinate. For an initial readout the marginal
upper and lower bounds coincide at the prescribed word length.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach.Signal
variable {W : Type} [AddCommGroup W] {S : System W} {K : Type}
  {U : W →+ W} {n : ℕ} {P : AddSubgroup (K × Fin (n+2) → W)}

def initial (n : ℕ) (P : AddSubgroup (K × Fin (n+2) → W)) : Family W K :=
  response P (shorten n) (shift n) (pos (Fin.castSucc (0 : Fin (n+1))))

lemma starts (P : AddSubgroup (K × Fin (n+2) → W)) (T : W →+ W) :
    initial n P T = accepted T n P := by
  unfold initial response
  rw [on_path]
  rfl

variable [Fintype K]

lemma present (p : (S.D _).old P) : Presents S (initial n P) :=
  ⟨_,_,inferInstance,inferInstance,P,shorten n,shift n,pos 0,p,rfl⟩

lemma contained (p : (S.D _).old P) : hull S (initial n P) (n+1) ≤ P := by
  apply least_hull p
  intro T _ y h
  rw [starts] at h
  exact (accepted_iff _ _ _ _).mp h

lemma decreasing (c : Decreasing S) (F : Family W K) : Antitone (added S F) := by
  apply antitone_nat_of_succ_le
  intro j
  let B := select W (shorten (j+1) (J := K))
  let A := select W (shift (j+1) (K := K))
  let Q := hull S F (j+2) ⊓ B.ker
  let R := hull S F (j+1) ⊓ (select W (shorten j)).ker
  have q : (S.D _).old Q := (S.D _).meet (named c F _) (S.coord _).ker_old
  have r : (S.D _).old R := (S.D _).meet (named c F _) (S.coord _).ker_old
  have inj : Set.InjOn A (Q : Set (K × Fin (j+3) → W)) := by
    intro v hv w hw e
    funext ⟨k,i⟩
    refine Fin.cases ?_ (fun l => congrFun e (k,l)) i
    have t : B v = B w := (show B v = 0 from hv.2).trans (show B w = 0 from hw.2).symm
    exact congrFun t (k,0)
  have sub : Q.map A ≤ R := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨suffix c F (j+1) ⟨_,hv.1,rfl⟩,?_⟩
    change select W (shorten j) (A v) = 0
    funext ⟨k,i⟩
    exact congrFun (show B v = 0 from hv.2) (k,i.succ)
  have a := (S.coord (shift (j+1) (K := K))).toLinear
  exact (a.injective ((S.D _).named q) inj).le.trans
    ((S.R _).mono (a.image ((S.D _).named q)) ((S.D _).named r) sub)

lemma increments_decrease (c : Decreasing S) (F : Family W K) :
    Antitone (fun n => size S F (n+1) - size S F n) := by
  have e : (fun n => size S F (n+1) - size S F n) = added S F := by
    funext n
    rw [split c F n,add_sub_cancel_left]
  rw [e]
  exact decreasing c F

lemma terminal (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (p : (S.D _).old P) : added S (initial n P) n = score S (initial n P) U := by
  have g := observed_score u (present p)
  refine le_antisymm ((marginal_upper c u _ _).trans ?_) (marginal_lower c u e g n)
  have h := (S.R _).meet ((S.D _).named (named c (initial n P) (n+1)))
    (S.parallel_rank K (u.named n)).1
  apply (S.R _).mono ((S.coord (pos 0)).image h) g
  rw [starts]
  exact AddSubgroup.map_mono (inf_le_inf (contained p) le_rfl)

lemma after (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (p : (S.D _).old P) (j : ℕ) (h : n ≤ j) :
    size S (initial n P) j - ((j:ℝ)+1) * score S (initial n P) U =
    size S (initial n P) n - ((n:ℝ)+1) * score S (initial n P) U := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have a := (decreasing c (initial n P) hj).trans (terminal c u e p).le
    have b := marginal_lower c u e (observed_score u (present p)) j
    rw [split c _ j,Nat.cast_succ,le_antisymm a b]
    linarith only [ih]

lemma exact_cost (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (p : (S.D _).old P) :
    cost S U (initial n P) =
      size S (initial n P) n - ((n:ℝ)+1) * score S (initial n P) U := by
  refine le_antisymm (ciSup_le ?_) (spending c u e (present p) n)
  intro j
  rcases le_total j n with h|h
  · exact increasing c u e (present p) h
  exact (after c u e p j h).le

#print axioms exact_cost
end Graviterra.General.Reach.Signal
end

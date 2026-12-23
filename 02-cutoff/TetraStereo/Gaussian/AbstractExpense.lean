module
public import TetraStereo.Gaussian.AbstractWitness

/-!
# Graviterra · Intrinsic expense of a projected experiment
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Histories of invisible witnesses are invisible histories. Their
mandatory reference rank cancels the repeated hidden cost, leaving
the projected score and only a single input charge.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach.Signal
open Filter Topology
variable {W : Type} [AddCommGroup W] {S : System W} {I J K : Type}
  [Fintype I] [Fintype J] [Fintype K] {P : AddSubgroup (I → W)} {X U : W →+ W}
  {F : Family W K}

lemma projection (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (p : (S.D I).old P) (b a : J → I) (l : K → I) (n : ℕ) :
    size S (response P b a l) n - ((n:ℝ)+1)*score S (response P b a l) U ≤
      (S.R _).r (P.map (select W b)) := by
  let R := witness P b a
  let Z : Family W I := fun T => R T ⊓ (select W l).ker
  let L := select W (readAt l n)
  have h := (S.D _).named (named c R n)
  have g := good_witness u p b a
  have z : (S.R _).good (Z U) := (S.R _).meet g (S.coord l).kernel
  have sub : hull S Z n ≤ hull S R n ⊓ L.ker := by
    apply least_hull ((S.D _).meet (named c R n) (S.coord _).ker_old)
    intro T t y hy
    refine ⟨generates R t hy.1 n,?_⟩
    change L (trail T y n) = 0
    funext ⟨k,i⟩
    exact (congrArg (T^[i.val]) (congrFun (show select W l y = 0 from hy.2) k)).trans
      (Function.iterate_fixed T.map_zero i.val)
  have q : size S Z n ≤ (S.R _).r (hull S R n ⊓ L.ker) :=
    (S.R _).mono ((S.D _).named (named c _ _)) ((S.R _).meet h (S.coord _).kernel) sub
  have v : score S R U = score S (response P b a l) U + score S Z U := (S.coord l).nullity g
  have m := (S.coord (readAt l n)).nullity h
  rw [readout c P b a l n] at m
  change size S R n = size S (response P b a l) n + (S.R _).r (hull S R n ⊓ L.ker) at m
  have w : size S R n ≤ _ := total c u p b a n
  rw [v,m] at w
  linarith only [w,q,lower c u e z n]

lemma bounds (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (p : (S.D I).old P) (b a : J → I) (l : K → I) :
    0 ≤ cost S U (response P b a l) ∧
    cost S U (response P b a l) ≤ (S.R _).r (P.map (select W b)) := by
  have f := projection c u e p b a l
  refine ⟨?_,ciSup_le f⟩
  exact (sub_nonneg.mpr (lower c u e (good_response u p b a l) 0)).trans
    (le_ciSup (f := fun n => size S (response P b a l) n -
      ((n:ℝ)+1)*score S (response P b a l) U) ⟨_,by rintro _ ⟨n,rfl⟩; exact f n⟩ 0)

lemma spending (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (f : Presents S F) (n : ℕ) : size S F n - ((n:ℝ)+1)*score S F U ≤ cost S U F := by
  obtain ⟨I,J,_,_,P,b,a,l,p,rfl⟩ := f
  apply le_ciSup (f := fun n => size S (response P b a l) n -
      ((n:ℝ)+1)*score S (response P b a l) U) _ n
  exact ⟨_,by rintro _ ⟨i,rfl⟩; exact projection c u e p b a l i⟩

lemma observed_score (t : Mark S X) (f : Presents S F) : (S.R _).good (F X) := by
  obtain ⟨I,J,_,_,P,b,a,l,p,rfl⟩ := f
  exact good_response t p b a l

lemma increasing (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (f : Presents S F) :
    Monotone (fun n : ℕ => size S F n - ((n:ℝ)+1)*score S F U) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [Nat.cast_succ,split c F n]
  linarith only [marginal_lower c u e (observed_score u f) n]

lemma convergence (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (f : Presents S F) : Tendsto
    (fun n : ℕ => size S F n - ((n:ℝ)+1)*score S F U) atTop (𝓝 (cost S U F)) := by
  apply tendsto_atTop_ciSup (increasing c u e f)
  exact ⟨_,by rintro _ ⟨n,rfl⟩; exact spending c u e f n⟩

lemma increments_limit (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (f : Presents S F) :
    Tendsto (fun n => size S F (n+1) - size S F n) atTop (𝓝 (score S F U)) := by
  have h := convergence c u e f
  have a := ((h.comp (tendsto_add_atTop_nat 1)).sub h).add (tendsto_const_nhds (x := score S F U))
  rw [sub_self,zero_add] at a
  refine a.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,Nat.cast_succ]
  ring

#print axioms bounds
#print axioms increments_limit
end Graviterra.General.Reach.Signal
end

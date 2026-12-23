module
public import TetraStereo.Gaussian.AbstractTerminal

/-!
# Graviterra · Optimal intrinsic readout in arbitrary rank diagrams
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The hull's successful inputs contain the recorded target values.
Conversely, the first entry of a maximizing trajectory test has the
exact intrinsic cost needed to reach the same maximum.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach.Signal
variable {W : Type} [AddCommGroup W] {S : System W} {K : Type} [Fintype K]
  {X U : W →+ W} {n : ℕ} {x : ℝ} {P : AddSubgroup (K × Fin (n+2) → W)}
  {F : Family W K}

lemma upper (c : Decreasing S) (t : Mark S X) (u : Mark S U) (e : prediction S U = 0)
    (f : Presents S F) (hx : 1 ≤ x) :
    net S U X F x ≤ Fintype.card K * optimum t.columns x := by
  obtain ⟨n,hl,hr⟩ := Ladder.length hx
  have h := (t.width_max n x hl hr K).2 ⟨_,named c F (n+1),rfl⟩
  apply le_trans _ h
  have a := spending c u e f n
  have b := spending c u e f (n+1)
  rw [Nat.cast_succ] at b
  have ca := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - (x - ((n:ℝ)+1)) by linarith)
  have cb := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hl)
  have gain := mul_le_mul_of_nonneg_left (acceptance c t (observed_score t f) n)
    (zero_le_one.trans hx)
  unfold net value
  rw [prefix_eq c F n]
  change _ ≤ x * _ - ((1 - (x - ((n:ℝ)+1))) * size S F n + (x - ((n:ℝ)+1)) * size S F (n+1))
  linarith only [ca,cb,gain]

lemma dominates (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (p : (S.D _).old P) (hl : (n:ℝ)+1 ≤ x) (hr : x ≤ (n:ℝ)+2) :
    value S X n x P ≤ net S U X (initial n P) x := by
  let F := initial n P
  have g := (S.D _).named p
  have h := (S.D _).named (named c F (n+1))
  have a : size S F n ≤ (S.R _).r (P.map (select W (shorten n))) := by
    rw [size,← prefix_eq c F n]
    exact (S.R _).mono ((S.coord _).image h) ((S.coord _).image g)
      (AddSubgroup.map_mono (contained p))
  have b : size S F (n+1) ≤ (S.R _).r P := (S.R _).mono h g (contained p)
  rw [split c _ n,terminal c u e p] at b
  have ca := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - (x - ((n:ℝ)+1)) by linarith)
  have cb := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hl)
  have d : score S (initial n P) X = (S.R _).r (accepted X n P) :=
    congrArg (S.R _).r (starts P X)
  unfold value net
  rw [d,exact_cost c u e p]
  unfold F at ca cb
  linarith only [ca,cb]

theorem tight (c : Decreasing S) (t : Mark S X) (u : Mark S U) (e : prediction S U = 0)
    (n : ℕ) (hl : (n:ℝ)+1 ≤ x) (hr : x ≤ (n:ℝ)+2) (K : Type) [Fintype K] :
    ∃ P, (S.D (K × Fin (n+2))).old P ∧ value S X n x P = Fintype.card K * optimum t.columns x ∧
      net S U X (initial n P) x = Fintype.card K * optimum t.columns x := by
  obtain ⟨P,p,h⟩ := (t.width_max n x hl hr K).1
  have hx : 1 ≤ x := by linarith only [hl,Nat.cast_nonneg (α := ℝ) n]
  exact ⟨P,p,h,le_antisymm (upper c t u e (present p) hx)
    (h.ge.trans (dominates c u e p hl hr))⟩

theorem recovery (c : Decreasing S) (t : Mark S X) (u : Mark S U) (e : prediction S U = 0)
    (hx : 1 ≤ x) (K : Type) [Fintype K] :
    IsGreatest {z : ℝ | ∃ F : Family W K, Presents S F ∧ net S U X F x = z}
      (Fintype.card K * optimum t.columns x) := by
  constructor
  · obtain ⟨n,hl,hr⟩ := Ladder.length hx
    obtain ⟨P,p,_,h⟩ := tight c t u e n hl hr K
    exact ⟨_,present p,h⟩
  rintro _ ⟨F,f,rfl⟩
  exact upper c t u e f hx

#print axioms recovery
end Graviterra.General.Reach.Signal
end

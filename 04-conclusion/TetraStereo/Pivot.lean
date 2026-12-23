module
public import TetraStereo.PriceLift
public import TetraStereo.Canonical
public import TetraStereo.Scale
public import TetraStereo.Joined
public import TetraStereo.Reindex
@[expose] public section
/-! Graviterra · Moving the chosen cyclic generator to the second coordinate. -/
noncomputable section
namespace Graviterra.Pivot
open Height Join
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

def pivot (a b : Residues.V) := finalV (Sieve.swap (cv a) (cv b))
def swap (a : Residues.V) : Equiv.Perm (Fin 4) :=
  if a.a = 1 then Equiv.swap 0 1 else Equiv.refl _

theorem pivot_val (a b : Residues.V) (i : Fin 4) :
    Transfer.val (pivot a b) i = SmallIndex.vec b (swap a i) := by
  by_cases h : a.a = 1
  · fin_cases i <;> simp [pivot,cv,Sieve.swap,finalV,h,swap,Transfer.val,SmallIndex.vec,Equiv.swap_apply_def]
  fin_cases i <;> simp [pivot,cv,Sieve.swap,finalV,h,swap,Transfer.val,SmallIndex.vec]

theorem pivot_data {p : ℕ} {a : Residues.V} (ha : (p,a) ∈ Residues.reps) :
    (pivot a a).b = 1 ∧ ∀ i, Transfer.val (pivot a a) i ≤ 2*p := by
  have ok : ∀ x ∈ Residues.reps, (pivot x.2 x.2).b = 1 ∧
      (pivot x.2 x.2).a ≤ 2*x.1 ∧ (pivot x.2 x.2).b ≤ 2*x.1 ∧
      (pivot x.2 x.2).c ≤ 2*x.1 ∧ (pivot x.2 x.2).d ≤ 2*x.1 := by decide +kernel
  obtain ⟨e,v₀,v₁,v₂,v₃⟩ := ok _ ha
  refine ⟨e,fun i => ?_⟩
  fin_cases i
  · exact v₀
  · exact v₁
  · exact v₂
  · exact v₃

theorem cyclic_frame {L : AddSubgroup Point} {P H C : Finset Point} {q : Point}
    {g : Point → Point →ₗ[ℝ] ℝ} (r : Geometry L P H C q g) : SmallIndex.Lattice L P :=
  ⟨r.integers,r.all,simplex r⟩


variable {L : AddSubgroup Point} {P H C : Finset Point} {q : Point}
    {g : Point → Point →ₗ[ℝ] ℝ}

theorem chart_of (r : Geometry L P H C q g)
    (lo : 2 ≤ P.card) {a b : Residues.V} (ha : (P.card,a) ∈ Residues.reps)
    {σ : Equiv.Perm (Fin 4)}
    (qb : ∀ i, q (σ i) = (SmallIndex.vec b i : ℝ) / P.card)
    (rows : LiftPrice.law L P.card σ (cv a)) :
    ∃ L' P' H' C' g', Geometry L' P' H' C' (Transfer.pt P.card (pivot a b)) g' ∧
      Transfer.Chart L' P.card (pivot a a) := by
  let τ := (swap a).trans σ
  have e : Transfer.pt P.card (pivot a b) = fun i => q (τ i) := by
    ext i
    simp only [Transfer.pt,τ,Equiv.trans_apply,qb,pivot_val]
  obtain ⟨L',P',H',C',g',rg,mem⟩ := reindex r τ
  rw [← e] at rg
  obtain ⟨axis,sm⟩ := pivot_data ha
  refine ⟨L',P',H',C',g',rg,Transfer.chart (by omega) sm axis ?_⟩
  have hf := SmallIndex.integer_form (a:=a) (σ:=σ) (cyclic_frame r) lo rows
  intro x
  rw [mem,hf]
  apply exists_congr
  intro k
  constructor
  · intro h i
    have t := h (swap a i)
    simpa only [τ,Equiv.symm_trans_apply,Equiv.symm_apply_apply,pivot_val] using t
  intro h i
  obtain ⟨j,rfl⟩ := (swap a).surjective i
  simpa only [τ,Equiv.symm_trans_apply,Equiv.symm_apply_apply,pivot_val] using h j

end Graviterra.Pivot

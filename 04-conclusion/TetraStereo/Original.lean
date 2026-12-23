module
public import TetraStereo.Classification
public import TetraStereo.Orthant
public import TetraStereo.Witness
/-! # Graviterra · Smooth-top classification in the original lattice -/
@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion Graviterra.Smooth
open Replication.Fourteen (P axis)
open scoped Classical

variable {N : ℕ} {w : Family} {q : Counts} {E : P ≃+ P}

theorem cost_equiv {B : P ≃+ P} (positive : ∀ i, 0 < charges B i)
    (prices : asQ (charges B) = unit) (z : P) : amount (B z) = amount z := by
  have a := congrArg lattice prices
  rw [lattice_of_nonneg (fun i => (positive i).le)] at a
  have one (i : Fin 4) : amount (B.symm (axis i)) = 1 := by
    have hi := congrFun a i
    change charges B i = 1
    rw [hi]
    fin_cases i <;> rfl
  let y := B z
  have e : y = y 0 • axis 0 + y 1 • axis 1 + y 2 • axis 2 + y 3 • axis 3 := by
    funext i
    fin_cases i <;> simp [axis]
  have t : amount (B.symm y) = amount y := by
    conv_lhs => rw [e]
    simp only [map_add,map_zsmul,one]
    simp [amount,Fin.sum_univ_four]
  change amount (B.symm (B z)) = amount (B z) at t
  rw [B.symm_apply_apply] at t
  exact t.symm

/-- Paper 4, §26. The hypotheses use actual convex hulls, arbitrary original
nonnegative count vectors, and a signed lattice basis of exposed top edges. -/
theorem smooth_classification (h : Geometric N w q) (s : SmoothAt w q E) :
    29 ≤ N ∧ (N ≤ 29 →
      N = 29 ∧ Replication.FiniteBudget.cost q = 30 ∧
      ∃ (σ : Equiv.Perm (Fin 4)) (B : P ≃+ P),
        (∀ z i, B z i = E z (σ i)) ∧ (∀ z, amount (B z) = amount z) ∧
        B (embed q) = lattice top ∧
        (∀ x ∈ D w q, lattice (point B x) = B (embed x)) ∧
        ∃! k : Fin 3, contacts B w = table k) := by
  obtain ⟨σ,B,he,fr,coords,_,_,pos,_⟩ := normalize h (support_of_edges h s)
  obtain ⟨lower,eq⟩ := Smooth.lower fr
  refine ⟨lower,fun cap => ?_⟩
  obtain ⟨n,prices,peak,k,hk⟩ := eq cap
  have val := coords q (mem_top w q)
  rw [peak] at val
  have costeq := cost_equiv pos prices
  have c : Replication.FiniteBudget.cost q = 30 := by
    have b := costeq (embed q)
    rw [← val,weight_embed,show amount (lattice top) = 30 from by
      norm_num [amount,lattice,top,Replication.Fourteen.row,Fin.sum_univ_four]] at b
    omega
  refine ⟨n,c,σ,B,he,costeq,val.symm,coords,k,hk,?_⟩
  have inj : ∀ i j, table i = table j → i = j := by decide +kernel
  exact fun j hj => inj _ _ (hj.symm.trans hk)

#print axioms smooth_classification

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- Each of the three displayed contact sets actually realizes the same
geometric hypotheses and exposed-edge condition in the identity basis. -/
theorem all_rows (k : Fin 3) :
    ∃ (w : Family) (q : Counts), Geometric 29 w q ∧
      SmoothAt w q (AddEquiv.refl P) ∧ point (AddEquiv.refl P) q = top ∧
      contacts (AddEquiv.refl P) w = table k := by
  refine ⟨Models.w k,Models.natPt Models.q,Models.geometric k,?_,rfl,?_⟩
  · apply (smooth_iff (Models.geometric k)).mpr
    constructor
    · intro x hx j
      change Models.intPt x j ≤ Models.intPt (Models.natPt Models.q) j
      rw [Models.inverse (Models.top_mem k)]
      exact (Models.digit_bound k _ ((Models.member k x).mp hx) j).2
    intro i
    let p := Models.q - axis i
    have mem : p ∈ Models.D k := Models.anchors k i
    refine ⟨Models.natPt p,(Models.member k _).mpr (by rw [Models.inverse mem]; exact mem),?_,?_⟩
    · change Models.intPt (Models.natPt p) i < Models.intPt (Models.natPt Models.q) i
      rw [Models.inverse mem,Models.inverse (Models.top_mem k)]
      simp [p,axis]
    intro j ne
    change Models.intPt (Models.natPt p) j = Models.intPt (Models.natPt Models.q) j
    rw [Models.inverse mem,Models.inverse (Models.top_mem k)]
    simp [p,axis,ne]
  have fw : ∀ l : Fin 3, ∀ v ∈ table l, ∃ i : Fin 14, ∀ j, lattice v j = Models.contact l i j := by
    decide +kernel
  have bw : ∀ l : Fin 3, ∀ i : Fin 14, ∃ v ∈ table l, ∀ j, lattice v j = Models.contact l i j := by
    decide +kernel
  have point_eq (v : Q) (i : Fin 14) (hi : ∀ j, lattice v j = Models.contact k i j) :
      point (AddEquiv.refl P) (Models.w k i) = v := by
    change asQ (Models.intPt (Models.natPt (Models.contact k i))) = v
    rw [Models.inverse (Models.contact_mem k i),← funext hi,asQ_lattice]
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨v,hv,e⟩ := bw k i
    rw [point_eq v i e]
    exact hv
  intro hv
  obtain ⟨i,hi⟩ := fw k v hv
  exact mem_image.mpr ⟨i,mem_univ _,point_eq _ i hi⟩

#print axioms all_rows

end Graviterra.Normal
end

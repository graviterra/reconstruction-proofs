module

public import Mathlib.Analysis.Real.Sqrt
public import TetraStereo.Gaussian.Part05
public import TetraStereo.Gaussian.Part07
public import TetraStereo.Gaussian.Part08

@[expose] public section

section ShearRelabel

/-!
# Graviterra — keeping the actual frame permutations

The function domain remains fixed. Every relabeling of the components of the
function value is a stage map whose graph is available in the full arithmetic
diagram. Both distinguished maps commute with every relabeling. Thus one may
include the finitely many relabeling graphs in the old parameters alongside
the cuts to retain equivariance in the exchange.
-/

noncomputable section
namespace Graviterra.Shear
open Function Filter Hat

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

def relabelOp (σ : I → I) : Operators (gaussian I u hu) :=
  fun _ => {
    toFun := fun x i => x (σ i)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

def relabel (σ : I → I) := liftEnd (gaussian I u hu) (relabelOp u hu σ)

theorem relabel_apply (σ : I → I) (f : Raw (gaussian I u hu)) :
    relabel u hu σ (realize (gaussian I u hu) f) =
      realize (gaussian I u hu) (fun n w i => f n w (σ i)) := rfl

theorem relabel_comp (σ τ : I → I) :
    relabel u hu σ * relabel u hu τ = relabel u hu (τ ∘ σ) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := onto (gaussian I u hu) x
  rfl

theorem relabel_id :
    relabel u hu (@id I) = 1 := map_one (liftEnd (gaussian I u hu))

theorem relabel_bijective (σ : Equiv.Perm I) :
    Bijective (relabel u hu σ) := by
  refine bijective_iff_has_inverse.mpr ⟨relabel u hu σ.symm,?_,?_⟩
  · intro x
    change (relabel u hu σ.symm * relabel u hu σ) x = x
    rw [relabel_comp, Equiv.self_comp_symm, relabel_id]
    rfl
  intro x
  change (relabel u hu σ * relabel u hu σ.symm) x = x
  rw [relabel_comp, Equiv.symm_comp_self, relabel_id]
  rfl

theorem shear_relabel (σ : I → I) :
    shear I u hu * relabel u hu σ = relabel u hu σ * shear I u hu := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := onto (gaussian I u hu) x
  rfl

theorem cuber_relabel (σ : I → I) :
    cuber I u hu * relabel u hu σ = relabel u hu σ * cuber I u hu := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := onto (gaussian I u hu) x
  rfl

section
variable {V : Type} {L R : V → V}

theorem graph_invariant_iff :
    (∀ v : Bool → V, R (v false) = v true → R ((L ∘ v) false) = (L ∘ v) true) ↔
      ∀ x, L (R x) = R (L x) := by
  constructor
  · intro h x
    exact (h (fun b => if b then R x else x) rfl).symm
  intro h v e
  exact (h (v false)).symm.trans (congrArg L e)

end

#print axioms relabel_bijective
#print axioms shear_relabel
#print axioms cuber_relabel
#print axioms graph_invariant_iff

end Graviterra.Shear
end

end ShearRelabel

section ScalarRegularAction

/-!
# Graviterra — the regular action and covariant cuts

On function values use the left regular action of the binary frame group.
Any family of adapted tests on an input set acquires exact covariance by
using h⁻¹ acting on the input in the h component. The exchange commutes
with this action. The same argument covers contragredient input actions.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable
variable {G : Type} [Group G] [Fintype G] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

def left (g : G) := relabel u hu (fun h => g⁻¹ * h)

theorem left_one : left u hu (1 : G) = 1 := by
  unfold left
  simp only [inv_one,one_mul]
  exact relabel_id u hu

theorem left_mul (g h : G) : left u hu (g*h) = left u hu g * left u hu h := by
  unfold left
  rw [relabel_comp]
  apply congrArg
  funext i
  simp [mul_assoc]

theorem left_inv (g : G) (v : V G u hu) : left u hu g (left u hu g⁻¹ v) = v := by
  change (left u hu g * left u hu g⁻¹) v = v
  rw [← left_mul,mul_inv_cancel,left_one]
  rfl

theorem left_bijective (g : G) : Bijective (left u hu g) :=
  bijective_iff_has_inverse.mpr ⟨left u hu g⁻¹,by
    intro v
    simpa only [inv_inv] using left_inv u hu g⁻¹ v,left_inv u hu g⟩

variable {E : Type} [MulAction G E]
  (B : (n : ℕ) → E → Frame (depth n)) (p : ℕ → E → Test)

def chart (x : E) : Frames G := fun n h => B n (h⁻¹ • x)
def readings (x : E) : Tests G := fun n h => p n (h⁻¹ • x)

def flag (x : E) := un (testLabel (chart (G := G) B x) (readings p x) Unit u hu)

theorem left_mem (g : G) (x : E) (v : V G u hu) (hv : v ∈ flag u hu B p x) :
    left u hu g v ∈ flag u hu B p (g • x) := by
  obtain ⟨f,hf,e⟩ := hv
  have eq := congrFun e ()
  refine ⟨fun n w _ i => f n w () (g⁻¹*i),?_,?_⟩
  · intro n w _ i
    have h := hf n w () (g⁻¹ * i)
    have he : (g⁻¹ * i)⁻¹ • x = i⁻¹ • (g • x) := by rw [mul_inv_rev,inv_inv,mul_smul]
    change f n w () (g⁻¹ * i) ∈
      (tested (chart (G := G) B x) (readings p x) n (g⁻¹ * i)).upper at h
    change f n w () (g⁻¹ * i) ∈
      (tested (chart (G := G) B (g • x)) (readings p (g • x)) n i).upper
    simpa only [tested,chart,readings,he] using h
  funext _
  exact congrArg (left u hu g) eq

theorem covariance (g : G) (x : E) :
    left u hu g '' flag u hu B p x = flag u hu B p (g • x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact left_mem u hu B p g x v hv
  intro v hv
  exact ⟨_,by simpa only [inv_smul_smul] using left_mem u hu B p g⁻¹ _ v hv,left_inv u hu g v⟩

variable [Module ℚ (V G u hu)] {c : Dyadic.Field2} {J : V G u hu ≃ₗ[ℚ] V G u hu}

theorem Witness.left_commute (h : Witness u hu (codes G) c J) (g : G) (v : V G u hu) :
    J (left u hu g v) = left u hu g (J v) :=
  h.frames (fun i => some (g⁻¹ * i)) v

theorem Witness.flags (h : Witness u hu (codes G) c J) (x : E) :
    J '' flag u hu B p x = flag u hu B p x := by
  have hmem (v) : v ∈ flag u hu B p x ↔ J v ∈ flag u hu B p x :=
    h.fixed (has_test u hu (chart (G := G) B x) (readings p x)) (fun _ => v)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact (hmem _).mp hv
  exact fun v hv => ⟨_,(hmem _).mp hv,h.twice v⟩

#print axioms left_mul
#print axioms left_bijective
#print axioms covariance
#print axioms Witness.left_commute
#print axioms Witness.flags

end Graviterra.Gaussian
end

end ScalarRegularAction

section ScalarOccupancy

/-!
# Graviterra — exterior occupancy and the original normalization

The recursive coordinate order uses the three bits (r, active, f).
The joint reading in a monomial uses (v, f, r). The middle bit of the
recursive order says that exactly one of v and f is present. We explicitly
permute the columns of each adapted frame before reading its score.
-/

noncomputable section
namespace Graviterra.Gaussian

open Shear Function
variable {N m : ℕ}

def occupancy : Site ≃ Site where
  toFun i := (i.2.1 ^^ i.2.2,i.2.2,i.1)
  invFun i := (i.2.2,i.1 ^^ i.2.1,i.2.1)
  left_inv := by rintro ⟨(_|_),(_|_),(_|_)⟩ <;> rfl
  right_inv := by rintro ⟨(_|_),(_|_),(_|_)⟩ <;> rfl

def perm (N : ℕ) (e : Site ≃ Site) : Mat N :=
  Matrix.of fun i j => if e.symm i = j then 1 else 0

theorem perm_inv (e : Site ≃ Site) : perm N e * perm N e.symm = 1 := by
  ext i j
  simp only [Matrix.mul_apply,perm,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Equiv.symm_symm,
    Equiv.apply_symm_apply,Matrix.one_apply]

theorem run_perm (e : Site ≃ Site) (x : Coords N m) (w : Word m) :
    run m (perm N e) x w = x (e.symm ∘ w) := by
  induction m with
  | zero =>
    rw [run_zero_slots]
    exact congrArg x (Subsingleton.elim _ _)
  | succ m ih =>
    obtain ⟨i,v,rfl⟩ := Fin.exists_cons w
    rw [run_succ]
    simp only [perm,Matrix.of_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    change run m (perm N e) (fun u => x (Fin.cons (e.symm i) u)) v = _
    rw [ih]
    apply congrArg x
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

def inOrder (F : Frame N) (e : Site ≃ Site) : Frame N where
  basis := F.basis * perm N e.symm
  dual := perm N e * F.dual
  right := by
    rw [mul_assoc,← mul_assoc (perm N e.symm),show perm N e.symm * perm N e = 1 from perm_inv e.symm,
      one_mul,F.right]
  left := by
    rw [mul_assoc,← mul_assoc F.dual,F.left,one_mul,perm_inv]

theorem coords_inOrder (F : Frame N) (e : Site ≃ Site) (x : Stage N m) (w : Word m) :
    (inOrder F e).coords m x w = F.coords m x (e.symm ∘ w) := by
  change run m (perm N e * F.dual) (Shear.read N m x) w = _
  rw [← run_mul,run_perm]
  rfl

def normalized (p : Test) : Test :=
  (p.1,p.2.1,p.2.2.1,Real.sqrt 2 * p.2.2.2)

theorem threshold (p : Test) (n : ℕ) :
    (normalized p).threshold (depth n) = p.2.2.2 * Real.sqrt (slots n) := by
  have e : ((slots n : ℕ) : ℝ) = 2 * ((depth n : ℝ)^2)^2 := by
    simp only [slots,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [e,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (sq_nonneg _)]
  unfold Test.threshold normalized
  dsimp only
  ring
def physical (n : ℕ) (F : Frame (depth n)) (p : Test) : Adapted (depth n) (slots n) :=
  ⟨inOrder F occupancy,(normalized p).score,(normalized p).threshold (depth n)⟩

theorem physical_mem (n : ℕ) (F : Frame (depth n)) (p : Test) (x : Core n) :
    x ∈ (physical n F p).upper ↔
    ∀ w : Word (slots n),
      (∑ j, triple p.1 p.2.1 p.2.2.1 (occupancy (w j))) / Real.sqrt (slots n) < p.2.2.2 →
        F.coords (slots n) x w = 0 := by
  have h : 0 < Real.sqrt (slots n) := by unfold slots depth; positivity
  change (∀ w, (weighted p.1 p.2.1 p.2.2.1).value w < (normalized p).threshold (depth n) →
    (inOrder F occupancy).coords (slots n) x w = 0) ↔ _
  simp only [coords_inOrder,weighted_sum,threshold,div_lt_iff₀ h]
  constructor
  · intro H w hw
    have e : occupancy.symm ∘ (occupancy ∘ w) = w := funext fun _ =>
      occupancy.symm_apply_apply _
    have a := H (occupancy ∘ w) hw
    rwa [e] at a
  intro H w hw
  apply H
  simpa only [comp_apply,Equiv.apply_symm_apply] using hw

#print axioms occupancy
#print axioms run_perm
#print axioms coords_inOrder
#print axioms threshold
#print axioms physical_mem

end Graviterra.Gaussian
end

end ScalarOccupancy

section ScalarIntrinsic

/-!
# Graviterra — the scalar role is not determined by the Gaussian observations

The arithmetic function quotient has N readout positions at depth N, with
2N⁴ tensor slots and one component for each of the 168 binary frames.
There are no assumptions about the distribution of the cuts. The theorem
keeps the larger family of arbitrary componentwise adapted frames and
real scores. This includes the covariant seven-reading inputs.

'main' applies to every cofinal ultrafilter. 'unconditional' is the
closed existence theorem, with the rational vector structure constructed
on these same vectors. 'avoid' permits any prescribed countable exclusions.
-/

noncomputable section
namespace Graviterra.Gaussian.Seven

open Function Hat Shear ScalarTerms ScalarTable
abbrev Γ := Binary.Sym

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

abbrev W := V Γ u hu
abbrev U := shear Γ u hu
abbrev M (c : Dyadic.Field2) := action Γ u hu c

def reports (B : Frames Γ) (p : Tests Γ) : Cuts Γ :=
  fun n i => physical n (B n i) (p n i)

section
variable [Module ℚ (W u hu)]

theorem contains_reports (B : Frames Γ) (p : Tests Γ) (K : Type) [Fintype K] :
    (observed Γ u hu).has (hat (frameCut (reports B p) K u hu)) :=
  has_tests u hu (fun n i => inOrder (B n i) occupancy)
    (fun n i => normalized (p n i)) K

structure Solution (c : Dyadic.Field2) (j : W u hu ≃ₗ[ℚ] W u hu) : Prop where
  twice : Involutive j
  forward : ∀ x, j (U u hu x) = M u hu c (j x)
  backward : ∀ x, j (M u hu c x) = U u hu (j x)
  frame : ∀ g : Γ, ∀ x, j (Gaussian.left u hu g x) = Gaussian.left u hu g (j x)
  cuts : ∀ (B : Frames Γ) (p : Tests Γ) (K : Type) [Fintype K],
    (fun v => j ∘ v) '' hat (frameCut (reports B p) K u hu) =
      hat (frameCut (reports B p) K u hu)
  fixed : ∀ {K : Type} [Fintype K] {P : Set (K → W u hu)}, (bare Γ u hu).has P →
    (fun v => j ∘ v) '' P = P
  roles : Reversal Γ u hu c j
  changes : ¬ ∀ T ∈ arithmeticOperators Γ u hu, j ∘ T ∘ j.symm ∈ arithmeticOperators Γ u hu
  missing : ¬ (observed Γ u hu).has (ScalarTerms.graph (M u hu c))

theorem realize :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad, ∃ j, Solution u hu c j := by
  obtain ⟨bad,hb,h⟩ := witnesses u hu (codes Γ)
  refine ⟨bad,hb,?_⟩
  intro c hc
  obtain ⟨j,hj⟩ := h c hc
  refine ⟨j,hj.twice,hj.forward,hj.backward,?_,?_,?_,reversal u hu hj,hj.moved,
    no_partner_graph u hu hj⟩
  · exact Witness.left_commute u hu hj
  · exact fun B p K _ => hj.setwise (contains_reports u hu B p K)
  exact fun {_} [_] {_} hp => old_fixed u hu hj hp

end
theorem main :
    letI := scalars Γ u hu
    Fintype.card Γ = 168 ∧
    (∀ c, Gap (ranked (model Γ u hu)) (M u hu c) (U u hu)) ∧
    (∀ Y : W u hu → W u hu,
      (observed Γ u hu).has (ScalarTerms.graph Y) ∨ Central (ambient (model Γ u hu)) Y →
      Gap (ranked (model Γ u hu)) Y (U u hu)) ∧
    (¬ (observed Γ u hu).has (ScalarTerms.graph (U u hu))) ∧
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad, ∃ j, Solution u hu c j := by
  let _ := scalars Γ u hu
  refine ⟨Binary.order,ordinary_gap Γ u hu,?_,no_graph Γ u hu,realize u hu⟩
  exact fun _ h => h.elim (observed_gap u hu) (central_gap u hu)

theorem avoid {excluded : Set Dyadic.Field2} (h : excluded.Countable) :
    letI := scalars Γ u hu
    ∃ c ∉ excluded, ∃ j, Solution u hu c j := by
  let _ := scalars Γ u hu
  obtain ⟨bad,hb,f⟩ := realize u hu
  obtain ⟨c,hc⟩ := Dyadic.outside (hb.union h)
  exact ⟨c,fun e => hc (.inr e),f c (fun e => hc (.inl e))⟩

theorem unconditional :
    ∃ (v : Ultrafilter ℕ) (hv : (v : Filter ℕ) ≤ Filter.atTop),
      letI := scalars Γ v hv
      ∃ c j, Solution v hv c j ∧ Gap (ranked (model Γ v hv)) (M v hv c) (U v hv) := by
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le (Filter.atTop : Filter ℕ)
  let _ := scalars Γ v hv
  obtain ⟨c,_,j,sol⟩ := avoid v hv (Set.countable_empty (α := Dyadic.Field2))
  exact ⟨v,hv,c,j,sol,ordinary_gap Γ v hv c⟩

#print axioms contains_reports
#print axioms realize
#print axioms main
#print axioms avoid
#print axioms unconditional

end Graviterra.Gaussian.Seven
end

end ScalarIntrinsic

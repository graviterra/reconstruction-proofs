module

public import TetraStereo.Gaussian.Part22
public import TetraStereo.Gaussian.Part23

@[expose] public section

section ScalarMixTripleRate

/-!
# Graviterra — the largest visible weight is the prediction rate

Agreement with the two distinct integer actions gives disjoint spaces
modulo the zero class. The rank of their sum is at most the available
input rank modulo that class. A fixed-vector test attains the larger
weight when the identity is at least as frequent as doubling.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  (s t : Finset (Copies n)) [Module ℚ (V (Copies n) u hu)]
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → V (Copies n) u hu)} (i o : J → I) (k : K → I)

local notation "W" => V (Copies n) u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "U₀" => shear (Copies n) u hu
local notation "X₀" => tripleAction u hu s t
local notation "𝟙" => AddMonoidHom.id W

local notation "D" => shared n u hu
local notation "𝟚" => twice W
variable (dis : Disjoint s t)

variable {R : Set (J ⊕ J → V (Copies n) u hu)} {Z : Set (J → V (Copies n) u hu)}

theorem pair_overlap (p : QuotientTest D R Z) :
    agreement R 𝟙 ∩ agreement R 𝟚 = Z := by
  have h := (raw n u hu).inside p.relation
  apply Subset.antisymm
  · intro v hv
    have g := (ambient _).diff h (mem_agreement.mp hv.2) (mem_agreement.mp hv.1)
    have out := p.vertical _ g (sub_self v)
    change v + v - v ∈ Z at out
    rwa [add_sub_cancel_right] at out
  exact subset_inter (p.inside (X := 𝟙) (fun _ _ hv => hv)) (p.inside (twice_keep n u hu))

theorem pair_capacity (p : QuotientTest D R Z) :
    rank (agreement R 𝟙) - rank Z + (rank (agreement R 𝟚) - rank Z) ≤
      rank (start R) - rank Z := by
  have h := (raw n u hu).inside p.relation
  have h1 := agreement_has h ((raw n u hu).inside (old_id n u hu))
  have h2 := agreement_has h ((raw n u hu).inside (twice_old (raw n u hu).linear))
  have hs := start_old h
  have m : rank (plus (agreement R 𝟙) (agreement R 𝟚)) + rank (agreement R 𝟙 ∩ agreement R 𝟚) =
      rank (agreement R 𝟙) + rank (agreement R 𝟚) := modular (ranks _) h1 h2
  rw [pair_overlap n u hu p] at m
  have e : rank (plus (agreement R 𝟙) (agreement R 𝟚)) ≤ rank (start R) := by
    apply mono (ranks _) (plus_has (ranks _) h1 h2) hs
    rintro _ ⟨a,ha,b,hb,rfl⟩
    simpa only [zero_sub,sub_neg_eq_add] using
      (ambient _).diff hs (agree_in ha) ((ambient _).diff hs ((ambient _).zero hs) (agree_in hb))
  linarith only [m,e]

include dis
theorem triple_controls (le : fraction t ≤ fraction s) : Controls D X₀ (fraction s) := by
  refine ⟨fraction_nonneg s,?_⟩
  intro J _ R Z p
  have g := triple_score n u hu s t Sum.inl Sum.inr Sum.inl dis p.relation
  change rank (agreement R X₀) = fraction s * rank (agreement R 𝟙) +
    fraction t * rank (agreement R 𝟚) + (1-fraction s-fraction t) * rank (agreement R U₀) at g
  rw [p.reference (raw n u hu).inside (reference n u hu)] at g
  have h : rank Z ≤ rank (agreement R 𝟚) := mono (ranks _) ((raw n u hu).inside p.zero)
    (agreement_has ((raw n u hu).inside p.relation)
      ((raw n u hu).inside (twice_old (raw n u hu).linear))) (p.inside (twice_keep n u hu))
  have a := mul_le_mul_of_nonneg_left (pair_capacity n u hu p) (fraction_nonneg s)
  have b := mul_le_mul_of_nonneg_right le (sub_nonneg.mpr h)
  linarith only [a,b,g]

theorem triple_best {a : ℝ} (acc : Accuracy D X₀ U₀ a) : fraction s ≤ a := by
  have g := acc.2 ((D).full (I := Unit)) id id id
  have e : select id '' (univ : Set (Unit → W)) = univ := image_id _
  have h : rank (univ : Set (Unit → W)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  rw [unit_probe n u hu s t dis,ref_score n u hu (D).full,e,h,Fintype.card_unit,Nat.cast_one,
    mul_one,sub_zero,abs_of_nonneg (fraction_nonneg s)] at g
  exact g

theorem triple_rate (le : fraction t ≤ fraction s) : rate D X₀ = fraction s :=
  le_antisymm (rate_le (triple_controls n u hu s t dis le))
    (triple_best n u hu s t dis (accuracy (raw n u hu).inside (raw n u hu).closed
      (raw n u hu).linear (reference n u hu) (triple_graph u hu s t) (triple_keep n u hu s t)))

#print axioms pair_overlap
#print axioms pair_capacity
#print axioms triple_controls
#print axioms triple_best
#print axioms triple_rate

end Graviterra.Gaussian.Cycle
end

end ScalarMixTripleRate

section ScalarMixInvertible

/-!
# Graviterra — inverting the three-component example

The extra factor on the second group of copies is identity plus
a projection. Its inverse subtracts half that projection.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Function Hat Shear
theorem scale_projection {W : Type} [AddCommGroup W] [Module ℚ W]
    (p : W →+ W) (pp : ∀ x, p (p x) = p x) :
    Bijective (fun x => x + p x) := by
  let g := fun y => y - (2:ℚ)⁻¹ • p y
  have a (x : W) : (2:ℚ)⁻¹ • (x+x) = x := by
    rw [← two_smul ℚ x,inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]
  have b (x : W) : (2:ℚ)⁻¹ • x + (2:ℚ)⁻¹ • x = x := (smul_add _ _ _).symm.trans (a x)
  have left : LeftInverse g (fun x => x + p x) := by
    intro x
    change x + p x - (2:ℚ)⁻¹ • p (x + p x) = x
    rw [map_add,pp,a,add_sub_cancel_right]
  have right : RightInverse g (fun x => x + p x) := by
    intro x
    change x - (2:ℚ)⁻¹ • p x + p (x - (2:ℚ)⁻¹ • p x) = x
    rw [map_sub,map_rat_smul,pp]
    have eq : p x - (2:ℚ)⁻¹ • p x = (2:ℚ)⁻¹ • p x :=
      sub_eq_iff_eq_add.mpr (b _).symm
    rw [eq,sub_add_cancel]
  exact ⟨left.injective,right.surjective⟩

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) (s t : Finset I)
  [Module ℚ (V I u hu)]

theorem triple_bijective : Bijective (tripleAction u hu s t) := by
  have e : ⇑(tripleAction u hu s t) =
      hybrid u hu (s ∪ t) ∘ (fun x => x + mask u hu t x) := by
    funext x
    rw [triple_apply,comp_apply,map_add,hybrid_on u hu Finset.subset_union_right]
  rw [e]
  exact (hybrid_bijective u hu (s ∪ t)).comp
    (scale_projection (mask u hu t) (mask_twice u hu t))

#print axioms scale_projection
#print axioms triple_bijective

end Graviterra.Gaussian.Cycle
end

end ScalarMixInvertible

section ScalarMixTwelve

/-!
# Graviterra — a collision of the entire integer profile on twelve copies

Five identities, five doublings and two shears give the same profile
at every integer length as six identities, four doublings and two
shears. Their optimal rates are different. The same common tests are
used on the same space in both cases.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Twelve

open Function Set Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

def a₁ : Finset (Copies 11) := {0,1,2,3,4}
def b₁ : Finset (Copies 11) := {5,6,7,8,9}
def a₂ : Finset (Copies 11) := {0,1,2,3,4,5}
def b₂ : Finset (Copies 11) := {6,7,8,9}

theorem apart₁ : Disjoint a₁ b₁ := by decide
theorem apart₂ : Disjoint a₂ b₂ := by decide

theorem a₁_value : fraction a₁ = 5 / 12 := by
  rw [fraction,show a₁.card = 5 by decide]; norm_num [Copies]
theorem b₁_value : fraction b₁ = 5 / 12 := by
  rw [fraction,show b₁.card = 5 by decide]; norm_num [Copies]
theorem a₂_value : fraction a₂ = 1 / 2 := by
  rw [fraction,show a₂.card = 6 by decide]; norm_num [Copies]
theorem b₂_value : fraction b₂ = 1 / 3 := by
  rw [fraction,show b₂.card = 4 by decide]; norm_num [Copies]

theorem rounding (n : ℕ) :
    max (((n:ℝ)+1)*(5/12)-1) 0 + max (((n:ℝ)+1)*(5/12)-1) 0 =
    max (((n:ℝ)+1)*(1/2)-1) 0 + max (((n:ℝ)+1)*(1/3)-1) 0 := by
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n =>
      rw [Nat.cast_succ,Nat.cast_succ]
      have h := Nat.cast_nonneg (α := ℝ) n
      rw [max_eq_left (by linarith only [h] : 0 ≤ ((n:ℝ)+1+1+1)*(5/12)-1),
        max_eq_left (by linarith only [h] : 0 ≤ ((n:ℝ)+1+1+1)*(1/2)-1),
        max_eq_left (by linarith only [h] : 0 ≤ ((n:ℝ)+1+1+1)*(1/3)-1)]
      ring

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies 11) u hu)]

local notation "D" => shared 11 u hu
local notation "X₁" => tripleAction u hu a₁ b₁
local notation "X₂" => tripleAction u hu a₂ b₂

theorem identical : potential D X₁ = potential D X₂ := by
  funext n
  rw [formula 11 u hu a₁ b₁ apart₁,formula 11 u hu a₂ b₂ apart₂,
    a₁_value,b₁_value,a₂_value,b₂_value]
  exact rounding n

theorem rates : rate D X₁ = 5 / 12 ∧ rate D X₂ = 1 / 2 := by
  rw [triple_rate 11 u hu a₁ b₁ apart₁ (by rw [a₁_value,b₁_value]),
    triple_rate 11 u hu a₂ b₂ apart₂ (by rw [a₂_value,b₂_value]; norm_num),a₁_value,a₂_value]
  exact ⟨rfl,rfl⟩

theorem separate : Fractional D X₁ 1 (1/5) ∧ ¬ Fractional D X₂ 1 (1/5) := by
  have h : (1:ℝ)/5 ∈ Icc 0 1 := by norm_num [mem_Icc]
  let hD := raw 11 u hu
  rw [calibrate («D» := D) hD.inside hD.closed hD.linear (reference 11 u hu)
    (triple_graph u hu a₁ b₁) (triple_keep 11 u hu a₁ b₁) h,
    calibrate («D» := D) hD.inside hD.closed hD.linear (reference 11 u hu)
    (triple_graph u hu a₂ b₂) (triple_keep 11 u hu a₂ b₂) h,
    (rates u hu).1,(rates u hu).2]
  norm_num

#print axioms rounding
#print axioms identical
#print axioms rates
#print axioms separate

end Graviterra.Gaussian.Cycle.Twelve
end

end ScalarMixTwelve

section ScalarCopiesTwelve

/-!
# Graviterra — the same vector orbit and integer law with different rates

Every shared Gaussian predicate is fixed setwise at every arity. A
fractional column test nevertheless separates the expansions, as does
the rank of the space of fixed vectors.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Twelve

open Function Set Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

theorem same_support : Set.range (colour a₁ b₁) = Set.range (colour a₂ b₂) := by
  have a : ∀ i, ∃ j, colour a₁ b₁ i = colour a₂ b₂ j := by decide
  have b : ∀ j, ∃ i, colour a₂ b₂ j = colour a₁ b₁ i := by decide
  apply Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact (a i).imp fun _ e => e.symm
  rintro _ ⟨j,rfl⟩
  exact (b j).imp fun _ e => e.symm

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "D" => shared 11 u hu
local notation "X₁" => tripleAction u hu a₁ b₁
local notation "X₂" => tripleAction u hu a₂ b₂
local notation "T" => ranked (model (Copies 11) u hu)

section
variable [Module ℚ (V (Copies 11) u hu)]

theorem same_orbit : Similar X₁ X₂ :=
  triple_similar 11 u hu apart₁ apart₂ same_support

theorem scores_differ : ¬ Agrees T D X₁ X₂ := by
  intro h
  have e := h ((D).full (I := Unit)) id id id
  rw [unit_probe 11 u hu a₁ b₁ apart₁,unit_probe 11 u hu a₂ b₂ apart₂,a₁_value,a₂_value] at e
  norm_num at e

def law (s t : Finset (Copies 11)) :=
  distribution (raw 11 u hu).inside (raw 11 u hu).closed (raw 11 u hu).linear
    (triple_graph u hu s t) (triple_keep 11 u hu s t)

theorem same_law : law u hu a₁ b₁ = law u hu a₂ b₂ := by
  apply DegreeLaw.injective
  let h := raw 11 u hu
  exact (representation h.inside h.closed h.linear (triple_graph u hu a₁ b₁)
    (triple_keep 11 u hu a₁ b₁)).trans ((identical u hu).trans
    (representation h.inside h.closed h.linear (triple_graph u hu a₂ b₂)
      (triple_keep 11 u hu a₂ b₂)).symm)

end

theorem collision :
    letI := scalars (Copies 11) u hu
    Bijective X₁ ∧ Bijective X₂ ∧ Preserves D X₁ ∧ Preserves D X₂ ∧
      Similar X₁ X₂ ∧ potential D X₁ = potential D X₂ ∧ law u hu a₁ b₁ = law u hu a₂ b₂ ∧
      (rate D X₁ = 5/12 ∧ rate D X₂ = 1/2) ∧ (Fractional D X₁ 1 (1/5) ∧ ¬ Fractional D X₂ 1 (1/5)) ∧
      ¬ Agrees T D X₁ X₂ := by
  let _ := scalars (Copies 11) u hu
  exact ⟨triple_bijective _ _ _ _,triple_bijective _ _ _ _,triple_keep _ _ _ _ _,
    triple_keep _ _ _ _ _,same_orbit _ _,identical _ _,same_law _ _,rates _ _,separate _ _,scores_differ _ _⟩

#print axioms same_support
#print axioms same_orbit
#print axioms scores_differ
#print axioms same_law
#print axioms collision

end Graviterra.Gaussian.Cycle.Twelve
end

end ScalarCopiesTwelve

section ScalarCopiesCounts

/-!
# Graviterra — two unit tests recover all three multiplicities

The equations Xx=x and Xx=x+x completely determine every score in
this family. A single rank-one input is enough for each equation.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
variable {S : Hat.System} {X Y : Space S →+ Space S}

def src (_ : Unit) : Bool := false
def dst (_ : Unit) : Bool := true

theorem equations :
    response (ScalarTerms.graph X) src dst src Y = {v : Unit → Space S | X (v ()) = Y (v ())} := by
  ext v
  constructor
  · rintro ⟨w,h,rfl⟩
    exact h.1.trans ((res_zero _ _ _ _).mp h.2 ())
  intro h
  exact ⟨ScalarLift.pair (v ()) (X (v ())),⟨rfl,(res_zero _ _ _ _).mpr (fun _ => h)⟩,rfl⟩

theorem equation_equal :
    score (ranked S) (ScalarTerms.graph X) src dst src X = 1 := by
  have h : rank (univ : Set (Unit → Space S)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  rw [score,equations,show {v : Unit → Space S | X (v ()) = X (v ())} = univ by simp]
  simpa only [Fintype.card_unit,Nat.cast_one] using! h

theorem equation_zero (sep : ∀ x, X x = Y x → x = 0) :
    score (ranked S) (ScalarTerms.graph X) src dst src Y = 0 := by
  have e : {v : Unit → Space S | X (v ()) = Y (v ())} = {0} := by
    ext v
    refine ⟨fun h => funext fun _ => sep _ h,?_⟩
    rintro rfl
    exact X.map_zero.trans Y.map_zero.symm
  rw [score,equations,e]
  exact (ranks S).empty

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies n) u hu)] {s t r w : Finset (Copies n)}
local notation "W" => V (Copies n) u hu
local notation "D" => shared n u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "U₀" => shear (Copies n) u hu
local notation "X₀" => tripleAction u hu s t

theorem no_coincidence {F : W →+ W} (h : (D).has (ScalarTerms.graph F))
    (x : W) (e : F x = U₀ x) : x = 0 := by
  apply (observed_gap u hu (inside_observed n u hu h)).invertible.1
  change F x - U₀ x = F 0 - U₀ 0
  erw [e,F.map_zero,(U₀).map_zero,sub_self,sub_self]

theorem doubling_probe (dis : Disjoint s t) :
    score T (ScalarTerms.graph (twice W)) src dst src X₀ = fraction t := by
  have a := twice_old (raw n u hu).linear
  have e (x : W) (h : twice W x = AddMonoidHom.id W x) : x = 0 :=
    (concrete n u hu s t dis).apart x h.symm
  rw [triple_score n u hu s t src dst src dis a,equation_zero e,equation_equal,
    equation_zero (no_coincidence n u hu a)]
  ring

theorem score_iff (dis : Disjoint s t) (dis' : Disjoint r w) :
    Agrees T D X₀ (tripleAction u hu r w) ↔ fraction s = fraction r ∧ fraction t = fraction w := by
  constructor
  · intro h
    have a := h ((D).full (I := Unit)) id id id
    have b := h (twice_old (raw n u hu).linear) src dst src
    rw [unit_probe n u hu s t dis,unit_probe n u hu r w dis'] at a
    rw [doubling_probe n u hu dis,doubling_probe n u hu dis'] at b
    exact ⟨a,b⟩
  rintro ⟨a,b⟩ I J K _ _ _ P hp i o k
  rw [triple_score n u hu s t i o k dis hp,triple_score n u hu r w i o k dis' hp,a,b]

#print axioms equations
#print axioms equation_equal
#print axioms equation_zero
#print axioms no_coincidence
#print axioms doubling_probe
#print axioms score_iff

end Graviterra.Gaussian.Cycle
end

end ScalarCopiesCounts

section ScalarCopiesDetect

/-!
# Graviterra — intrinsic witnesses for the three kinds of components

The first two kinds are ordinary eigenspaces. The third is present
exactly when the product of the two linear factors is nonzero.
These tests use no ranks and no component projections.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable

section
variable {V : Type} [AddCommGroup V] {X Y : V → V} {x : V} {b : Option Bool}

def test (b : Option Bool) (X : V → V) (x : V) : Prop :=
  match b with
  | some false => x ≠ 0 ∧ X x = x
  | some true => x ≠ 0 ∧ X x = x+x
  | none => X (X x - x) ≠ (X x - x) + (X x - x)

theorem test_map [Module ℚ V] (g : V ≃ₗ[ℚ] V) (h : ∀ x, g (X x) = Y (g x))
    (a : test b X x) : test b Y (g x) := by
  cases b with
  | some i =>
    cases i
    · exact ⟨fun e => a.1 (g.injective (e.trans g.map_zero.symm)),(h _).symm.trans (congrArg g a.2)⟩
    exact ⟨fun e => a.1 (g.injective (e.trans g.map_zero.symm)),
      (h _).symm.trans ((congrArg g a.2).trans (map_add g _ _))⟩
  | none =>
    intro e
    apply a
    apply g.injective
    rw [h,map_add,map_sub,h]
    exact e

end

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies n) u hu)] {s t : Finset (Copies n)}
local notation "W" => V (Copies n) u hu
local notation "B" => broadcast u hu
local notation "U₀" => shear (Copies n) u hu
local notation "X₀" => tripleAction u hu s t

omit [Module ℚ (V (Copies n) u hu)] in
theorem nonzero_broadcast : ∃ x : W, ∀ i : Copies n, B i x = x ∧ x ≠ 0 := by
  let : Nontrivial W := Cardinal.one_lt_iff_nontrivial.mp (by
    rw [card_space]
    exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  obtain ⟨i,hi⟩ := not_forall.mp (mt (separate u hu x) hx)
  exact ⟨B i x,fun j => ⟨broadcast_twice u hu x j i,hi⟩⟩

theorem detect (b c : Option Bool) (y : W) :
    test b (letter n u hu c) y ↔ b = c ∧ y ≠ 0 := by
  have f (x : W) (e : U₀ x = x) : x = 0 := no_coincidence n u hu (old_id n u hu) _ e.symm
  have g (x : W) (e : U₀ x = x+x) : x = 0 :=
    no_coincidence n u hu (twice_old (raw n u hu).linear) _ e.symm
  have r : U₀ (U₀ y-y) = (U₀ y-y)+(U₀ y-y) ↔ y = 0 := by
    refine ⟨fun h => f y (sub_eq_zero.mp (g _ h)),?_⟩
    rintro rfl
    simp
  have a : U₀ y = y ↔ y = 0 := ⟨f y,by rintro rfl; exact (U₀).map_zero⟩
  have d : U₀ y = y+y ↔ y = 0 := ⟨g y,by rintro rfl; simp⟩
  rw [map_sub] at r
  rcases b with _|(_|_) <;> rcases c with _|(_|_) <;>
    simp [test,letter,twice_apply,ne_eq,r,a,d]

omit [Module ℚ (V (Copies n) u hu)] in
theorem projects_test (dis : Disjoint s t) {b} {x : W} (h : test b X₀ x) :
    ∃ i, test b (letter n u hu (colour s t i)) (B i x) := by
  have e := triple_component n u hu dis
  cases b with
  | some k =>
    obtain ⟨i,hi⟩ := not_forall.mp (mt (separate u hu x) (show x ≠ 0 from by cases k <;> exact h.1))
    refine ⟨i,?_⟩
    cases k
    · exact ⟨hi,(e _ _).symm.trans (congrArg (B i) h.2)⟩
    exact ⟨hi,(e _ _).symm.trans ((congrArg (B i) h.2).trans (map_add _ _ _))⟩
  | none =>
    by_contra! a
    apply h
    apply ext_broadcast u hu
    intro i
    rw [e,map_add,map_sub,e]
    exact not_not.mp (a i)

#print axioms test_map
#print axioms nonzero_broadcast
#print axioms detect
#print axioms projects_test

end Graviterra.Gaussian.Cycle
end

end ScalarCopiesDetect

section ScalarCopiesClassify

/-!
# Graviterra — support classifies vector orbits, weights classify scores

For the shared cuts one can recover the three labels that occur by
vector equations. The normalized ranks of just two kernels also give
all their weights.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies n) u hu)] {s t r w : Finset (Copies n)}
local notation "W" => V (Copies n) u hu
local notation "D" => shared n u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "B" => broadcast u hu
local notation "X₀" => tripleAction u hu s t
local notation "Y₀" => tripleAction u hu r w

theorem witnessed (dis : Disjoint s t) (i : Copies n) : ∃ x, test (colour s t i) X₀ x := by
  obtain ⟨x,hx⟩ := nonzero_broadcast n u hu
  let y := mask u hu {i} x
  have hi : B i y = x := (at_mask u hu x (Finset.mem_singleton_self _)).trans (hx i).1
  have e : X₀ y = letter n u hu (colour s t i) y := by
    have a (b) (j) : B j (letter n u hu b y) = letter n u hu b (B j y) := by
      rcases b with _|(_|_)
      · exact (uniform_shear u hu _ _).symm
      · rfl
      exact map_add (B j) _ _
    apply ext_broadcast u hu
    intro j
    rw [triple_component n u hu dis,a]
    by_cases h : j = i
    · subst j; rfl
    have eq : B j y = 0 := off_mask u hu x (by simpa using h)
    have z (b) : letter n u hu b 0 = 0 := by
      rcases b with _|(_|_) <;> simp [letter,twice_apply]
    rw [eq,z,z]
  have nz : y ≠ 0 := fun h => (hx i).2 (by erw [← hi,h,AddMonoidHom.map_zero])
  refine ⟨y,?_⟩
  cases b : colour s t i with
  | some k =>
    rw [b] at e
    cases k <;> exact ⟨nz,e⟩
  | none =>
    intro z
    have bad := congrArg (B i) z
    rw [triple_component n u hu dis,map_add,map_sub,triple_component n u hu dis,hi,b] at bad
    exact (detect n u hu none none x).mpr ⟨rfl,(hx i).2⟩ bad

theorem in_support (dis : Disjoint s t) (b) :
    b ∈ Set.range (colour s t) ↔ ∃ x, test b X₀ x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact witnessed n u hu dis i
  rintro ⟨x,h⟩
  obtain ⟨i,hi⟩ := projects_test n u hu dis h
  exact ⟨i,((detect n u hu _ _ _).mp hi).1.symm⟩

theorem similar_iff (dis : Disjoint s t) (dis' : Disjoint r w) :
    Similar X₀ Y₀ ↔ Set.range (colour s t) = Set.range (colour r w) := by
  refine ⟨?_,triple_similar n u hu dis dis'⟩
  rintro ⟨g,h,_⟩
  have back (x) : g.symm (Y₀ x) = X₀ (g.symm x) :=
    g.injective (by rw [g.apply_symm_apply,h,g.apply_symm_apply])
  ext b
  rw [in_support n u hu dis,in_support n u hu dis']
  exact ⟨fun ⟨x,hx⟩ => ⟨_,test_map g h hx⟩,fun ⟨y,hy⟩ => ⟨_,test_map g.symm back hy⟩⟩

theorem classify (dis : Disjoint s t) (dis' : Disjoint r w) :
    (Similar X₀ Y₀ ↔ Set.range (colour s t) = Set.range (colour r w)) ∧
    (Agrees T D X₀ Y₀ ↔ fraction s = fraction r ∧ fraction t = fraction w) :=
  ⟨similar_iff n u hu dis dis',score_iff n u hu dis dis'⟩

#print axioms witnessed
#print axioms in_support
#print axioms similar_iff
#print axioms classify

end Graviterra.Gaussian.Cycle
end

end ScalarCopiesClassify

section ScalarRealTwelve

/-!
# Graviterra — three exact classifications and a sharp loss by sampling

All statements concern one shared-cut diagram on the original vectors.
The vector orbit remembers support, the real law remembers unordered
visible weights, and projected scores remember the labeled weights.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarIteration MeasureTheory
variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

section
variable [Module ℚ (V (Copies n) u hu)]
  {s t r w : Finset (Copies n)}
local notation "D" => shared n u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "X₀" => tripleAction u hu s t
local notation "Y₀" => tripleAction u hu r w

def realMeasure (s t : Finset (Copies n)) :=
  History.law D (tripleAction u hu s t) (raw n u hu).inside (raw n u hu).closed
    (triple_keep n u hu s t)

theorem measure_formula (dis : Disjoint s t) :
    realMeasure n u hu s t = RealDegree.componentLaw (fraction s) + RealDegree.componentLaw (fraction t) :=
  (concrete n u hu s t dis).real_law (raw n u hu).inside (raw n u hu).closed
    (raw n u hu).linear (triple_keep n u hu s t)

theorem three_levels (dis : Disjoint s t) (dis' : Disjoint r w) :
    (Similar X₀ Y₀ ↔ Set.range (colour s t) = Set.range (colour r w)) ∧
    (realMeasure n u hu s t = realMeasure n u hu r w ↔
      (fraction s = fraction r ∧ fraction t = fraction w) ∨
      (fraction s = fraction w ∧ fraction t = fraction r)) ∧
    (Agrees T D X₀ Y₀ ↔ fraction s = fraction r ∧ fraction t = fraction w) := by
  have f := classify n u hu dis dis'
  exact ⟨f.1,(concrete n u hu s t dis).law_iff (raw n u hu).inside (raw n u hu).closed
    (raw n u hu).linear (triple_keep n u hu s t) (concrete n u hu r w dis')
    (triple_keep n u hu r w),f.2⟩

end

namespace Twelve

variable [Module ℚ (V (Copies 11) u hu)]
local notation "μ₁" => realMeasure 11 u hu a₁ b₁
local notation "μ₂" => realMeasure 11 u hu a₂ b₂

theorem first_measure :
    μ₁ = ENNReal.ofReal (5/6) • Measure.dirac (12/5 : ℝ) := by
  rw [measure_formula 11 u hu apart₁,a₁_value,b₁_value,RealDegree.componentLaw,
    ← add_smul,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem second_measure :
    μ₂ = ENNReal.ofReal (1/2) • Measure.dirac (2 : ℝ) +
      ENNReal.ofReal (1/3) • Measure.dirac (3 : ℝ) := by
  rw [measure_formula 11 u hu apart₂,a₂_value,b₂_value,RealDegree.componentLaw,RealDegree.componentLaw]
  norm_num

theorem real_separation :
    μ₁ ≠ μ₂ ∧ (law u hu a₁ b₁).infinity = 1/6 ∧ (law u hu a₂ b₂).infinity = 1/6 := by
  rw [ne_eq,(three_levels 11 u hu apart₁ apart₂).2.1]
  have e {s t : Finset (Copies 11)} (h : Disjoint s t) :
      (law u hu s t).infinity = 1-fraction s-fraction t :=
    (concrete 11 u hu s t h).infinite (raw 11 u hu).inside (raw 11 u hu).closed
      (raw 11 u hu).linear (triple_keep 11 u hu s t)
  rw [e apart₁,e apart₂,a₁_value,b₁_value,a₂_value,b₂_value]
  norm_num

#print axioms measure_formula
#print axioms three_levels
#print axioms first_measure
#print axioms second_measure
#print axioms real_separation

end Twelve
end Graviterra.Gaussian.Cycle
end

end ScalarRealTwelve

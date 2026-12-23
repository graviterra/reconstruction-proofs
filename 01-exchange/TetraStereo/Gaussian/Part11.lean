module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Linarith
public import TetraStereo.Gaussian.Part01
public import TetraStereo.Gaussian.Part02
public import TetraStereo.Gaussian.Part08
public import TetraStereo.Gaussian.Part10

@[expose] public section

section ScalarSharp

/-!
# Graviterra — sharp variation for an arbitrary projected kernel

Any output map with a labeled graph is permitted as long as both
domains are stable. The error is bounded by the actual input rank,
not just the number of input coordinates. At each point choose the
larger of the two excess nullities. Nesting still permits this choice.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms
variable {V I J K E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype I] [Fintype J] [Fintype K] {P Q : Set (I → V)}
  {A : E → (I → V) →+ (J → V)} {B : (I → V) →+ (J → V)}
  {L : (I → V) → (K → V)} (T : Ranks H)

include T in
theorem mixed_budget (r : Residual H P A B) (t : Residual H Q A B)
    (le : Q ⊆ P) (s : Finset E) :
    (∑ a ∈ s, max (excess S A P a) (excess S A Q a)) ≤ S.G.d (B '' P) := by
  let X (a) := if excess S A P a ≤ excess S A Q a then Q else P
  have hx (a) : X a = P ∨ X a = Q := by unfold X; split <;> simp
  have he (a) : max (excess S A P a) (excess S A Q a) = excess S A (X a) a := by
    unfold X
    split
    · exact max_eq_right ‹_›
    exact max_eq_left (le_of_not_ge ‹_›)
  simp only [he]
  refine nested_budget T X ?_ s ?_ r.dom ?_ r.head
  · intro a
    rcases hx a with h|h <;> rw [h]
    · exact r
    exact t
  · intro a _ b _
    rcases hx a with h|h <;> rcases hx b with k|k <;> rw [h,k] <;> simp [le]
  intro a _
  rcases hx a with h|h <;> rw [h]
  exact le

def start (S : Space V κ) (A : E → (I → V) →+ (J → V))
    (P : Set (I → V)) (L : (I → V) → (K → V)) :=
  baseline S A P - baseline S A (part L P)

include T in
theorem sharp (r : Residual H P A B) (hL : H.alg.has (plot L))
    (t : Residual H (part L P) A B) (s : Finset E) :
    (∑ a ∈ s, |S.G.d (L '' part (A a) P) - start S A P L|) ≤ S.G.d (B '' P) := by
  refine le_trans ?_ (mixed_budget T r t (fun _ h => h.1) s)
  refine Finset.sum_le_sum fun a _ => ?_
  have h := nullity T hL (part_has (r.eqns a) r.dom)
  have e : part L (part (A a) P) = part (A a) (part L P) := by
    ext
    exact and_right_comm
  rw [e] at h
  have hp := excess_nonneg T r a
  have hq := excess_nonneg T t a
  have eq : S.G.d (L '' part (A a) P) - start S A P L =
      excess S A P a - excess S A (part L P) a := by
    unfold start excess
    linarith only [h]
  rw [eq,abs_le]
  exact ⟨neg_le_sub_iff_le_add.mpr
    ((le_max_right _ _).trans (le_add_of_nonneg_left hp)),
    (sub_le_self _ hq).trans (le_max_left _ _)⟩
variable {F : E → V →+ V} (f : Family H F)

include T f in
theorem sharp_family (i o : J → I) (hp : H.alg.has P) (hs : Stable F P)
    (hL : H.alg.has (plot L)) (hl : Stable F (part L P)) :
    ∃ g : ℝ, ∀ s : Finset E,
      (∑ a ∈ s, |S.G.d (L '' part (residual i o (F a)) P) - g|) ≤
        S.G.d (select i '' P) :=
  ⟨_,sharp T (separated T f i o hp hs) hL
    (separated T f i o (part_has hL hp) hl)⟩

include T f in
theorem sharp_selection (i o : J → I) (k : K → I)
    (hp : H.alg.has P) (hs : Stable F P) :
    ∃ g : ℝ, ∀ s : Finset E,
      (∑ a ∈ s, |S.G.d (select k '' part (residual i o (F a)) P) - g|) ≤
        S.G.d (select i '' P) := by
  apply sharp_family T f i o hp hs (select_has H.alg k)
  intro a u hu
  refine ⟨hs a u hu.1,?_⟩
  funext j
  have e : u (k j) = 0 := congrFun hu.2 j
  exact (congrArg (F a) e).trans (F a).map_zero

include T f in
theorem sharp_projected (i o : J → I) (q : I) (hp : H.alg.has P) (hs : Stable F P) :
    ∃ g : ℝ, ∀ s : Finset E,
      (∑ a ∈ s, |S.G.r (read (seen P i o q (F a))) - g|) ≤ (Fintype.card J : ℝ) := by
  obtain ⟨g,hg⟩ := sharp_selection T f i o (fun _ : Unit => q) hp hs
  refine ⟨g,fun s => ?_⟩
  have e (a) : S.G.r (read (seen P i o q (F a))) =
      S.G.d (select (fun _ : Unit => q) '' part (residual i o (F a)) P) :=
    (T.one (image_has (select_has H.alg _) (part_has (res_has T f i o a) hp))).symm
  simp only [e]
  exact (hg s).trans (bound T (image_has (select_has H.alg i) hp))

#print axioms mixed_budget
#print axioms sharp
#print axioms sharp_family
#print axioms sharp_selection
#print axioms sharp_projected

end Graviterra.ScalarTable
end

end ScalarSharp

section ScalarProfile

/-!
# Graviterra — a simultaneous family and its rank profile

Every ordinary parameter can be included alongside every member of
the orbit. In particular there is no choice of a smaller ordinary
base field in the variation estimate.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms
variable {V E I J K : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} (M : Setup H D C q U)

include M in
theorem Setup.separate (c : E) (j : ℕ) (x : V) (e : C c x = U j x) : x = 0 := by
  obtain ⟨L,_,_,hu,hc⟩ := M.orbit j
  obtain ⟨y,rfl⟩ := L.surjective x
  have hy : C c y = U 0 y := L.injective (by rw [hc,hu,e])
  have hz : y = 0 := (M.scalar_gap c).invertible.1 (by
    change C c y - U 0 y = C c 0 - U 0 0
    rw [hy,sub_self,(C c).map_zero,(U 0).map_zero,sub_self])
  rw [hz,L.map_zero]

include M in
theorem Setup.full : Family H (Sum.elim C U) where
  has := by
    rintro (c|i)
    · exact M.ordinary.has c
    exact M.joint.has (.inr i)
  commute := by
    rintro (c|i) (d|j) x
    · exact M.ordinary.commute c d x
    · exact M.commute c j x
    · exact (M.commute d i x).symm
    exact M.joint.commute (.inr i) (.inr j) x
  sep := by
    rintro (c|i) (d|j) h x eq
    · exact M.ordinary.sep c d (fun e => h (congrArg Sum.inl e)) x eq
    · exact M.separate c j x eq
    · exact M.separate d i x eq.symm
    exact M.joint.sep (.inr i) (.inr j) (fun e => h (congrArg Sum.inr
      (Sum.inr_injective e))) x eq

variable [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}

include M in
theorem Setup.stable (hp : D.has P) : Stable (Sum.elim C U) P := by
  rintro (c|i)
  · exact M.keepC c hp
  exact M.keepU i hp

def response (P : Set (I → V)) (i o : J → I) (k : K → I) (X : V →+ V) : Set (K → V) :=
  select k '' part (residual i o X) P

lemma response_has {F : E → V →+ V} (T : Ranks H) (f : Family H F) (hp : H.alg.has P)
    (i o : J → I) (k : K → I) (a : E) :
    H.alg.has (response P i o k (F a)) :=
  image_has (select_has H.alg k) (part_has (res_has T f i o a) hp)

omit [Fintype I] [Fintype J] [Fintype K] in
lemma act_response {L : V ≃+ V} (he : act L.toAddMonoidHom I '' P = P)
    {X Y : V →+ V} (hx : ∀ v, L (X v) = Y (L v)) (i o : J → I) (k : K → I) :
    act L.toAddMonoidHom K '' response P i o k X = response P i o k Y := by
  ext u
  constructor
  · rintro ⟨_,⟨v,⟨hv,hr⟩,rfl⟩,rfl⟩
    refine ⟨L ∘ v,⟨he.subset ⟨v,hv,rfl⟩,?_⟩,rfl⟩
    rw [res_zero] at hr ⊢
    intro j
    simp only [comp_apply,hr,hx]
  rintro ⟨v,⟨hv,hr⟩,rfl⟩
  obtain ⟨w,hw,rfl⟩ := he.symm.subset hv
  refine ⟨_,⟨w,⟨hw,?_⟩,rfl⟩,rfl⟩
  rw [res_zero] at hr ⊢
  intro j
  apply L.injective
  rw [hx]
  exact hr j

/-- A parameter domain may involve additional arithmetic labels.
Only invariance under these conjugators is required. -/
def OrbitFixed (H : Ambient S) (C : E → V →+ V) (U : ℕ → V →+ V) (P : Set (I → V)) :=
  ∀ j, ∃ L : V ≃+ V, H.alg.has (ScalarTerms.graph L) ∧
    (∀ v ∈ P, L ∘ v ∈ P) ∧
    (∀ x, L (U 0 x) = U j (L x)) ∧ ∀ c x, L (C c x) = C c (L x)

include M in
theorem Setup.fixed (hp : D.has P) : OrbitFixed H C U P := by
  intro j
  obtain ⟨L,hL,h,hu,hc⟩ := M.orbit j
  exact ⟨L,hL,h hp,hu,hc⟩

include M in
theorem Setup.response_rank (hp : H.alg.has P) (ht : OrbitFixed H C U P)
    (i o : J → I) (k : K → I) (j : ℕ) :
    S.G.d (response P i o k (U j)) = S.G.d (response P i o k (U 0)) := by
  obtain ⟨L,hL,h,hu,_⟩ := ht j
  rw [← act_response (stabilized M.ranks hL hp h) hu]
  exact rank_act M.ranks hL (response_has M.ranks M.full hp i o k (.inr 0))

#print axioms Setup.separate
#print axioms Setup.full
#print axioms Setup.stable
#print axioms Setup.fixed
#print axioms Setup.response_rank

end Graviterra.ScalarTable
end

end ScalarProfile

section ScalarPencil

/-!
# Graviterra — sharp total variation under scalar specialization

For a pencil P(a) = A - a J the domain may be any distinguished subspace,
including a product of old relations. The two dimensions below are used on
distinguished spaces only. Outside that family they can be extended monotonically
by taking suprema of the ranks of distinguished subspaces contained in each space.
The rank-nullity assumption is restricted to distinguished domains.
-/

noncomputable section
namespace Graviterra.ScalarPencil

variable {K X Y : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

variable (A J : X →ₗ[K] Y)

def pencil (a : K) : X →ₗ[K] Y := A - a • J

def part (V : Submodule K X) (a : K) : Submodule K X :=
  V ⊓ LinearMap.ker (pencil A J a)

def block (V : Submodule K X) (s : Finset K) : Submodule K X :=
  s.sup (part A J V)

/-- The assumptions are just monotonicity, closure and rank-nullity. -/
structure Data where
  good : Submodule K X → Prop
  r : Submodule K X → ℝ
  u : Submodule K Y → ℝ
  mono_r : Monotone r
  mono_u : Monotone u
  zero : u ⊥ = 0
  bot : good ⊥
  top : good ⊤
  sup : ∀ {S T}, good S → good T → good (S ⊔ T)
  ker : ∀ {S}, good S → ∀ a, good (part A J S a)
  nullity : ∀ {S}, good S → ∀ a,
    r S = r (part A J S a) + u (S.map (pencil A J a))

variable {A J} (D : Data A J)

lemma part_apply {a b : K} {V : Submodule K X} {x : X} (hx : x ∈ part A J V a) :
    pencil A J b x = (a - b) • J x := by
  have h := LinearMap.mem_ker.mp hx.2
  simp only [pencil, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at h
  simp only [pencil, LinearMap.sub_apply, LinearMap.smul_apply, h, sub_smul]

lemma map_part_le (a b : K) (V : Submodule K X) :
    (part A J V a).map (pencil A J b) ≤ (part A J V a).map J := by
  rintro _ ⟨x, hx, rfl⟩
  rw [part_apply hx]
  exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hx)

lemma map_part_eq {a b : K} (hne : a ≠ b) (V : Submodule K X) :
    (part A J V a).map (pencil A J b) = (part A J V a).map J := by
  refine le_antisymm (map_part_le a b V) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hz : (a - b) ≠ 0 := sub_ne_zero.mpr hne
  have h : (a - b) • J x ∈ (part A J V a).map (pencil A J b) := by
    rw [← part_apply hx]
    exact Submodule.mem_map_of_mem hx
  simpa only [inv_smul_smul₀ hz] using Submodule.smul_mem _ (a - b)⁻¹ h

lemma block_le (V : Submodule K X) (s : Finset K) : block A J V s ≤ V :=
  Finset.sup_le fun _ _ => inf_le_left

lemma map_block_le (b : K) (V : Submodule K X) (s : Finset K) :
    (block A J V s).map (pencil A J b) ≤ (block A J V s).map J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert a s _ ih =>
    simp only [block, Finset.sup_insert, Submodule.map_sup]
    exact sup_le_sup (map_part_le a b V) ih

lemma map_block_eq {b : K} {s : Finset K} (hb : b ∉ s) (V : Submodule K X) :
    (block A J V s).map (pencil A J b) = (block A J V s).map J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert a s _ ih =>
    rw [Finset.mem_insert, not_or] at hb
    simp only [block, Finset.sup_insert, Submodule.map_sup, map_part_eq (A := A) (J := J) (Ne.symm hb.1) V]
    exact congrArg ((part A J V a).map J ⊔ ·) (ih hb.2)

lemma block_good {V : Submodule K X} (hV : D.good V) (s : Finset K) :
    D.good (block A J V s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [block, Finset.sup_empty] using D.bot
  | @insert a s _ ih =>
    rw [block, Finset.sup_insert]
    exact D.sup (D.ker hV a) ih

/-- Charge a single exceptional value to the increase of the J-image.
W is built from previous kernels, using parameters different from a. -/
lemma charge {W V : Submodule K X} {a b : K} (hW : D.good W) (hV : D.good V)
    (hle : W ≤ V) (ha : W.map (pencil A J a) = W.map J)
    (hb : W.map (pencil A J b) ≤ W.map J) :
    D.u (W.map J) + (D.r (part A J V a) - D.r (part A J V b)) ≤
      D.u ((W ⊔ part A J V a).map J) := by
  let S := W ⊔ part A J V a
  have hs : D.good S := D.sup hW (D.ker hV a)
  have hsv : S ≤ V := sup_le hle inf_le_left
  have hpart : part A J S a = part A J V a :=
    le_antisymm (inf_le_inf_right _ hsv) (le_inf le_sup_right inf_le_right)
  have hea : S.map (pencil A J a) = W.map J := by
    refine le_antisymm ?_ (ha ▸ Submodule.map_mono le_sup_left)
    rw [show S = W ⊔ part A J V a from rfl, Submodule.map_sup, ha]
    refine sup_le le_rfl ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker.mp hx.2]
    exact Submodule.zero_mem _
  have heb : S.map (pencil A J b) ≤ S.map J := by
    simp only [S, Submodule.map_sup]
    exact sup_le_sup hb (map_part_le a b V)
  have h1 := D.nullity hs a
  rw [hpart, hea] at h1
  have h2 := D.mono_r (show part A J S b ≤ part A J V b from inf_le_inf_right _ hsv)
  change _ ≤ D.u (S.map J)
  linarith only [h1, h2, D.mono_u heb, D.nullity hs b]

/-- Once the smaller domain has been treated, continue with any larger domain. -/
theorem accumulate {V W : Submodule K X} (hV : D.good V) (hW : D.good W)
    (hle : W ≤ V) {s : Finset K} (b : K)
    (ha : ∀ a ∈ s, W.map (pencil A J a) = W.map J)
    (hb : W.map (pencil A J b) ≤ W.map J) :
    D.u (W.map J) + ∑ a ∈ s, (D.r (part A J V a) - D.r (part A J V b)) ≤
      D.u ((W ⊔ block A J V s).map J) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert a s hn ih =>
    have hh := ih fun c hc => ha c (Finset.mem_insert_of_mem hc)
    have he := ha a (Finset.mem_insert_self _ _)
    have hs := charge D (a := a) (b := b) (D.sup hW (block_good D hV s)) hV
      (sup_le hle (block_le V s))
      (by rw [Submodule.map_sup, Submodule.map_sup, he, map_block_eq hn V])
      (by rw [Submodule.map_sup, Submodule.map_sup]
          exact sup_le_sup hb (map_block_le b V s))
    have ins : W ⊔ block A J V (insert a s) =
        (W ⊔ block A J V s) ⊔ part A J V a := by
      simp only [block, Finset.sup_insert, sup_assoc, sup_comm]
    rw [Finset.sum_insert hn, ins]
    linarith only [hh, hs]

theorem bound {V : Submodule K X} (hV : D.good V) (s : Finset K) (b : K) :
    (∑ a ∈ s, (D.r (part A J V a) - D.r (part A J V b))) ≤
       D.u ((block A J V s).map J) := by
  simpa [D.zero] using
    (accumulate D hV D.bot bot_le (s := s) b (by simp) (by simp))

/-- Separate budgets would lose a factor of two. Nesting the domains
makes them draw from a single budget. -/
theorem mixed {V : Submodule K X} (hV : D.good V) (s t : Finset K)
    (hst : Disjoint s t) (b c : K) :
    (∑ a ∈ s, (D.r (part A J V a) - D.r (part A J V b))) +
    (∑ a ∈ t, (D.r (part A J ⊤ a) - D.r (part A J ⊤ c))) ≤
      D.u (LinearMap.range J) := by
  have h := accumulate D D.top (block_good D hV s) le_top (s := t) c
    (fun a ha => map_block_eq (Finset.disjoint_right.mp hst ha) V)
    (map_block_le c V s)
  exact ((add_le_add (bound D hV s b) le_rfl).trans h).trans
    (D.mono_u LinearMap.map_le_range)

/-- Any value occurring along an infinite injective family minimizes
the kernel rank. This is used on the orbit of the hidden scalar. -/
theorem minimum_orbit {V : Submodule K X} (hV : D.good V)
    (f : ℕ → K) (hf : Function.Injective f) (b : K)
    (same : ∀ i, D.r (part A J V (f i)) = D.r (part A J V b)) (a : K) :
    D.r (part A J V b) ≤ D.r (part A J V a) := by
  classical
  by_contra! hn
  let δ := D.r (part A J V b) - D.r (part A J V a)
  have hp : 0 < δ := sub_pos.mpr hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (D.u (LinearMap.range J) / δ)
  have h := (bound D hV ((Finset.range n).image f) a).trans
    (D.mono_u LinearMap.map_le_range)
  rw [Finset.sum_image hf.injOn] at h
  simp only [same, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact not_lt_of_ge h ((div_lt_iff₀ hp).mp hn')

/-- Rank of an output from the solution space, with V the kernel of
the fixed output projection. -/
def readout (V : Submodule K X) (a : K) : ℝ :=
  D.r (part A J ⊤ a) - D.r (part A J V a)

/-- Total absolute error over arbitrary distinct specializations is at most
the image rank of the variable coefficient, even with existential witnesses. -/
theorem sharp {V : Submodule K X} (hV : D.good V) (s : Finset K) (b : K)
    (outer : ∀ a, D.r (part A J ⊤ b) ≤ D.r (part A J ⊤ a))
    (inner : ∀ a, D.r (part A J V b) ≤ D.r (part A J V a)) :
    (∑ a ∈ s, |readout D V a - readout D V b|) ≤ D.u (LinearMap.range J) := by
  classical
  let p := fun a => readout D V a ≤ readout D V b
  have hst : Disjoint (s.filter p) (s.filter (fun a => ¬p a)) := by
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  refine le_trans ?_ (mixed D hV _ _ hst b b)
  apply add_le_add
  · refine Finset.sum_le_sum ?_
    intro a ha
    have h : readout D V a ≤ readout D V b := (Finset.mem_filter.mp ha).2
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    unfold readout
    linarith only [outer a]
  · refine Finset.sum_le_sum ?_
    intro a ha
    have h : readout D V b < readout D V a := lt_of_not_ge (Finset.mem_filter.mp ha).2
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    unfold readout
    linarith only [inner a]

variable {Z : Type*} [AddCommGroup Z] [Module K Z]

/-- A genuine image-rank readout of a projected kernel.
The domain X incorporates the fixed input relations. -/
theorem readout_rank (B : X →ₗ[K] Z) (w : Submodule K Z → ℝ)
    (rankNull : ∀ {S}, D.good S →
       D.r S = D.r (S ⊓ LinearMap.ker B) + w (S.map B)) (a : K) :
    w ((LinearMap.ker (pencil A J a)).map B) = readout D (LinearMap.ker B) a := by
  have h := rankNull (D.ker D.top a)
  simp only [readout, part, top_inf_eq] at h ⊢
  rw [inf_comm (LinearMap.ker B)]
  linarith only [h]

/-- Specialize at a scalar b with an infinite orbit f. The two relevant
kernel dimensions are unchanged along this orbit. Each occurrence of the
variable graph adds at most one unary coordinate to the image of J. -/
theorem orbit_variation (B : X →ₗ[K] Z) (w : Submodule K Z → ℝ)
    (rankNull : ∀ {S}, D.good S →
       D.r S = D.r (S ⊓ LinearMap.ker B) + w (S.map B))
    (hB : D.good (LinearMap.ker B))
    (f : ℕ → K) (hf : Function.Injective f) (b : K)
    (outer : ∀ i, D.r (part A J ⊤ (f i)) = D.r (part A J ⊤ b))
    (inner : ∀ i, D.r (part A J (LinearMap.ker B) (f i)) =
      D.r (part A J (LinearMap.ker B) b))
    (s : Finset K) :
    (∑ a ∈ s, |w ((LinearMap.ker (pencil A J a)).map B) -
        w ((LinearMap.ker (pencil A J b)).map B)|) ≤ D.u (LinearMap.range J) := by
  simp only [readout_rank D B w rankNull]
  exact sharp D hB s b (minimum_orbit D D.top f hf b outer)
    (minimum_orbit D hB f hf b inner)

/-- Convert the budget into the reported mean-rank error. -/
theorem mean_error {α : Type*} (r : α → ℝ) (s : Finset α) (hs : s.Nonempty) (z h : ℝ)
    (budget : (∑ a ∈ s, |r a - z|) ≤ h) :
    |(∑ a ∈ s, r a) / s.card - z| ≤ h / s.card := by
  have hp : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hu := (Finset.abs_sum_le_sum_abs (fun a => r a - z) s).trans budget
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hu
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right hu hp.le

#print axioms charge
#print axioms mixed
#print axioms sharp
#print axioms minimum_orbit
#print axioms orbit_variation
#print axioms mean_error

end Graviterra.ScalarPencil
end

end ScalarPencil

section ScalarErrors

/-!
# Graviterra — sharp specialization errors for the full orbit setup

The reference rank is the actual response at U, simultaneously for
all arities, non-square tests, repeated variables and hidden witnesses.
Any ordinary arithmetic parameters commuting with the orbit conjugators
may be included in the domain.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V E I J K : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} (M : Setup H D C q U)

theorem constant_on_orbit {r : E ⊕ ℕ → ℝ} {g h v : ℝ}
    (b : ∀ s : Finset (E ⊕ ℕ), (∑ a ∈ s, |r a - g|) ≤ h)
    (e : ∀ j, r (.inr j) = v) : v = g := by
  classical
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨m,hm⟩ := exists_nat_gt (h / |v - g|)
  have hi : Injective (@Sum.inr E ℕ) := Sum.inr_injective
  have hh := b ((Finset.range m).image Sum.inr)
  simp only [Finset.sum_image hi.injOn, e, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hh
  exact (not_lt_of_ge hh) ((div_lt_iff₀ pos).mp hm)

theorem limit_orbit {r : E ⊕ ℕ → ℝ} {g h v : ℝ}
    (b : ∀ s : Finset (E ⊕ ℕ), (∑ a ∈ s, |r a - g|) ≤ h)
    (e : ∀ j, r (.inr j) = v) (s : Finset E) :
    (∑ c ∈ s, |r (.inl c) - v|) ≤ h := by
  classical
  have hi : Injective (@Sum.inl E ℕ) := Sum.inl_injective
  rw [constant_on_orbit b e]
  simpa only [Finset.sum_image hi.injOn] using b (s.image Sum.inl)

variable [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}
variable (i o : J → I) (k : K → I)

def score (S : Space V κ) (P : Set (I → V)) (i o : J → I) (k : K → I) (X : V →+ V) : ℝ :=
  S.G.d (response P i o k X)

include M

theorem Setup.budget (hp : H.alg.has P) (hs : Stable (Sum.elim C U) P)
    (ht : OrbitFixed H C U P) (s : Finset E) :
    (∑ c ∈ s, |score S P i o k (C c) - score S P i o k (U 0)|) ≤ S.G.d (select i '' P) := by
  obtain ⟨_,b⟩ := sharp_selection M.ranks M.full i o k hp hs
  exact limit_orbit b (M.response_rank hp ht i o k) s

theorem Setup.errors (hp : D.has P) (s : Finset E) :
    (∑ c ∈ s, |score S P i o k (C c) - score S P i o k (U 0)|) ≤ S.G.d (select i '' P) :=
  M.budget i o k (M.old hp) (M.stable hp) (M.fixed hp) s

theorem Setup.number (hp : D.has P) (s : Finset E) :
    (∑ c ∈ s, |score S P i o k (C c) - score S P i o k (U 0)|) ≤
      (Fintype.card J : ℝ) :=
  (M.errors i o k hp s).trans (bound M.ranks (image_has (select_has H.alg i) (M.old hp)))

theorem Setup.mean (hp : D.has P) (s : Finset E) (hs : s.Nonempty) :
    |(∑ c ∈ s, score S P i o k (C c)) / s.card - score S P i o k (U 0)| ≤
      S.G.d (select i '' P) / s.card :=
  ScalarPencil.mean_error _ s hs _ _ (M.errors i o k hp s)

theorem Setup.outliers (hp : D.has P) (s : Finset E) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ c ∈ s, ε ≤ |score S P i o k (C c) - score S P i o k (U 0)|) :
    (s.card : ℝ) ≤ S.G.d (select i '' P) / ε := by
  apply (le_div_iff₀ hε).mpr
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    ((Finset.sum_le_sum hs).trans (M.errors i o k hp s))

theorem Setup.exceptional (hp : D.has P) :
    {c | score S P i o k (C c) ≠ score S P i o k (U 0)}.Countable := by
  have h := summable_of_sum_le (fun c => abs_nonneg (score S P i o k (C c) -
    score S P i o k (U 0))) (M.errors i o k hp)
  exact h.countable_support.mono fun _ hc => abs_ne_zero.mpr (sub_ne_zero.mpr hc)

#print axioms constant_on_orbit
#print axioms Setup.budget
#print axioms Setup.errors
#print axioms Setup.number
#print axioms Setup.mean
#print axioms Setup.outliers
#print axioms Setup.exceptional

end Graviterra.ScalarTable
end

end ScalarErrors

section ScalarInfinity

/-!
# Graviterra — comparison with the vertical kernel in every arity

Only the finite slopes need pairwise separation. The kernel of the
input map is allowed to have arbitrary positive rank and its output
can be arbitrary. This permits a genuinely multivalued relation.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype I] [Fintype J] {P : Set (I → V)}
  {A : E → (I → V) →+ (J → V)} {B : (I → V) →+ (J → V)}
  (T : Ranks H) (R : Residual H P A B)

include T R in
theorem vertical_sum (s : Finset E) :
    ∃ W : Set (I → V), H.alg.has W ∧ W ⊆ P ∧
      (∀ b, b ∉ s → A b '' W = B '' W) ∧
      (∑ a ∈ s, (S.G.d (part (A a) P) - S.G.d (part B P))) ≤ S.G.d (B '' W) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0},bot_has H.alg,singleton_subset_iff.mpr (H.zero R.dom),?_,?_⟩
    · intro b _
      rw [zero_map,zero_map]
    rw [Finset.sum_empty,zero_map,T.empty]
  | @insert a s hna ih =>
    obtain ⟨W,hw,hwP,out,cost⟩ := ih
    let K := part (A a) P
    let L := plus W K
    have hk := part_has (R.eqns a) R.dom
    have hl : H.alg.has L := plus_has T hw hk
    have hlp : L ⊆ P := by
      rintro _ ⟨u,hu,v,hv,rfl⟩
      simpa only [zero_sub,sub_neg_eq_add] using
        H.diff R.dom (hwP hu) (H.diff R.dom (H.zero R.dom) hv.1)
    refine ⟨L,hl,hlp,?_,?_⟩
    · intro b hb
      rw [Finset.mem_insert,not_or] at hb
      unfold L K
      rw [plus_image,plus_image,out b hb.2,R.cross a b (Ne.symm hb.1)]
    have ker : part (A a) L = K := by
      refine Subset.antisymm (fun _ h => ⟨hlp h.1,h.2⟩) ?_
      intro v hv
      exact ⟨⟨0,H.zero hw,v,hv,zero_add _⟩,hv.2⟩
    have img : A a '' L = B '' W := by
      rw [← out a hna]
      apply Subset.antisymm
      · rintro _ ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
        exact ⟨u,hu,by rw [map_add,hv.2,add_zero]⟩
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨u,hu,0,H.zero hk,add_zero _⟩,rfl⟩
    have h₁ := nullity T (R.eqns a) hl
    rw [ker,img] at h₁
    have h₂ := nullity T R.head hl
    have h₃ := mono T (part_has R.head hl) (part_has R.head R.dom)
      (fun _ h => ⟨hlp h.1,h.2⟩)
    rw [Finset.sum_insert hna]
    unfold K at h₁
    linarith only [h₁,h₂,h₃,cost]

variable {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} (M : Setup H D C q U)

include M

theorem Setup.vertical_le (hp : D.has P) (i o : J → I) :
    S.G.d (part (residual i o (U 0)) P) ≤ S.G.d (part (select i) P) := by
  classical
  by_contra! lt
  have pos := sub_pos.mpr lt
  obtain ⟨n,hn⟩ := exists_nat_gt
    ((Fintype.card J : ℝ) / (S.G.d (part (residual i o (U 0)) P) - S.G.d (part (select i) P)))
  have R := separated M.ranks M.full i o (M.old hp) (M.stable hp)
  obtain ⟨W,hw,_,_,c⟩ := vertical_sum M.ranks R ((Finset.range n).image Sum.inr)
  have h := c.trans (bound M.ranks (image_has R.head hw))
  have hi : Injective (@Sum.inr E ℕ) := Sum.inr_injective
  rw [Finset.sum_image hi.injOn] at h
  have eq (a : ℕ) : S.G.d (part (residual i o (U a)) P) =
      S.G.d (part (residual i o (U 0)) P) := by
    have e := M.response_rank (M.old hp) (M.fixed hp) i o id a
    have he (Z : Set (I → V)) : select id '' Z = Z := image_id _
    simpa only [response,he] using e
  simp only [Sum.elim_inr,eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  exact (not_lt_of_ge h) ((div_lt_iff₀ pos).mp hn)

#print axioms vertical_sum
#print axioms Setup.vertical_le

end Graviterra.ScalarTable
end

end ScalarInfinity

section ScalarArity

/-!
# Graviterra — unary agreement determines every finite arity

A single coordinate is removed by rank-nullity. Its vertical fibre is
a unary test in the same language, which makes the induction independent
of the number of old parameters and of their sorts.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets ScalarWitness ScalarPairs
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {F : Bool → V → V}
  [Fintype I] [Fintype J] (T : Ranks H)
include T

theorem select_rank {P : Set (I → V)} (hp : H.alg.has P) (f : J → I)
    (h : ∀ u ∈ P, (select f) u = 0 → u = 0) :
    S.G.d P = S.G.d (select f '' P) := by
  have e : part (select f) P = {0} := by
    ext u
    exact ⟨fun hu => h _ hu.1 hu.2,fun he => (show u = 0 from he).symm ▸
      (show (0 : I → V) ∈ part _ P from ⟨H.zero hp,(select f).map_zero⟩)⟩
  rw [nullity T (select_has H.alg f) hp,e,T.empty,add_zero]

theorem reindex_rank {P : Set (I → V)} (hp : H.alg.has P) (e : I ≃ J) :
    S.G.d P = S.G.d {u : J → V | u ∘ e ∈ P} := by
  have he : select e.symm '' P = {u : J → V | u ∘ e ∈ P} := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      have eq : select e.symm v ∘ e = v := by
        funext i
        exact congrArg v (e.symm_apply_apply i)
      show select e.symm v ∘ e ∈ P
      rwa [eq]
    intro hu
    exact ⟨u ∘ e,hu,funext fun j => congrArg u (e.apply_symm_apply j)⟩
  rw [← he]
  apply select_rank T hp
  intro u _ hu
  funext i
  exact (congrArg u (e.symm_apply_apply i)).symm.trans (congrFun hu (e i))

theorem option_rank {P : Set (Option I → V)} (hp : H.alg.has P) :
    S.G.d P = S.G.d (ScalarSyntax.drop P) + S.G.r (vert P) := by
  let f : Unit → Option I := fun _ => none
  let K := part (select some) P
  have hk : H.alg.has K := part_has (select_has H.alg _) hp
  have hi := image_has (select_has H.alg f) hk
  have hv : read (select f '' K) = vert P := by
    ext v
    constructor
    · rintro ⟨w,⟨hw,h⟩,he⟩
      have eq : plug (0 : I → V) v = w := by
        funext i
        cases i with
        | none => exact (congrFun he ()).symm
        | some i => exact (congrFun h i).symm
      show plug (0 : I → V) v ∈ P
      rwa [eq]
    exact fun h => ⟨plug 0 v,⟨h,rfl⟩,rfl⟩
  have hr := select_rank T hk f (by
    intro u hu h
    funext i
    cases i with
    | none => exact congrFun h ()
    | some i => exact congrFun hu.2 i)
  rw [T.one hi,hv] at hr
  rw [nullity T (select_has H.alg some) hp,drop_eq,hr]

/-- The unary comparison in Facts forces exact preservation of ranks in
all finite powers and for every paired primitive positive formula. -/
theorem term_rank (h : Facts H D F) (b c : Bool) {P : Pair V I} (hp : term D F P) :
    S.G.d (P b) = S.G.d (P c) := by
  revert P
  refine Fintype.induction_empty_option
    (P := fun I [_] => ∀ {P : Pair V I}, term D F P → S.G.d (P b) = S.G.d (P c))
    ?_ ?_ ?_ I
  · intro A B _ e ih P hp
    let _ := Fintype.ofEquiv B e.symm
    rw [reindex_rank T (present h hp b) e.symm,reindex_rank T (present h hp c) e.symm]
    exact ih (ScalarTerms.pull D F e.symm hp)
  · intro P hp
    have he (a) : P a = {0} := by
      ext v
      have hv : v = 0 := funext fun i => i.elim
      rw [hv]
      exact iff_of_true (H.zero (present h hp a)) rfl
    rw [he,he]
  intro A _ ih P hp
  rw [option_rank T (present h hp b),option_rank T (present h hp c)]
  exact congrArg₂ (· + ·) (ih (ScalarTerms.drop D F hp))
    (ScalarTerms.rank h (ScalarTerms.direction D F hp) b c)

theorem term_distance (h : Facts H D F) (b c : Bool) {P Q : Pair V I}
    (hp : term D F P) (hq : term D F Q) :
    dist S (P b) (Q b) = dist S (P c) (Q c) := by
  have t : S.G.d (P b ∩ Q b) = S.G.d (P c ∩ Q c) :=
    term_rank T h b c (ScalarTerms.conj D F hp hq)
  unfold dist
  rw [term_rank T h b c hp,term_rank T h b c hq,t]

#print axioms reindex_rank
#print axioms option_rank
#print axioms term_rank
#print axioms term_distance

end Graviterra.ScalarTable
end

end ScalarArity

section ScalarQuotientTest

/-!
# Graviterra — an observable obstruction to vector conjugacy

An old relation that is single-valued modulo an old subspace cannot
agree with the hidden operator outside that subspace. No rank preservation
is asked of a change of vectors that keeps every old predicate setwise.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {X Y : V →+ V}

/-- On tuples, test every old relation with a single value modulo Z.
If it agrees with X then its input vanishes in the quotient. -/
def Avoids (D : Old V) (X : V →+ V) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I → V)} {Z : Set (J → V)},
    D.has P → D.has Z → ∀ i o : J → I,
    (∀ v ∈ P, select i v ∈ Z → select o v ∈ Z) →
    ∀ v ∈ P, select o v = X ∘ select i v → select i v ∈ Z

theorem Avoids.conjugate (a : Avoids D X) (g : V ≃ V)
    (hg : ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P →
      ∀ v, v ∈ P ↔ g ∘ v ∈ P)
    (eq : ∀ x, g (X x) = Y (g x)) : Avoids D Y := by
  intro I J _ _ P Z hp hz i o det v hv he
  let w := g.symm ∘ v
  have e : g ∘ w = v := funext fun _ => g.apply_symm_apply _
  have hw : w ∈ P := (hg hp w).mpr (by rwa [e])
  have heu : select o w = X ∘ select i w := by
    funext j
    apply g.injective
    change g (w (o j)) = g (X (w (i j)))
    rw [eq,show g (w (o j)) = v (o j) from congrFun e _,
      show g (w (i j)) = v (i j) from congrFun e _]
    exact congrFun he j
  have t := (hg hz _).mp (a hp hz i o det w hw heu)
  have ee : g ∘ select i w = select i v := funext fun _ => congrFun e _
  rwa [ee] at t

variable (M : Setup H D C q U)
include M

theorem Setup.quotient [Fintype J] {P : Set (J ⊕ J → V)} {Z : Set (J → V)}
    (hp : D.has P) (hz : D.has Z) (hzp : rect Z Z ⊆ P)
    (det : ∀ v ∈ P, v ∘ Sum.inl ∈ Z → v ∘ Sum.inr ∈ Z) :
    select Sum.inl '' part (residual Sum.inl Sum.inr (U 0)) P = Z := by
  let K := part (residual Sum.inl Sum.inr (U 0)) P
  let W := part (select (Sum.inl : J → J ⊕ J)) P
  have hk : H.alg.has K :=
    part_has (res_has M.ranks M.full Sum.inl Sum.inr (.inr 0)) (M.old hp)
  have hw : H.alg.has W := part_has (select_has H.alg _) (M.old hp)
  have he : S.G.d W = S.G.d (select Sum.inr '' W) := by
    apply select_rank M.ranks hw
    intro v hv h
    funext j
    cases j with
    | inl j => exact congrFun hv.2 j
    | inr j => exact congrFun h j
  have hsub : select Sum.inr '' W ⊆ Z := by
    rintro _ ⟨v,hv,rfl⟩
    exact det v hv.1 (show select Sum.inl v ∈ Z by rw [hv.2]; exact H.zero (M.old hz))
  have le := he.trans_le (mono M.ranks (image_has (select_has H.alg _) hw) (M.old hz) hsub)
  have eq : S.G.d K = S.G.d (select Sum.inl '' K) := by
    apply select_rank M.ranks hk
    intro v hv h
    have r := (res_zero _ _ _ _).mp hv.2
    funext j
    cases j with
    | inl j => exact congrFun h j
    | inr j => exact (r j).trans ((congrArg (U 0) (congrFun h j)).trans (U 0).map_zero)
  have rev : Z ⊆ select Sum.inl '' K := by
    intro v hv
    refine ⟨Sum.elim v (U 0 ∘ v),⟨hzp ⟨hv,M.keepU 0 hz v hv⟩,?_⟩,rfl⟩
    exact (res_zero _ _ _ _).mpr (fun _ => rfl)
  by_contra ne
  have lt := M.ranks.strict (M.old hz) (image_has (select_has H.alg _) hk) rev (Ne.symm ne)
  exact lt.not_ge (eq.symm.trans_le ((M.vertical_le hp Sum.inl Sum.inr).trans le))

theorem Setup.avoids [Module ℚ V] (l : WithLinear D ℚ) : Avoids D (U 0) := by
  intro I J _ _ P Z hp hz i o det v hv he
  let f := select (V := V) (Sum.elim i o)
  let R := plus (f '' P) (rect Z Z)
  have hr : D.has R := ScalarMatrixRules.sum l
    (ScalarMatrixRules.map_image (select_has D _) hp)
    (D.cap (D.pull Sum.inl hz) (D.pull Sum.inr hz))
  have hs : rect Z Z ⊆ R := by
    intro w hw
    exact ⟨0,⟨0,H.zero (M.old hp),f.map_zero⟩,w,hw,zero_add _⟩
  have hzero : (0 : J → V) ∈ Z := H.zero (M.old hz)
  have hd : ∀ w ∈ R, w ∘ Sum.inl ∈ Z → w ∘ Sum.inr ∈ Z := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,z,hz',rfl⟩ h
    have input : select i x ∈ Z := by
      have hh : select i x + z ∘ Sum.inl ∈ Z := h
      simpa only [add_sub_cancel_right] using H.diff (M.old hz) hh hz'.1
    show select o x + z ∘ Sum.inr ∈ Z
    simpa only [zero_sub,sub_neg_eq_add] using H.diff (M.old hz)
      (det x hx input) (H.diff (M.old hz) hzero hz'.2)
  have hfv : f v ∈ R := ⟨_,⟨v,hv,rfl⟩,0,⟨hzero,hzero⟩,add_zero _⟩
  refine (M.quotient hr hz hs hd).subset ⟨f v,⟨hfv,?_⟩,rfl⟩
  exact (res_zero _ _ _ _).mpr fun j => congrFun he j

#print axioms Avoids.conjugate
#print axioms Setup.quotient
#print axioms Setup.avoids

end Graviterra.ScalarTable
end

end ScalarQuotientTest

section ScalarGeneric

/-!
# Graviterra — the specialization profile is independent of the orbit

The definition compares ranks in all finite one-operator tests.
Equality with a generic profile is membership in a single class.
Every orbit over the same ordinary action supplies the same profile.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V E I J K : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q q' : ℕ → E}
  {U U' : ℕ → V →+ V} {X Y Z : V →+ V}

def Agrees (S : Space V κ) (D : Old V) (X Y : V →+ V) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}, D.has P →
    ∀ (i o : J → I) (k : K → I), score S P i o k X = score S P i o k Y

theorem Agrees.refl (S : Space V κ) (D : Old V) (X : V →+ V) : Agrees S D X X :=
  fun {_ _ _} [_] [_] [_] {_} _ _ _ _ => rfl

theorem Agrees.symm (h : Agrees S D X Y) : Agrees S D Y X :=
  fun {_ _ _} [_] [_] [_] {_} hp i o k => (h hp i o k).symm

theorem Agrees.trans (h : Agrees S D X Y) (h' : Agrees S D Y Z) : Agrees S D X Z :=
  fun {_ _ _} [_] [_] [_] {_} hp i o k => (h hp i o k).trans (h' hp i o k)

theorem unique_reference (r : E → ℝ) (f : ℕ → E) (hf : Injective f)
    {a b h l : ℝ} (ha : ∀ s : Finset E, (∑ c ∈ s, |r c - a|) ≤ h)
    (hb : ∀ s : Finset E, (∑ c ∈ s, |r c - b|) ≤ l) : a = b := by
  classical
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt ((h + l) / |a - b|)
  let s := (Finset.range n).image f
  have hh : (∑ _c ∈ s, |a - b|) ≤ h + l := by
    apply le_trans _ (add_le_add (ha s) (hb s))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    rw [abs_sub_comm (r c) a]
    exact abs_sub_le _ _ _
  simp only [s,Finset.sum_const,nsmul_eq_mul,Finset.card_image_of_injective _ hf,
    Finset.card_range] at hh
  exact (not_lt_of_ge hh) ((div_lt_iff₀ pos).mp hn)

variable (M : Setup H D C q U)
include M

theorem Setup.agrees (N : Setup H D C q' U') : Agrees S D (U 0) (U' 0) := by
  intro I J K _ _ _ P hp i o k
  exact unique_reference (fun c => score S P i o k (C c)) q M.inj
    (M.errors i o k hp) (N.errors i o k hp)

/-- Equality with the generic profile can be checked using only finite
sums of ranks at ordinary parameters. -/
theorem Setup.numerical :
    Agrees S D (U 0) X ↔
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}, D.has P →
      ∀ (i o : J → I) (k : K → I) (s : Finset E),
        (∑ c ∈ s, |score S P i o k (C c) - score S P i o k X|) ≤ S.G.d (select i '' P) := by
  constructor
  · intro a I J K _ _ _ P hp i o k s
    rw [← a hp i o k]
    exact M.errors i o k hp s
  intro f I J K _ _ _ P hp i o k
  exact unique_reference (fun c => score S P i o k (C c)) q M.inj
    (M.errors i o k hp) (f hp i o k)

#print axioms unique_reference
#print axioms Setup.agrees
#print axioms Setup.numerical

end Graviterra.ScalarTable
end

end ScalarGeneric

section ScalarAvoidance

/-!
# Graviterra — absence of quotient coincidences determines every test rank

One old quotient supplies the exact kernel rank of the entire pencil.
A projection of that kernel uses a second old domain, so the same test
determines every finite response with hidden witnesses.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Set Function ScalarTerms ScalarTable Hat
variable {S : Hat.System} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {D : Old (Space S)} {P : Set (I → Space S)}
  {X Y : Space S →+ Space S} (i o : J → I) (k : K → I)
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)

structure Admissible (D : Old (Space S)) (X : Space S →+ Space S) : Prop where
  graph : (ambient S).alg.has (ScalarTerms.graph X)
  keep : Preserves D X
  avoids : Avoids D X

include hd cl

theorem kernel_formula (hp : D.has P) :
    ∃ Z : Set (J → Space S), D.has Z ∧
      ∀ X : Space S →+ Space S, Admissible D X →
        rank (part (residual i o X) P) = rank (restrictInput P i Z) - rank Z := by
  obtain ⟨Z,hz,det,onto⟩ := canonical i o hd cl hp
  refine ⟨_,hz,?_⟩
  intro X a
  have eq : part (residual i o X) (restrictInput P i Z) = part (residual i o X) P := by
    ext v
    refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
    intro h
    refine ⟨⟨h.1,a.avoids hp hz i o det v h.1 ?_⟩,h.2⟩
    exact funext ((res_zero _ _ _ _).mp h.2)
  have e := nullity (ranks S) (graph_residual i o a.graph) (hd (restrict_has i hp hz))
  rw [eq,onto X a.graph a.keep] at e
  exact eq_sub_of_add_eq' e.symm

variable (a : Admissible D X) (b : Admissible D Y)
include a b

theorem kernel_eq (hp : D.has P) :
    rank (part (residual i o X) P) = rank (part (residual i o Y) P) := by
  obtain ⟨_,_,h⟩ := kernel_formula i o hd cl hp
  exact (h X a).trans (h Y b).symm

theorem score_eq (hp : D.has P) :
    score (ranked S) P i o k X = score (ranked S) P i o k Y := by
  have hq : D.has (part (select k) P) :=
    D.cap hp (ScalarMatrixRules.map_preimage (select_has D k) (bot_has D))
  have he (T : Space S →+ Space S) (ht : (ambient S).alg.has (ScalarTerms.graph T)) :
      rank (part (residual i o T) P) = score (ranked S) P i o k T +
      rank (part (residual i o T) (part (select k) P)) := by
    have e : part (select k) (part (residual i o T) P) =
        part (residual i o T) (part (select k) P) := by ext; exact and_right_comm
    have n := nullity (ranks S) (select_has (ambient S).alg k)
      (part_has (graph_residual i o ht) (hd hp))
    rw [e] at n
    exact n
  have h : _ := he X a.graph
  rw [kernel_eq i o hd cl a b hp,kernel_eq i o hd cl a b hq,he Y b.graph] at h
  exact add_right_cancel h.symm

theorem agrees : Agrees (ranked S) D X Y :=
  fun {_ _ _} [_] [_] [_] {_} hp i o k => score_eq i o k hd cl a b hp

#print axioms kernel_formula
#print axioms kernel_eq
#print axioms score_eq
#print axioms agrees

end Graviterra.ScalarChain
end

end ScalarAvoidance

section ScalarIteration

/-!
# Graviterra — all power-column inequalities from a single kernel comparison

A column of length n+1 obeys n successive applications of X. On deleting
the last entry its rank is unchanged. The kernel bound for the adjacent
pairs shows that the deleted vertical fibre of the old predicate pays
for one more copy of this rank.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J]

abbrev Index (n : ℕ) (J : Type) := Fin (n+1) × J
def prev : Fin n × J → Index n J := fun p => (p.1.castSucc,p.2)
def next : Fin n × J → Index n J := fun p => (p.1.succ,p.2)
def first : J → Index n J := fun j => (0,j)
def last : J → Index n J := fun j => (Fin.last n,j)

def list (X : Space S →+ Space S) (P : Set (Index n J → Space S)) :=
  part (residual prev next X) P

def Density (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  ∀ {J : Type} [Fintype J] {P : Set (Index n J → Space S)}, D.has P →
    ((n : ℝ)+1) * rank (list X P) ≤ rank P

def Vertical (D : Old (Space S)) (X : Space S →+ Space S) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)}, D.has P →
    ∀ i o : J → I, rank (part (residual i o X) P) ≤ rank (part (select i) P)

theorem labeled (hx : (ambient S).alg.has (ScalarTerms.graph X))
    {P : Set (Index n J → Space S)} (hp : (ambient S).alg.has P) :
    (ambient S).alg.has (list X P) := part_has (graph_residual prev next hx) hp

omit [Fintype J] in
theorem split {x : Index (n+1) J → Space S}
    (hp : select prev x = 0) (hl : select last x = 0) : x = 0 := by
  funext ⟨i,j⟩
  induction i using Fin.lastCases with
  | last => exact congrFun hl j
  | cast i => exact congrFun hp (i,j)

variable {P : Set (Index (n+1) J → Space S)}
omit [Fintype J] in
theorem prefix_subset : select prev '' list X P ⊆ list X (select prev '' P) := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨⟨v,hv.1,rfl⟩,(res_zero _ _ _ _).mpr fun p =>
    (res_zero _ _ _ _).mp hv.2 (p.1.castSucc,p.2)⟩

theorem prefix_rank (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) : rank (list X P) ≤ rank (list X (select prev '' P)) := by
  have e : rank (list X P) = rank (select prev '' list X P) := by
    apply select_rank (ranks S) (labeled hx hp)
    intro v hv h
    apply split h
    funext j
    exact ((res_zero _ _ _ _).mp hv.2 (Fin.last n,j)).trans
      ((congrArg X (congrFun h (Fin.last n,j))).trans X.map_zero)
  exact e.trans_le (mono (ranks S)
    (image_has (select_has (ambient S).alg prev) (labeled hx hp))
    (labeled hx (image_has (select_has (ambient S).alg prev) hp)) prefix_subset)

theorem density (hd : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (h : Vertical D X) (n : ℕ) : Density D X n := by
  induction n with
  | zero =>
    intro J _ P hp
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact mono (ranks S) (labeled hx (hd hp)) (hd hp) (fun _ hv => hv.1)
  | succ n ih =>
    intro J _ P hp
    have pre := prefix_rank hx (hd hp)
    have prev_bound := ih (ScalarMatrixRules.map_image (select_has D prev) hp)
    have cost : rank (list X P) ≤ rank (part (select prev) P) := h hp prev next
    have null : rank P = rank (select prev '' P) + rank (part (select prev) P) :=
      nullity (ranks S) (select_has (ambient S).alg prev) (hd hp)
    have add := mul_le_mul_of_nonneg_left pre (show 0 ≤ (n : ℝ) + 1 by positivity)
    rw [Nat.cast_succ,add_mul,one_mul,null]
    exact add_le_add (add.trans prev_bound) cost

#print axioms split
#print axioms prefix_rank
#print axioms density

end Graviterra.ScalarIteration
end

end ScalarIteration

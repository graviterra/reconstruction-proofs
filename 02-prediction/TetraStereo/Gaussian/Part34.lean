module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import TetraStereo.Gaussian.Part06
public import TetraStereo.Gaussian.Part07
public import TetraStereo.Gaussian.Part08
public import TetraStereo.Gaussian.Part09
public import TetraStereo.Gaussian.Part19
public import TetraStereo.Gaussian.Part30
public import TetraStereo.Gaussian.Part32
public import TetraStereo.Gaussian.Part33

@[expose] public section

section MatrixSlotsSymmetry

/-!
# Graviterra — the row selections commute with both hidden generators

The commutation is exact at every stage, and hence on the whole
function quotient. Symmetry in the frame index is maintained by
using one and the same stage map on each component.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Hat Shear

lemma commute_lift {S : Hat.System} (A B : Operators S)
    (e : ∀ n, A n * B n = B n * A n) :
    liftEnd S A * liftEnd S B = liftEnd S B * liftEnd S A := by
  rw [← map_mul,← map_mul,show A * B = B * A from funext e]

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) (f : Family)

theorem operation_shear :
    operation I u hu f * shear I u hu = shear I u hu * operation I u hu f := by
  apply commute_lift
  intro n
  exact congrArg (repeatFrame I) (commutes_U (available n) (f n))

theorem operation_cuber :
    operation I u hu f * cuber I u hu = cuber I u hu * operation I u hu f := by
  apply commute_lift
  intro n
  exact congrArg (repeatFrame I) (commutes_L (available n) (f n))

#print axioms commute_lift
#print axioms operation_shear
#print axioms operation_cuber

end Graviterra.MatrixSlots

end
end MatrixSlotsSymmetry

section MatrixCutsBasis

/-!
# Graviterra — slices of a tensor change of basis

The suffix transformation can be taken first. At a fixed transformed
suffix, the remaining change of basis acts invertibly on the entire
prefix. This identifies the vanishing of a slice in either frame.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear

variable {N n m : ℕ}

theorem split_run (M : Mat N) (x : Coords N (n+m)) (p : Word n) (t : Word m) :
    run (n+m) M x (Fin.append p t) =
      run n M (fun r => run m M (fun s => x (Fin.append r s)) t) p := by
  rw [run_apply, ← Equiv.sum_comp (Fin.appendEquiv (α := Site) n m),
    Fintype.sum_prod_type, run_apply]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [run_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s _
  change tp (n+m) M (Fin.append p t) (Fin.append r s) * x (Fin.append r s) =
    tp n M p r * (tp m M t s * x (Fin.append r s))
  simp only [tp_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right, mul_assoc]

def slice (F : Frame N) (x : Stage N (n+m)) (t : Word m) : Coords N n :=
  fun p => run m F.dual (fun s => read N (n+m) x (Fin.append p s)) t

theorem slice_coords (F : Frame N) (x : Stage N (n+m)) (t : Word m) (p : Word n) :
    F.coords (n+m) x (Fin.append p t) = run n F.dual (slice F x t) p :=
  split_run F.dual (read N (n+m) x) p t

theorem slice_zero (F : Frame N) (x : Stage N (n+m)) (t : Word m) :
    (∀ p : Word n, F.coords (n+m) x (Fin.append p t) = 0) ↔ slice F x t = 0 := by
  constructor
  · intro h
    have z : run n F.dual (slice F x t) = 0 :=
      funext fun p => (slice_coords F x t p).symm.trans (h p)
    have e := congrArg (run n F.basis) z
    rwa [run_mul, F.right, run_one, map_zero] at e
  intro z p
  simp [slice_coords, z]

#print axioms split_run
#print axioms slice_zero

end Graviterra.MatrixCuts

end
end MatrixCutsBasis

section MatrixCutsSlices

/-!
# Graviterra — arbitrary prefix matrices preserve zero slices

Allow every matrix on the first N slots, including singular matrices.
All rows act independently of the suffix. Partial selections on words
are a special case.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear

variable {N m : ℕ} {A : AddMonoid.End (Stage N (N+m))}

def put {N m : ℕ} (p : Word N) (w : Word m) : Word m :=
  fun j => if hj : j.val < N then p ⟨j.val,hj⟩ else w j

theorem put_append (q p : Word N) (t : Word m) :
    put q (Fin.append p t) = Fin.append q t := by
  unfold put
  refine funext (Fin.addCases (fun i => ?_) (fun i => ?_))
  · rw [dite_eq_left (show (Fin.castAdd m i).val < N from i.isLt), Fin.append_left]
    rfl
  · rw [dite_eq_right (show ¬(Fin.natAdd N i).val < N by simp),
      Fin.append_right, Fin.append_right]

def MatrixAt {N m : ℕ} (h : N ≤ m) (T : AddMonoid.End (Stage N m)) : Prop :=
  ∃ M : Word N → Word N → R N, ∀ (x : Stage N m) (w : Word m),
    read N m (T x) w = ∑ q, M (fun i => w (Fin.castLE h i)) q *
      read N m x (fun j => if hj : j.val < N then q ⟨j.val,hj⟩ else w j)

theorem FirstAt.matrix {N m : ℕ} {T : AddMonoid.End (Stage N m)} {h : N ≤ m}
    (a : FirstAt h T) : MatrixAt h T := by
  classical
  obtain ⟨g, e⟩ := a
  refine ⟨fun p q => if g p = some q then 1 else 0, ?_⟩
  intro x w
  rw [e]
  cases hg : g (fun i => w (Fin.castLE h i)) <;> simp [hg, ite_mul]

def Block (A : AddMonoid.End (Stage N (N+m))) : Prop :=
  ∃ M : Word N → Word N → R N, ∀ x (p : Word N) (t : Word m),
    read N (N+m) (A x) (Fin.append p t) =
      ∑ q, M p q * read N (N+m) x (Fin.append q t)

theorem MatrixAt.block {h : N ≤ N+m} (a : MatrixAt h A) : Block A := by
  obtain ⟨M, e⟩ := a
  refine ⟨M, ?_⟩
  intro x p t
  have fst : (fun i => Fin.append p t (Fin.castLE h i)) = p :=
    funext (Fin.append_left' p t)
  rw [e, fst]
  exact Finset.sum_congr rfl fun q _ =>
    congrArg (fun w => M p q * read N (N+m) x w) (put_append q p t)

theorem Block.zero (a : Block A) (F : Frame N) (x : Stage N (N+m)) (t : Word m)
    (hx : slice F x t = 0) : slice F (A x) t = 0 := by
  obtain ⟨M,e⟩ := a
  funext p
  have h : slice F (A x) t p = ∑ q, M p q * slice F x t q := by
    simp only [slice, run_apply, e, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [h, hx]
  simp

#print axioms FirstAt.matrix
#print axioms MatrixAt.block
#print axioms Block.zero

end Graviterra.MatrixCuts

end
end MatrixCutsSlices

section MatrixCutsFinite

/-!
# Graviterra — finite boundary control for all prefix operators

Changing the first N slots costs at most the existing strip of
width 3N times the score gap. Use the ordered pair of words only to
establish this bound. Their common suffix identifies the slice.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear

variable {N m : ℕ}

theorem changes (p q : Word N) (t : Word m) :
    (changed (Fin.append p t) (Fin.append q t)).card ≤ N := by
  let s := Finset.univ.image (Fin.castAdd m : Fin N → Fin (N+m))
  have sub : changed (Fin.append p t) (Fin.append q t) ⊆ s := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j _
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · intro j h
      exact ((Finset.mem_filter.mp h).2 (by simp)).elim
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

theorem MatrixAt.safe {h : N ≤ m} {A : AddMonoid.End (Stage N m)} (a : MatrixAt h A)
    (F : Adapted N m) {x y : Stage N m} (hx : x ∈ F.upper) (hy : y ∈ F.upper)
    (e : F.record x = F.record y) : A (x-y) ∈ F.upper := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  intro w hw
  obtain ⟨⟨p,t⟩,rfl⟩ := (Fin.appendEquiv (α := Site) N k).surjective w
  change F.coords (N+k) (A (x-y)) (Fin.append p t) = 0
  change F.score.value (Fin.append p t) < F.threshold at hw
  refine (slice_zero F.toFrame (A (x-y)) t).mpr ?_ p
  apply a.block.zero F.toFrame (x-y) t
  apply (slice_zero F.toFrame (x-y) t).mp
  intro q
  have hv := F.score.value_le _ _ (changes p q t)
  exact F.safe_input hx hy e (hv.trans_lt (add_lt_add_left hw _))

#print axioms changes
#print axioms MatrixAt.safe

end Graviterra.MatrixCuts

end
end MatrixCutsFinite

section MatrixCutsHats

/-!
# Graviterra — arbitrary prefix matrices act on every weighted cut

Equal records imply equal output cosets. The negligible size of the
record then gives forward containment of the lifted cut, without
injectivity or a lower bound on the operator's rank.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear Filter Topology Hat

theorem maps_of_record {S : Hat.System} {J : Type} [Fintype J] (T : Operators S) (P : Label S J)
    {B : ℕ → Type} [∀ n, Finite (B n)] (f : ∀ n, (J → S.V n) → B n)
    (small : Tendsto (fun n => size (S.V n) (B n)) (along S) (𝓝 0))
    (record : ∀ n x y, x ∈ P n → y ∈ P n → f n x = f n y →
      tupleMap J (T n) (x-y) ∈ P n) :
    tupleMap J (liftEnd S T) '' hat P ⊆ hat P := by
  rintro _ ⟨_, ⟨g,hg,rfl⟩, rfl⟩
  let v : Bundle S J := fun n w => tupleMap J (T n) (g n w)
  change vector S J v ∈ hat P
  apply (mem_hat P v).mpr
  apply (tiny_range S (fun n w => f n (g n w)) small).observe
  intro n w z e
  rw [residue_eq]
  unfold v
  rw [← map_sub]
  exact record _ _ _ (hg n w) (hg n z) e

theorem frame {I : Type} [Fintype I] [Nonempty I] (F : Cuts I) (J : Type)
    [Fintype J] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (T : (n : ℕ) → AddMonoid.End (Core n))
    (h : ∀ n h, MatrixAt (N := depth n) (m := slots n) h (T n)) :
    tupleMap J (liftEnd (gaussian I u hu) (fun n => repeatFrame I (T n))) ''
      hat (frameCut F J u hu) ⊆ hat (frameCut F J u hu) := by
  refine maps_of_record _ (frameCut F J u hu) (reports F J) (reports_tiny F J u hu) ?_
  intro n x y hx hy e j i
  exact (h n (room n)).safe (F n i) (hx j i) (hy j i) (congrFun (congrFun e j) i)

#print axioms maps_of_record
#print axioms frame

end Graviterra.MatrixCuts

end
end MatrixCutsHats

section MatrixCuts

/-!
# Graviterra — the full prefix matrix algebra preserves the Gaussian diagram

Repeat the same matrix on each frame at a given stage. This commutes
with all selectors. Preservation of the coded cuts then propagates
through the completed diagram. Partial prefix selections suffice
for the individual matrix units.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear Hat ScalarTable

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (Gaussian.V I u hu)]
  (T : (n : ℕ) → AddMonoid.End (Core n))

theorem preserve_matrix
    (h : ∀ n h, MatrixAt (N := depth n) (m := slots n) h (T n)) :
    Preserves (Gaussian.observed I u hu)
      (liftEnd (Gaussian.model I u hu) (fun n => repeatFrame I (T n))) := by
  apply ScalarGenerated.keeps (Gaussian.data u hu (Gaussian.codes I)) (has_graph _ _)
  rintro (a|e) v hv
  · exact (frame (Gaussian.codes I a) Unit u hu T h) ⟨v,hv,rfl⟩
  exact (Gaussian.frame_commute u hu e T (v false)).trans (congrArg _ hv)

theorem preserve
    (h : ∀ n h, FirstAt (N := depth n) (m := slots n) h (T n)) :
    Preserves (Gaussian.observed I u hu)
      (liftEnd (Gaussian.model I u hu) (fun n => repeatFrame I (T n))) :=
  preserve_matrix I u hu T fun n h₁ => (h n h₁).matrix

#print axioms preserve_matrix
#print axioms preserve

end Graviterra.MatrixCuts

end
end MatrixCuts

section ProbabilityMaskGaussian

/-!
# Graviterra — the sharp uncertainty interval on the original Gaussian vectors

The prefix operations preserve every selected old label, even if the
diagram includes every component selector and every adapted basis.
The actual shear supplies the third action. No new copies are added.
-/

noncomputable section
namespace Graviterra.Gaussian
open Set Function Hat Shear ScalarTerms ScalarTable ProbabilityMask
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)] {D : Old (V I u hu)}

theorem maximal_selection (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)] :
    Selection (observed I u hu) :=
  ⟨fun {_} [_] {_} hp => hp,(contains_observed I u hu).linear,
    (contains_observed I u hu).rankClosed⟩

theorem uniform_shear (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ Filter.atTop) : ProbabilityMask.uniform (shear I u hu) :=
  fun f => (MatrixSlots.operation_shear I u hu f).symm

namespace Selection

variable (s : Selection D)
include s

theorem keep_prefix (f : MatrixSlots.Family) : Preserves D (MatrixSlots.operation I u hu f) :=
  fun {_} [_] {_} hp => MatrixCuts.preserve I u hu (MatrixSlots.single f)
    (MatrixSlots.first_single f) (s.sub hp)

theorem family {A B : Region} {a : ℝ} (ha : a ∈ RealDegree.Bracket.rangeA)
    (d : Partition A B a (5/6-a)) :
    ProbabilityMask.Fits D a (ProbabilityMask.action A B (shear I u hu)) := by
  have h := parametric s.ctx.inside s.linear s.closed s.keep_prefix s.admissible_shear
    (uniform_shear I u hu) (shear_bijective I u hu) ha d
  exact ⟨⟨h.bij,h.graph,h.preserves,h.grid_eq⟩,h.rate_eq,h.curve_eq⟩

theorem interval : ProbabilityMask.Exact D := by
  apply exact_of_family s.ctx.inside s.linear s.closed s.admissible_shear
  intro a ha
  obtain ⟨A,B,d⟩ := ProbabilityMask.realize (show 0 ≤ a by linarith only [ha.1])
    (show 0 ≤ 5/6-a by linarith only [ha.2]) (by linarith only)
  exact ⟨_,s.family ha d⟩

end Selection

namespace Seven
variable (u hu)

theorem rates :
    let _ := scalars Γ u hu
    ProbabilityMask.Exact (observed Γ u hu) := by
  let _ := scalars Γ u hu
  exact (maximal_selection Γ u hu).interval

#print axioms maximal_selection
#print axioms uniform_shear
#print axioms Selection.keep_prefix
#print axioms Selection.family
#print axioms Selection.interval
#print axioms rates

end Seven
end Graviterra.Gaussian
end

end ProbabilityMaskGaussian

section ProbabilityMaskLink

/-!
# Graviterra — isomorphisms of corners inside a chosen ring of maps

The witnesses vanish off the specified corners. Their sums therefore
remain mutual inverses on the sums of orthogonal corners.
-/

namespace Graviterra.ProbabilityMask
variable {R : Type} [Ring R] {D : Subring R} {p q r s f g u v : R}

def Separate (p q : R) := p*q = 0 ∧ q*p = 0

structure Pair (D : Subring R) (p q f g : R) : Prop where
  f_mem : f ∈ D
  g_mem : g ∈ D
  fg : f*g = q
  gf : g*f = p
  fp : f*p = f
  gq : g*q = g

def Link (D : Subring R) (p q : R) := ∃ f g, Pair D p q f g

namespace Pair

theorem symm (h : Pair D p q f g) : Pair D q p g f :=
  ⟨h.g_mem,h.f_mem,h.gf,h.fg,h.gq,h.fp⟩

theorem qf (h : Pair D p q f g) : q*f = f := by
  rw [← h.fg,mul_assoc,h.gf,h.fp]

theorem pg (h : Pair D p q f g) : p*g = g := h.symm.qf

theorem trans (h : Pair D p q f g) (k : Pair D q r u v) : Pair D p r (u*f) (g*v) := by
  refine ⟨D.mul_mem k.f_mem h.f_mem,D.mul_mem h.g_mem k.g_mem,?_,?_,?_,?_⟩
  · rw [mul_assoc,← mul_assoc f,h.fg,k.pg,k.fg]
  · rw [mul_assoc,← mul_assoc v,k.gf,h.qf,h.gf]
  · rw [mul_assoc,h.fp]
  rw [mul_assoc,k.gq]

theorem cross (h : Pair D p q f g) (k : Pair D r s u v) (e : p*r = 0) : f*v = 0 := by
  calc
    f*v = f*p*(r*v) := by rw [h.fp,k.pg]
    _ = 0 := by rw [mul_assoc,← mul_assoc p,e,zero_mul,mul_zero]

theorem sum (h : Pair D p q f g) (k : Pair D r s u v)
    (a : Separate p r) (b : Separate q s) : Pair D (p+r) (q+s) (f+u) (g+v) := by
  refine ⟨D.add_mem h.f_mem k.f_mem,D.add_mem h.g_mem k.g_mem,?_,?_,?_,?_⟩
  · rw [add_mul,mul_add,mul_add,h.fg,k.fg,h.cross k a.1,k.cross h a.2,add_zero,zero_add]
  · rw [add_mul,mul_add,mul_add,h.gf,k.gf,h.symm.cross k.symm b.1,k.symm.cross h.symm b.2,
      add_zero,zero_add]
  · have m : f*r = 0 := by rw [← h.fp,mul_assoc,a.1,mul_zero]
    have n : u*p = 0 := by rw [← k.fp,mul_assoc,a.2,mul_zero]
    rw [add_mul,mul_add,mul_add,h.fp,k.fp,m,n,add_zero,zero_add]
  have m : g*s = 0 := by rw [← h.gq,mul_assoc,b.1,mul_zero]
  have n : v*q = 0 := by rw [← k.gq,mul_assoc,b.2,mul_zero]
  rw [add_mul,mul_add,mul_add,h.gq,k.gq,m,n,add_zero,zero_add]

end Pair

namespace Link

theorem refl (h : p ∈ D) (e : p*p = p) : Link D p p := ⟨p,p,h,h,e,e,e,e⟩

theorem symm (h : Link D p q) : Link D q p := by
  obtain ⟨f,g,h⟩ := h
  exact ⟨g,f,h.symm⟩

theorem trans (h : Link D p q) (k : Link D q r) : Link D p r := by
  obtain ⟨_,_,a⟩ := h
  obtain ⟨_,_,b⟩ := k
  exact ⟨_,_,a.trans b⟩

theorem sum (h : Link D p q) (k : Link D r s) (a : Separate p r) (b : Separate q s) :
    Link D (p+r) (q+s) := by
  obtain ⟨_,_,x⟩ := h
  obtain ⟨_,_,y⟩ := k
  exact ⟨_,_,x.sum y a b⟩

#print axioms Pair.qf
#print axioms Pair.trans
#print axioms Pair.cross
#print axioms Pair.sum
#print axioms refl
#print axioms symm
#print axioms trans
#print axioms sum

end Link
end Graviterra.ProbabilityMask

end ProbabilityMaskLink

section ProbabilityMaskAbsorb

/-!
# Graviterra — absorbing an equivalent orthogonal part

The two inclusions and projections of a self-doubling commute with the
chosen idempotent. One copy fills its former support and the other
fills an equivalent disjoint support.
-/

namespace Graviterra.ProbabilityMask
variable {R : Type} [Ring R] {D : Subring R} {p q r s f g u v : R}

def Doubles (D : Subring R) (p : R) :=
  ∃ r s, r+s = p ∧ Separate r s ∧ Link D p r ∧ Link D p s

theorem corner (hp : p ∈ D) (pp : p*p = p) (hf : f ∈ D) (hg : g ∈ D) (gf : g*f = 1) :
    Pair D p (f*p*g) (f*p) (p*g) := by
  refine ⟨D.mul_mem hf hp,D.mul_mem hp hg,?_,?_,?_,?_⟩
  · rw [← mul_assoc,mul_assoc f p p,pp]
  · rw [mul_assoc,← mul_assoc g,gf,one_mul,pp]
  · rw [mul_assoc,pp]
  rw [mul_assoc,← mul_assoc g,← mul_assoc g,gf,one_mul,← mul_assoc,pp]

theorem orthogonal (h : g*u = 0) (f v p : R) : f*p*g*(u*p*v) = 0 := by
  rw [mul_assoc,← mul_assoc g,← mul_assoc g,h,zero_mul,zero_mul,mul_zero]

theorem double (hp : p ∈ D) (pp : p*p = p)
    (hf : f ∈ D) (hg : g ∈ D) (hu : u ∈ D) (hv : v ∈ D)
    (gf : g*f = 1) (vu : v*u = 1) (gu : g*u = 0) (vf : v*f = 0) (e : f*g+u*v = 1)
    (l : f*p = p*f) (r : u*p = p*u) : Doubles D p := by
  refine ⟨f*p*g,u*p*v,?_,⟨orthogonal gu _ _ _,orthogonal vf _ _ _⟩,
    ⟨_,_,corner hp pp hf hg gf⟩,⟨_,_,corner hp pp hu hv vu⟩⟩
  rw [l,r,mul_assoc,mul_assoc,← mul_add,e,mul_one]

theorem Doubles.absorb (h : Doubles D p) (e : Link D p q) (d : Separate p q) : Link D p (p+q) := by
  obtain ⟨r,s,eq,a,x,y⟩ := h
  exact eq ▸ (x.symm.sum (y.symm.trans e) a d)

theorem Separate.left (h : Separate p r) (k : Separate q r) : Separate (p+q) r := by
  constructor
  · rw [add_mul,h.1,k.1,zero_add]
  rw [mul_add,h.2,k.2,zero_add]

theorem Separate.symm (h : Separate p q) : Separate q p := ⟨h.2,h.1⟩

theorem Doubles.enlarge (h : Doubles D p) (e : Link D p q) (d : Separate p q)
    (r₀ : Link D r r) (a : Separate p r) (b : Separate q r) :
    Link D (p+r) (p+r+q) := by
  rw [add_right_comm p r q]
  exact (h.absorb e d).sum r₀ a (a.left b)

#print axioms corner
#print axioms orthogonal
#print axioms double
#print axioms Doubles.absorb
#print axioms Separate.left
#print axioms Doubles.enlarge

end Graviterra.ProbabilityMask

end ProbabilityMaskAbsorb

section ProbabilityMaskAssembly

/-!
# Graviterra — assembling local isomorphisms into one simultaneous similarity

An arbitrary family of equations can be imposed. On each part the two
actions must agree there with a common action commuting with the local
witnesses. Orthogonal sums then give one intertwiner and its inverse.
-/

namespace Graviterra.ProbabilityMask
variable {R : Type} [Ring R] {D : Subring R} {p q r s f g x y t : R}

theorem Pair.move (h : Pair D p q f g) (l : p*x = t*p) (m : y*q = t*q)
    (c : f*t = t*f) : f*x = y*f := by
  calc
    f*x = f*(p*x) := by rw [← mul_assoc,h.fp]
    _ = t*f := by rw [l,← mul_assoc,c,mul_assoc,h.fp]
    _ = t*q*f := by rw [mul_assoc,h.qf]
    _ = y*f := by rw [← m,mul_assoc,h.qf]

variable {K : Type} {X Y : K → R}

def Joins (D : Subring R) (X Y : K → R) (p q : R) :=
  ∃ f g, Pair D p q f g ∧ ∀ i, f * X i = Y i * f

theorem Link.joins (h : Link D p q) (T : K → R) (l : ∀ i, p * X i = T i * p)
    (m : ∀ i, Y i * q = T i * q) (c : ∀ f ∈ D, ∀ i, f * T i = T i * f) :
    Joins D X Y p q := by
  obtain ⟨f,g,h⟩ := h
  exact ⟨f,g,h,fun i => h.move (l i) (m i) (c f h.f_mem i)⟩

theorem Joins.sum (h : Joins D X Y p q) (k : Joins D X Y r s)
    (a : Separate p r) (b : Separate q s) : Joins D X Y (p+r) (q+s) := by
  obtain ⟨f,g,x,e⟩ := h
  obtain ⟨u,v,y,m⟩ := k
  refine ⟨_,_,x.sum y a b,fun i => ?_⟩
  rw [add_mul,mul_add,e,m]

theorem Joins.global (h : Joins D X Y p q) (a : p = 1) (b : q = 1) :
    ∃ f ∈ D, ∃ g ∈ D, f*g = 1 ∧ g*f = 1 ∧ ∀ i, f * X i = Y i * f := by
  obtain ⟨f,g,x,e⟩ := h
  exact ⟨f,x.f_mem,g,x.g_mem,x.fg.trans b,x.gf.trans a,e⟩

#print axioms Pair.move
#print axioms Link.joins
#print axioms Joins.sum
#print axioms Joins.global

end Graviterra.ProbabilityMask

end ProbabilityMaskAssembly

section ProbabilityMaskDouble

/-!
# Graviterra — doubling arithmetic projections inside a preserver ring

Fix any family of additive maps. Keep every arithmetic predicate stable
under all of them. The ring of maps preserving these predicates contains
the original family and both directions of the arithmetic doubling.
-/

noncomputable section
namespace Graviterra.ProbabilityMask

open Set Function Hat
variable {S : Hat.System} {L : Type} (G : L → AddMonoid.End (Space S))

def ringOf : Subring (AddMonoid.End (Space S)) where
  carrier := {T | ∀ {J : Type} [Fintype J] {P : Set (J → Space S)}, (ambient S).alg.has P →
    (∀ i, ∀ v ∈ P, G i ∘ v ∈ P) → ∀ v ∈ P, T ∘ v ∈ P}
  one_mem' := fun {_} [_] {_} _ _ _ h => h
  mul_mem' := fun {_} {_} h k {_} [_] {_} hp a v hv => h hp a _ (k hp a v hv)
  zero_mem' := fun {_} [_] {_} hp _ _ _ => (ambient S).zero hp
  add_mem' := by
    intro X Y x y J _ P hp a v hv
    have z := (ambient S).diff hp (x hp a v hv) ((ambient S).diff hp ((ambient S).zero hp)
      (y hp a v hv))
    rw [zero_sub,sub_neg_eq_add] at z
    exact z
  neg_mem' := by
    intro X x J _ P hp a v hv
    have z := (ambient S).diff hp ((ambient S).zero hp) (x hp a v hv)
    rw [zero_sub] at z
    exact z

theorem generator (i : L) : G i ∈ ringOf G :=
  fun {_} [_] {_} _ a => a i

theorem commutes {X T : AddMonoid.End (Space S)} (h : X ∈ ringOf G)
    (ht : (ambient S).alg.has (ScalarTerms.graph T)) (g : ∀ i, Commute T (G i)) : X*T = T*X := by
  apply AddMonoidHom.ext
  intro x
  have s (i) : ∀ v ∈ ScalarTerms.graph T, G i ∘ v ∈ ScalarTerms.graph T := by
    intro v hv
    exact (DFunLike.congr_fun (g i).eq _).trans (congrArg (G i) hv)
  exact (h ht s (ScalarLift.pair x (T x)) rfl).symm

theorem doubles [Module ℚ (Space S)] {p : AddMonoid.End (Space S)}
    (hp : p ∈ ringOf G) (pp : p*p = p)
    (h : (ambient S).alg.has (ScalarTerms.graph p)) : Doubles (ringOf G) p := by
  obtain ⟨e,he,eg⟩ := double_graphs S
  let f : AddMonoid.End (Space S) := (e.symm.toLinearMap.comp (LinearMap.inl ℚ _ _)).toAddMonoidHom
  let w : AddMonoid.End (Space S) := (e.symm.toLinearMap.comp (LinearMap.inr ℚ _ _)).toAddMonoidHom
  let g : AddMonoid.End (Space S) := ((LinearMap.fst ℚ _ _).comp e.toLinearMap).toAddMonoidHom
  let v : AddMonoid.End (Space S) := ((LinearMap.snd ℚ _ _).comp e.toLinearMap).toAddMonoidHom
  have hf (x) : e (f x) = (x,0) := e.apply_symm_apply _
  have hw (x) : e (w x) = (0,x) := e.apply_symm_apply _
  have a : f ∈ ringOf G := by
    intro J _ P q _ x hx
    apply (he q _).mpr
    rw [← comp_assoc,show e ∘ f = fun x => (x,0) from funext hf]
    exact ⟨hx,(ambient S).zero q⟩
  have b : w ∈ ringOf G := by
    intro J _ P q _ x hx
    apply (he q _).mpr
    rw [← comp_assoc,show e ∘ w = fun x => (0,x) from funext hw]
    exact ⟨(ambient S).zero q,hx⟩
  have c : g ∈ ringOf G := fun {_} [_] {_} q _ x hx => ((he q x).mp hx).1
  have d : v ∈ ringOf G := fun {_} [_] {_} q _ x hx => ((he q x).mp hx).2
  refine double hp pp a c b d (AddMonoidHom.ext fun x => congrArg Prod.fst (hf x))
    (AddMonoidHom.ext fun x => congrArg Prod.snd (hw x))
    (AddMonoidHom.ext fun x => congrArg Prod.fst (hw x))
    (AddMonoidHom.ext fun x => congrArg Prod.snd (hf x)) ?_ ?_ ?_
  · apply AddMonoidHom.ext
    intro x
    apply e.injective
    change e (f (g x) + w (v x)) = e x
    rw [map_add,hf,hw]
    exact Prod.ext (add_zero (g x)) (zero_add (v x))
  · apply AddMonoidHom.ext
    intro x
    apply e.injective
    change e (f (p x)) = e (p (f x))
    rw [hf,eg p h,hf]
    exact Prod.ext rfl (AddMonoidHom.map_zero p).symm
  apply AddMonoidHom.ext
  intro x
  apply e.injective
  change e (w (p x)) = e (p (w x))
  rw [hw,eg p h,hw]
  exact Prod.ext (AddMonoidHom.map_zero p).symm rfl

#print axioms generator
#print axioms commutes
#print axioms doubles

end Graviterra.ProbabilityMask
end

end ProbabilityMaskDouble

section ProbabilityMaskEqual

/-!
# Graviterra — equivalence of equal-size regions

The maps implementing the equivalence are partial prefix reindexings.
Every region is also equivalent to two copies of itself in the ring
that preserves every stable arithmetic predicate.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter
variable {V : Type} [DecidableEq V] {P Q : Finset V}

theorem opposite (e : P ≃ Q) (x : V) :
    (move e x).bind (move e.symm) = if x ∈ P then some x else none := by
  by_cases h : x ∈ P
  · have b := (e ⟨x,h⟩).property
    simp [move,h,b]
  simp [move,h]

theorem support (e : P ≃ Q) (x : V) :
    (move e x).bind (fun y => if y ∈ Q then some y else none) = move e x := by
  by_cases h : x ∈ P
  · have b := (e ⟨x,h⟩).property
    simp [move,h,b]
  simp [move,h]

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop) {A B C : Region}
local notation "S" => gaussian I u hu
local notation "op" => operation I u hu
local notation "π₀" => proj I u hu

abbrev ring := ringOf (operation I u hu)

def Linked (A B : Region) : Prop := Link (ring I u hu) (π₀ A) (π₀ B)

theorem proj_mem (A : Region) : π₀ A ∈ ring I u hu := generator _ _

theorem idempotent (A : Region) : π₀ A * π₀ A = π₀ A :=
  inside I u hu (fun _ => Finset.Subset.refl _)

theorem distinct (d : ∀ n, Disjoint (A n) (B n)) : Separate (π₀ A) (π₀ B) :=
  ⟨outside I u hu d,outside I u hu (fun n => (d n).symm)⟩

theorem equal (e : ∀ n, (A n).card = (B n).card) : Linked I u hu A B := by
  let f (n) := Classical.choice (match_card (e n))
  let l : Family := fun n => move (f n)
  let r : Family := fun n => move (f n).symm
  refine ⟨op r,op l,generator _ _,generator _ _,?_,?_,?_,?_⟩
  · rw [operation_mul,proj]
    congr 1
    funext n p
    exact opposite (f n).symm p
  · rw [operation_mul,proj]
    congr 1
    funext n p
    exact opposite (f n) p
  · rw [proj,operation_mul]
    congr 1
    funext n p
    exact support (f n).symm p
  rw [proj,operation_mul]
  congr 1
  funext n p
  exact support (f n) p

theorem repeatable [Module ℚ (Space (gaussian I u hu))] (A : Region) :
    Doubles (ring I u hu) (π₀ A) :=
  doubles _ (proj_mem I u hu A) (idempotent I u hu A) (has I u hu A)

theorem Linked.self (A : Region) : Linked I u hu A A :=
  Link.refl (proj_mem I u hu A) (idempotent I u hu A)

variable {I u hu}
theorem Linked.reverse (a : Linked I u hu A B) : Linked I u hu B A := Link.symm a
theorem Linked.concat (a : Linked I u hu A B) (b : Linked I u hu B C) : Linked I u hu A C :=
  Link.trans a b

#print axioms opposite
#print axioms support
#print axioms proj_mem
#print axioms idempotent
#print axioms distinct
#print axioms equal
#print axioms repeatable
#print axioms Linked.self
#print axioms Linked.reverse
#print axioms Linked.concat

end Graviterra.ProbabilityMask
end

end ProbabilityMaskEqual

section ProbabilityMaskExpand

/-!
# Graviterra — every bounded change of multiplicity preserves the vector model

At each step duplicate at most the number of rows already present. A
finite sequence of such changes handles arbitrary bounded ratios, even
if the ratio changes with depth.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter

variable {V : Type} [DecidableEq V] {P Q : Finset V}

theorem split_le (h : Q.card ≤ P.card) :
    ∃ T R, T ∪ R = P ∧ Disjoint T R ∧ T.card = Q.card := by
  obtain ⟨T,ht,e⟩ := Finset.exists_subset_card_eq h
  exact ⟨T,P \ T,Finset.union_sdiff_of_subset ht,Finset.disjoint_sdiff,e⟩

theorem split_step {k : ℕ} (l : P.card ≤ Q.card) (h : Q.card ≤ (k+2) * P.card) :
    ∃ T R, T ∪ R = Q ∧ Disjoint T R ∧ R.card ≤ T.card ∧
      P.card ≤ T.card ∧ T.card ≤ (k+1)*P.card := by
  let m := max P.card (Q.card-P.card)
  obtain ⟨T,ht,e⟩ := Finset.exists_subset_card_eq (show m ≤ Q.card from
    max_le l (Nat.sub_le _ _))
  refine ⟨T,Q \ T,Finset.union_sdiff_of_subset ht,Finset.disjoint_sdiff,?_⟩
  rw [Finset.card_sdiff_of_subset ht,e]
  unfold m
  rw [Nat.succ_mul] at h
  have a : P.card ≤ (k+1)*P.card := Nat.le_mul_of_pos_left P.card (Nat.succ_pos _)
  omega

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop) [Module ℚ (Space (gaussian I u hu))]
  {A B : Region}

theorem absorb (d : ∀ n, Disjoint (A n) (B n)) (h : ∀ n, (B n).card ≤ (A n).card) :
    Linked I u hu A (fun n => A n ∪ B n) := by
  choose T R e dis sz using fun n => split_le (h n)
  have a (n) : T n ⊆ A n := (e n) ▸ Finset.subset_union_left
  have b (n) : R n ⊆ A n := (e n) ▸ Finset.subset_union_right
  have c := (repeatable I u hu T).enlarge (equal I u hu sz)
    (distinct I u hu (fun n => (d n).mono_left (a n)))
    (Linked.self I u hu R) (distinct I u hu dis)
    (distinct I u hu (fun n => (d n).symm.mono_right (b n)))
  rw [← plus I u hu dis,show (fun n => T n ∪ R n) = A from funext e,← plus I u hu d] at c
  exact c

theorem bounded_ratio (k : ℕ) (l : ∀ n, (A n).card ≤ (B n).card)
    (h : ∀ n, (B n).card ≤ (k+1)*(A n).card) : Linked I u hu A B := by
  induction k generalizing B with
  | zero =>
    apply equal
    intro n
    exact le_antisymm (l n) (by simpa using h n)
  | succ k ih =>
    choose T R e dis sz lo hi using fun n => split_step (k := k) (l n) (h n)
    have a := absorb I u hu dis sz
    rw [show (fun n => T n ∪ R n) = B from funext e] at a
    exact (ih lo hi).concat a

#print axioms split_le
#print axioms split_step
#print axioms absorb
#print axioms bounded_ratio

end Graviterra.ProbabilityMask
end

end ProbabilityMaskExpand

section ProbabilityMaskCompare

/-!
# Graviterra — the vector equivalence class of a positive part

Only a bounded ratio along the given ultrafilter is needed. In particular,
all regions of positive limiting proportion are equivalent. Every region
of proportion zero acts as the zero projection.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter MatrixSlots
open scoped Topology

variable {A B : Region} {a b : ℝ} {u : Ultrafilter ℕ}

def portionAt (u : Ultrafilter ℕ) (A : Region) (a : ℝ) : Prop :=
  Tendsto (fun n => ((A n).card : ℝ) / 2^(depth n)) (u : Filter ℕ) (𝓝 a)

theorem ratio (p : portionAt u A a) (ha : 0 < a) (B : Region) :
    ∃ k : ℕ, ∀ᶠ n in u, (B n).card ≤ (k+1)*(A n).card := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/a)
  have h : 1 < ((k:ℝ)+1)*a := ((div_lt_iff₀ ha).mp hk).trans_le
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le)
  have t := (tendsto_const_nhds (x := (k:ℝ)+1)).mul p
  refine ⟨k,?_⟩
  filter_upwards [t.eventually (Ioi_mem_nhds h)] with n hn
  change 1 < ((k:ℝ)+1)*(((A n).card : ℝ)/2^(depth n)) at hn
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at hn
  have ub := Finset.card_le_univ (B n)
  rw [bits_card] at ub
  exact le_trans ub (by exact_mod_cast hn.le)

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop) [Module ℚ (Space (gaussian I u hu))]

theorem increasing (p : portionAt u A a) (ha : 0 < a)
    (h : ∀ᶠ n in u, (A n).card ≤ (B n).card) : Linked I u hu A B := by
  obtain ⟨k,hk⟩ := ratio p ha B
  let C : Region := fun n =>
    if (A n).card ≤ (B n).card ∧ (B n).card ≤ (k+1)*(A n).card then B n else A n
  have e : ∀ᶠ n in u, C n = B n := (h.and hk).mono fun _ t => ite_eq_left t
  have l (n) : (A n).card ≤ (C n).card := by
    unfold C
    split
    · rename_i l
      exact l.1
    exact le_rfl
  have r (n) : (C n).card ≤ (k+1)*(A n).card := by
    unfold C
    split
    · rename_i l
      exact l.2
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold Linked
  rw [← agree I u hu e]
  exact bounded_ratio I u hu k l r

theorem positive (p : portionAt u A a) (q : portionAt u B b) (ha : 0 < a) (hb : 0 < b) :
    Linked I u hu A B := by
  have e : (∀ᶠ n in u, (A n).card ≤ (B n).card) ∨ (∀ᶠ n in u, (B n).card ≤ (A n).card) :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  rcases e with l|l
  · exact increasing I u hu p ha l
  exact (increasing I u hu q hb l).reverse

omit [Module ℚ (Space (gaussian I u hu))] in
theorem vanish (p : portionAt u A 0) : proj I u hu A = 0 := by
  apply (liftEnd_zero_iff _ _).mpr
  apply p.congr
  intro n
  exact ((repeat_size I (slotMap (available n) (MatrixSlots.select (A n)))).trans
    (project_size (available n) (A n))).symm

theorem equivalent (p : portionAt u A a) (q : portionAt u B b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : a = 0 ↔ b = 0) : Linked I u hu A B := by
  rcases ha.eq_or_lt with l|l
  · have t := e.mp l.symm
    subst a b
    unfold Linked
    rw [vanish I u hu p,vanish I u hu q]
    exact Link.refl (Subring.zero_mem (ring I u hu)) rfl
  exact positive I u hu p q l (hb.lt_of_ne (Ne.symm (mt e.mpr l.ne')))

#print axioms ratio
#print axioms increasing
#print axioms positive
#print axioms vanish
#print axioms equivalent

end Graviterra.ProbabilityMask
end

end ProbabilityMaskCompare

section ProbabilityMaskTransport

/-!
# Graviterra — simultaneous transport under a change of proportions

One unit of the ring preserving all stable arithmetic predicates
intertwines the three-part actions for the entire given list.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {A B C F : Region}
  {K : Type} (X Y Z : K → AddMonoid.End (Space (gaussian I u hu)))
local notation "S" => gaussian I u hu
local notation "E" => ring I u hu
local notation "π₀" => proj I u hu
local notation "M" => fun i => mix A B (X i) (Y i) (Z i)
local notation "N" => fun i => mix C F (X i) (Y i) (Z i)

def common (T : AddMonoid.End (Space S)) : Prop :=
  (ambient S).alg.has (ScalarTerms.graph T) ∧ uniform T

theorem unit_transport
    (x : ∀ i, common (X i)) (y : ∀ i, common (Y i)) (z : ∀ i, common (Z i))
    (d : ∀ n, Disjoint (A n) (B n)) (e : ∀ n, Disjoint (C n) (F n))
    (l : Linked I u hu A C) (m : Linked I u hu B F) (r : Linked I u hu (rest A B) (rest C F)) :
    ∃ f ∈ E, ∃ g ∈ E, f*g = 1 ∧ g*f = 1 ∧ ∀ i,
      f * mix A B (X i) (Y i) (Z i) = mix C F (X i) (Y i) (Z i) * f := by
  have step (i) (P : Region) : π₀ P * mix A B (X i) (Y i) (Z i) =
      mix A B (X i) (Y i) (Z i) * π₀ P :=
    (diagonal (x i).2 (y i).2 (z i).2 A B P).eq.symm
  have a : Joins E M N (π₀ A) (π₀ C) :=
    Link.joins l X (fun i => (step i A).trans (restrict_left d _ _ _))
      (fun _ => restrict_left e _ _ _) (fun _ h i => commutes _ h (x i).1 (x i).2)
  have b : Joins E M N (π₀ B) (π₀ F) :=
    Link.joins m Y (fun i => (step i B).trans (restrict_middle d _ _ _))
      (fun _ => restrict_middle e _ _ _) (fun _ h i => commutes _ h (y i).1 (y i).2)
  have c : Joins E M N (π₀ (rest A B)) (π₀ (rest C F)) :=
    Link.joins r Z (fun i => (step i _).trans (restrict_right _ _ _ _ _))
      (fun _ => restrict_right _ _ _ _ _) (fun _ h i => commutes _ h (z i).1 (z i).2)
  have ab := a.sum b (distinct _ _ _ d) (distinct _ _ _ e)
  have abc := ab.sum c
    ((distinct _ _ _ (left_rest A B)).left (distinct _ _ _ (right_rest A B)))
    ((distinct _ _ _ (left_rest C F)).left (distinct _ _ _ (right_rest C F)))
  exact abc.global (total I u hu d) (total I u hu e)

#print axioms unit_transport

end Graviterra.ProbabilityMask
end

end ProbabilityMaskTransport

section ProbabilityMaskSimilarity

/-!
# Graviterra — a single relabeling for every common action

A relabeling for two partitions with the same support works for every
triple of arithmetic actions commuting with the prefix selectors. It
fixes every arithmetic predicate stable under all of these selectors.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter ScalarTable ScalarTerms

variable {a b c d : ℝ} {A B C F : Region} {u : Ultrafilter ℕ}

theorem Partition.remainder (p : Partition A B a b) : share (ProbabilityMask.rest A B) (1-a-b) := by
  have e := ((tendsto_const_nhds (x := (1:ℝ))).sub p.first).sub p.second
  apply e.congr
  intro n
  change 1 - _ - _ = (((A n ∪ B n)ᶜ.card : ℕ) : ℝ) / _
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _),
    Finset.card_union_of_disjoint (p.dis n),MatrixSlots.bits_card,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
  rw [sub_div,add_div,div_self (by positivity),sub_add_eq_sub_sub]

def SameSupport (a b c d : ℝ) : Prop :=
  (a = 0 ↔ c = 0) ∧ (b = 0 ↔ d = 0) ∧ (1-a-b = 0 ↔ 1-c-d = 0)

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop) [Module ℚ (Space (gaussian I u hu))]

local notation "S" => gaussian I u hu
local notation "W" => Space S
local notation "E" => ring I u hu

theorem similarity (p : Partition A B a b) (q : Partition C F c d)
    (s : SameSupport a b c d) :
    ∃ j : W ≃ₗ[ℚ] W,
      (∀ {J : Type} [Fintype J] {P : Set (J → W)}, (ambient S).alg.has P →
        stable I u hu P → ∀ v, v ∈ P ↔ j ∘ v ∈ P) ∧
      ∀ X Y Z : AddMonoid.End W, common X → common Y → common Z →
        ∀ v, j (mix A B X Y Z v) = mix C F X Y Z (j v) := by
  have l := equivalent I u hu (A := A) (B := C) (p.first.mono_left hu)
    (q.first.mono_left hu) p.a_pos q.a_pos s.1
  have m := equivalent I u hu (A := B) (B := F) (p.second.mono_left hu)
    (q.second.mono_left hu) p.b_pos q.b_pos s.2.1
  have r := equivalent I u hu (A := rest A B) (B := rest C F) (p.remainder.mono_left hu)
    (q.remainder.mono_left hu) p.rest q.rest s.2.2
  let H := {X : AddMonoid.End W // common X}
  let K := H × H × H
  obtain ⟨f,hf,g,hg,fg,gf,k⟩ := unit_transport (fun i : K => i.1.val)
    (fun i => i.2.1.val) (fun i => i.2.2.val) (fun i => i.1.property)
      (fun i => i.2.1.property) (fun i => i.2.2.property) p.dis q.dis l m r
  let e : W ≃ₗ[ℚ] W := {
    toFun := f
    invFun := g
    left_inv := DFunLike.congr_fun gf
    right_inv := DFunLike.congr_fun fg
    map_add' := map_add f
    map_smul' := map_rat_smul f }
  refine ⟨e,?_,fun X Y Z x y z => DFunLike.congr_fun (k (⟨X,x⟩,⟨Y,y⟩,⟨Z,z⟩))⟩
  intro J _ P hp t v
  refine ⟨hf hp t v,fun a => ?_⟩
  have h := hg hp t _ a
  rwa [show g ∘ e ∘ v = v from funext fun _ => e.symm_apply_apply _] at h

#print axioms Partition.remainder
#print axioms similarity

end Graviterra.ProbabilityMask
end

end ProbabilityMaskSimilarity

section ProbabilityMaskOrbit

/-!
# Graviterra — changing the proportions inside a single vector orbit

The same conjugator preserves every old predicate. The profile and
optimal rate are computed in the fixed original ranked geometry.
-/

noncomputable section
namespace Graviterra.Gaussian
open Set Function Hat Shear ScalarTerms ScalarTable ProbabilityMask ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)] {D : Old (V I u hu)}
  {A B C F : Region} {a b c d : ℝ}

private theorem uniform_identity (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ Filter.atTop) : common (AddMonoidHom.id (V I u hu)) :=
  ⟨(ambient (model I u hu)).alg.diag,fun _ => rfl⟩

theorem Selection.rearrange (s : Selection D) (p : Partition A B a b) (q : Partition C F c d)
    (e : SameSupport a b c d) :
    SameOldOrbit D (ProbabilityMask.action A B (shear I u hu))
      (ProbabilityMask.action C F (shear I u hu)) := by
  obtain ⟨j,k,h⟩ := similarity I u hu p q e
  have first := uniform_identity I u hu
  have second : common (Cycle.twice (V I u hu)) :=
    ⟨s.ctx.inside (Cycle.twice_old s.linear),
      ProbabilityMask.visible s.keep_prefix (Cycle.twice_old s.linear)⟩
  have third : common (shear I u hu) := ⟨s.admissible_shear.graph,uniform_shear I u hu⟩
  exact ⟨j,h _ _ _ first second third,
    fun {_} [_] {_} hp => k (s.ctx.inside hp) (fun f => s.keep_prefix f hp)⟩

namespace ContinuousFamily

abbrev Parameter := RealDegree.Bracket.rangeA

theorem parts (a : Parameter) : ∃ A B, Partition A B a.val (5/6-a.val) :=
  ProbabilityMask.realize (by linarith only [a.property.1]) (by linarith only [a.property.2])
    (by linarith only)

def first (a : Parameter) := (parts a).choose
def second (a : Parameter) := (parts a).choose_spec.choose

theorem partition (a : Parameter) : Partition (first a) (second a) a.val (5/6-a.val) :=
  (parts a).choose_spec.choose_spec

theorem shared_support (a b : Parameter) :
    SameSupport a.val (5/6-a.val) b.val (5/6-b.val) := by
  have x : 0 < a.val := by linarith only [a.property.1]
  have y : 0 < b.val := by linarith only [b.property.1]
  have z : 0 < 5/6-a.val := by linarith only [a.property.2]
  have t : 0 < 5/6-b.val := by linarith only [b.property.2]
  exact ⟨iff_of_false x.ne' y.ne',iff_of_false z.ne' t.ne',
    iff_of_false (by linarith only) (by linarith only)⟩

def member (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ Filter.atTop) (a : Parameter) :=
  ProbabilityMask.action (first a) (second a) (shear I u hu)

variable (s : Selection D)
include s

theorem fits (a : Parameter) : ProbabilityMask.Fits D a.val (member I u hu a) :=
  s.family a.property (partition a)

theorem orbit (a b : Parameter) : SameOldOrbit D (member I u hu a) (member I u hu b) :=
  s.rearrange (partition a) (partition b) (shared_support a b)

theorem distinct_rates (a b : Parameter) :
    rate D (member I u hu a) = rate D (member I u hu b) ↔ a = b := by
  rw [(fits s a).exact_rate,(fits s b).exact_rate]
  exact Subtype.val_inj

#print axioms Selection.rearrange
#print axioms parts
#print axioms partition
#print axioms shared_support
#print axioms fits
#print axioms orbit
#print axioms distinct_rates

end ContinuousFamily
end Graviterra.Gaussian
end

end ProbabilityMaskOrbit

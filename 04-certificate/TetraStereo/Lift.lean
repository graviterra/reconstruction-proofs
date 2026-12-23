module
public import TetraStereo.Pairing
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

/-!
# Graviterra · Certificates from forced profile measurements
Michael J Reale, Ph.D. and ChatGPT Astra (AI).

A tight word restricts to a functional on the kernel of an exposing word.
A small feasible step would contradict exposure. Separating the range of
the resulting evaluation map from a simplex gives strictly positive
representations. Paired sums in the restricted space then lift to a
positive relation and a separating list of actual word measurements.
-/

noncomputable section
namespace Graviterra.Lift
open Finset Module
open scoped Classical

section Separation
variable {I X : Type*} [Fintype I] [Nonempty I] [AddCommGroup X] [Module ℝ X]

omit [Nonempty I] in
private theorem posRelation (F : X →ₗ[ℝ] (I → ℝ))
    (kill : ∀ x, (∀ i, F x i ≤ 0) → x = 0) :
    ∃ f : (I → ℝ) →ₗ[ℝ] ℝ, (∀ i, 0 < f (Pi.single i 1)) ∧ ∀ x, f (F x) = 0 := by
  let S : Set (I → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  have compact : IsCompact S := by
    have hh : S = (⋂ i : I, {p | 0 ≤ p i}) ∩ {p | ∑ i, p i = (1:ℝ)} := by
      ext p; simp [S]
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0:I → ℝ)) (b := 1))
    · rw [hh]
      exact IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    intro x hx
    exact ⟨hx.1,fun i => (single_le_sum (f := x) (fun i _ => hx.1 i) (mem_univ i)).trans_eq hx.2⟩
  have cv : Convex ℝ S := by
    intro x hx y hy a b ha hb h
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hx.2,hy.2,mul_one,h]
  have dis : Disjoint (LinearMap.range F : Set (I → ℝ)) S := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ hx
    have e := kill (-x) (fun i => by rw [map_neg,Pi.neg_apply]; exact neg_nonpos.mpr (hx.1 i))
    have := hx.2
    simp [neg_eq_zero.mp e] at this
  obtain ⟨f,a,b,ub,lt,lb⟩ := geometric_hahn_banach_closed_compact
    (LinearMap.range F).convex (LinearMap.range F).isClosed_of_finiteDimensional cv compact dis
  have pa : 0 < a := by simpa using ub 0 (Submodule.zero_mem _)
  refine ⟨f.toLinearMap,fun i => (pa.trans lt).trans (lb _ ?_),?_⟩
  · refine ⟨fun j => ?_,?_⟩
    · simp [Pi.single_apply,ite_nonneg]
    simp [Pi.single_apply]
  intro x
  change f (F x) = 0
  by_contra bad
  have h := ub ((a/f (F x)) • F x) ((LinearMap.range F).smul_mem _ ⟨x,rfl⟩)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ bad] at h
  exact lt_irrefl _ h

theorem positiveSpan (u : I → Dual ℝ X)
    (kill : ∀ x : X, (∀ i, u i x ≤ 0) → x = 0) :
    ∀ y : Dual ℝ X, ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • u i = y := by
  let F := LinearMap.pi u
  obtain ⟨f,pos,zero⟩ := posRelation F kill
  have ker : LinearMap.ker F = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun x h => kill x (fun i => (congrFun (LinearMap.mem_ker.mp h) i).le)
  obtain ⟨g,hg⟩ := F.exists_leftInverse_of_injective ker
  intro y
  let e : I → (I → ℝ) := fun i => Pi.single i 1
  let z := y.comp g
  obtain ⟨k,_,maxi⟩ := exists_max_image univ (fun i => -z (e i) / f (e i)) univ_nonempty
  let a := -z (e k) / f (e k)
  let w := z + a • f
  refine ⟨fun i => w (e i),fun i => ?_,?_⟩
  · have bound : -z (e i) ≤ a * f (e i) :=
      (div_le_iff₀ (pos i)).mp (maxi i (mem_univ i))
    change 0 ≤ z (e i) + a * f (e i)
    linarith
  apply LinearMap.ext
  intro x
  have exp : ∑ i, u i x • e i = F x := by
    funext j
    simp [Finset.sum_apply,e,Pi.single_apply,mul_ite,F]
  calc
    _ = ∑ i, w (u i x • e i) := by
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_smul]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = y x := by
      rw [← map_sum,exp]
      change y (g (F x)) + a * f (F x) = _
      rw [show g (F x) = x from LinearMap.congr_fun hg x,zero,mul_zero,add_zero]
end Separation

variable {D : Type*} [Fintype D]
  {E S : Finset (D → ℕ)} {p c : D → ℕ} {v : D → ℝ}
  {H : (D → ℕ) → ℝ} {A : Finset (D → ℝ)}

/-- Reading at an integral word on a real profile. -/
def row (p : D → ℕ) : Dual ℝ (D → ℝ) where
  toFun x := ∑ i, (p i:ℝ) * x i
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro a x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => by ring

def Fits (E : Finset (D → ℕ)) (H : (D → ℕ) → ℝ) (A : Finset (D → ℝ)) : Prop :=
  (∀ p ∈ E, ∀ x ∈ A, row p x ≤ H p) ∧
  (∀ p ∈ E, ∃ x ∈ A, row p x = H p)

def Forces (E : Finset (D → ℕ)) (H : (D → ℕ) → ℝ) (v : D → ℝ) : Prop :=
  ∀ X : Finset (D → ℝ), X.Nonempty → Fits E H X → v ∈ X

/-- No nonzero tangent displacement can satisfy all these active inequalities. -/
def Blocks (c : D → ℕ) (S : Finset (D → ℕ)) : Prop :=
  ∀ y, row c y = 0 → (∀ p ∈ S, row p y ≤ 0) → y = 0

/-- The other tight words restricted to the kernel of the selected word. -/
def project (c : D → ℕ) (p : D → ℕ) : Dual ℝ (LinearMap.ker (row c)) :=
  (row p).domRestrict _

theorem row_pos (h : c ≠ 0) : 0 < row c 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have p : 0 < c i := Nat.pos_of_ne_zero hi
  change 0 < ∑ j, (c j:ℝ) * (1 : D → ℝ) j
  simp only [Pi.one_apply,mul_one]
  exact sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨i,mem_univ i,by exact_mod_cast p⟩

theorem dimension (h : c ≠ 0) :
    finrank ℝ (LinearMap.ker (row c)) + 1 = Fintype.card D := by
  have sur : Function.Surjective (row c) := by
    intro z
    exact ⟨(z / row c 1) • (1 : D → ℝ),by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (row_pos h).ne']⟩
  have e := (row c).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self,finrank_pi,add_comm] at e

theorem exposing (ne : E.Nonempty) (f : Forces E H v) :
    ∃ c ∈ E, ∀ x, (∀ p ∈ E, row p x ≤ H p) → row c x = H c → x = v := by
  by_contra! bad
  have pick (p : E) : ∃ x, (∀ q ∈ E, row q x ≤ H q) ∧ row p.val x = H p.val ∧ x ≠ v :=
    bad _ p.property
  choose g hg using pick
  have nx : (univ.image g).Nonempty := by
    obtain ⟨p,hp⟩ := ne
    exact ⟨_,mem_image_of_mem g (mem_univ ⟨p,hp⟩)⟩
  have fit : Fits E H (univ.image g) := by
    constructor
    · intro q hq x hx
      obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      exact (hg p).1 _ hq
    intro p hp
    exact ⟨_,mem_image_of_mem g (mem_univ ⟨p,hp⟩),(hg ⟨p,hp⟩).2.1⟩
  obtain ⟨p,_,he⟩ := mem_image.mp (f _ nx fit)
  exact (hg p).2.2 he

theorem move (y : D → ℝ) (cap : ∀ p ∈ E, row p v ≤ H p)
    (tight : ∀ p ∈ E, row p v = H p → row p y ≤ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ E, row p (v + a • y) ≤ H p := by
  have each (p) (hp : p ∈ E) :
      ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b → row p (v+a • y) ≤ H p := by
    by_cases pos : 0 < row p y
    · have gap := (cap _ hp).lt_of_ne fun e => pos.not_ge (tight _ hp e)
      refine ⟨(H p - row p v) / row p y,div_pos (sub_pos.mpr gap) pos,?_⟩
      intro a _ le
      rw [map_add,map_smul,smul_eq_mul]
      linarith [(le_div_iff₀ pos).mp le]
    refine ⟨1,one_pos,?_⟩
    intro a ap _
    rw [map_add,map_smul,smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ap.le (not_lt.mp pos))).trans (cap _ hp)
  by_cases ne : E.Nonempty
  · choose! b hb using each
    obtain ⟨p,hp,min⟩ := exists_min_image E b ne
    exact ⟨_,(hb p hp).1,fun q hq => (hb q hq).2 _ (hb p hp).1 (min q hq)⟩
  exact ⟨1,one_pos,fun p hp => (ne ⟨p,hp⟩).elim⟩

/-- A forced profile yields an exposing word and a minimal family of other
    tight words that blocks all displacements along its exposed face. -/
theorem select (ne : E.Nonempty) (data : Fits E H A) (f : Forces E H v) :
    ∃ c ∈ E, row c v = H c ∧ ∃ S ⊆ E, c ∉ S ∧ (∀ p ∈ S, row p v = H p) ∧
      Blocks c S ∧ ∀ p ∈ S, ¬ Blocks c (S.erase p) := by
  obtain ⟨c,hc,alone⟩ := exposing ne f
  obtain ⟨x,hx,e⟩ := data.2 _ hc
  have xeq := alone x (fun p hp => data.1 p hp _ hx) e
  subst x
  let T := E.filter fun p => p ≠ c ∧ row p v = H p
  have blocks : Blocks c T := by
    intro y hy bounds
    obtain ⟨a,pa,le⟩ := move y (fun p hp => data.1 p hp _ hx) (by
      intro p hp tight
      by_cases h : p = c
      · exact h.symm ▸ hy.le
      exact bounds p (mem_filter.mpr ⟨hp,h,tight⟩))
    have eq := alone _ le (by rw [map_add,map_smul,hy,smul_zero,add_zero,e])
    exact (smul_eq_zero.mp (add_eq_left.mp eq)).resolve_left pa.ne'
  have nx : (T.powerset.filter (Blocks c)).Nonempty :=
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),blocks⟩⟩
  obtain ⟨S,hS,min⟩ := exists_min_image _ Finset.card nx
  obtain ⟨sub,good⟩ := mem_filter.mp hS
  have inc := mem_powerset.mp sub
  refine ⟨c,hc,e,S,fun p hp => (mem_filter.mp (inc hp)).1,?_,
    fun p hp => (mem_filter.mp (inc hp)).2.2,good,?_⟩
  · exact fun h => (mem_filter.mp (inc h)).2.1 rfl
  intro p hp g
  have le := min _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inc),g⟩)
  exact (card_erase_lt_of_mem hp).not_ge le

theorem blocksNonempty (hd : 2 ≤ Fintype.card D) (nz : c ≠ 0) (h : Blocks c S) :
    Nonempty S := by
  have pos : 0 < finrank ℝ (LinearMap.ker (row c)) := by have := dimension nz; omega
  have := Module.nontrivial_of_finrank_pos pos
  obtain ⟨x,hx⟩ := exists_ne (0 : LinearMap.ker (row c))
  by_contra bad
  exact hx (Subtype.ext (h _ x.property fun p hp => (bad ⟨⟨p,hp⟩⟩).elim))

theorem projected [Nonempty S] (h : Blocks c S) (min : ∀ p ∈ S, ¬ Blocks c (S.erase p)) :
    let u := fun i : S => project c i.val
    (∀ y, ∃ x : S → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i • u i = y) ∧
    (∀ i, ∃ y, ∀ x : S → ℝ, (∀ j, 0 ≤ x j) → x i = 0 → ∑ j, x j • u j ≠ y) := by
  intro u
  constructor
  · apply positiveSpan
    exact fun x le => Subtype.ext (h _ x.property fun p hp => le ⟨p,hp⟩)
  intro i
  have bad := min _ i.property
  unfold Blocks at bad
  push Not at bad
  obtain ⟨x,hx,le,nz⟩ := bad
  let z : LinearMap.ker (row c) := ⟨x,hx⟩
  have hi : 0 < u i z := by
    by_contra! no
    apply nz
    apply h _ hx
    intro p hp
    by_cases e : p = i.val
    · exact e.symm ▸ no
    exact le p (mem_erase.mpr ⟨e,hp⟩)
  refine ⟨u i,?_⟩
  intro a nn zero eq
  have e := LinearMap.congr_fun eq z
  rw [LinearMap.sum_apply] at e
  apply hi.not_ge
  rw [← e]
  apply sum_nonpos
  intro j _
  rw [LinearMap.smul_apply,smul_eq_mul]
  by_cases e : j = i
  · simp [e,zero]
  exact mul_nonpos_of_nonneg_of_nonpos (nn j)
    (le _ (mem_erase.mpr ⟨fun eq => e (Subtype.ext eq),j.property⟩))


theorem counts (hd : 2 ≤ Fintype.card D) (nz : c ≠ 0)
    (h : Blocks c S) (min : ∀ p ∈ S, ¬ Blocks c (S.erase p)) :
    Fintype.card D ≤ S.card ∧ S.card + 2 ≤ 2*Fintype.card D := by
  have := blocksNonempty hd nz h
  let U : (S → ℝ) →ₗ[ℝ] Dual ℝ (LinearMap.ker (row c)) :=
    { toFun := fun x => ∑ i : S, x i • project c i.val
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,smul_smul] }
  obtain ⟨span,minimal⟩ := projected h min
  obtain ⟨lo,hi,_⟩ := PairSums.pairing U span minimal
  rw [Subspace.dual_finrank_eq,dimension nz,Fintype.card_coe] at lo
  rw [Subspace.dual_finrank_eq,Fintype.card_coe] at hi
  have := dimension nz
  exact ⟨lo,by omega⟩

/-- Every forcing panel must have at least d+1 entries. -/
theorem lower (hd : 2 ≤ Fintype.card D) (ne : E.Nonempty)
    (nz : ∀ p ∈ E, p ≠ 0) (data : Fits E H A) (f : Forces E H v) :
    Fintype.card D + 1 ≤ E.card := by
  obtain ⟨c,hc,_,S,sub,out,_,h,min⟩ := select ne data f
  have le := card_le_card (insert_subset hc sub)
  rw [card_insert_of_notMem out] at le
  exact (Nat.add_le_add_right (counts hd (nz _ hc) h min).1 1).trans le

theorem fixes (hc : c ∈ E) (tight : ∀ p ∈ E, row p v = H p)
    (h : ∀ y, row c y = 0 → (∀ p ∈ E, row p y ≤ 0) → y = 0) :
    Forces E H v := by
  intro X _ data
  obtain ⟨x,hx,e⟩ := data.2 _ hc
  have eq : x-v = 0 := h _ (by rw [map_sub,e,tight _ hc,sub_self]) fun p hp => by
    rw [map_sub,tight _ hp]
    exact sub_nonpos.mpr (data.1 _ hp _ hx)
  exact sub_eq_zero.mp eq ▸ hx

theorem unpaired (hd : 2 ≤ Fintype.card D) (ne : E.Nonempty)
    (nz : ∀ p ∈ E, p ≠ 0) (data : Fits E H A) (f : Forces E H v) :
    ∃ T ⊆ E, T.card ≤ 2*Fintype.card D - 1 ∧ Forces T H v := by
  obtain ⟨c,hc,ce,S,sub,out,tight,h,min⟩ := select ne data f
  have size := (counts hd (nz _ hc) h min).2
  refine ⟨insert c S,insert_subset hc sub,?_,fixes (mem_insert_self _ _) ?_ ?_⟩
  · rw [card_insert_of_notMem out];omega
  · intro p hp
    rcases mem_insert.mp hp with rfl|hs
    · exact ce
    exact tight _ hs
  exact fun y hy le => h y hy (fun p hp => le _ (mem_insert_of_mem hp))

/-- Replace each block by the sum of its integral count words. -/
def joinWords (S : Finset (D → ℕ)) (T : Finset S) : D → ℕ :=
  ∑ i ∈ T, i.val

theorem join_apply (T : Finset S) (x : D → ℝ) :
    row (joinWords S T) x = ∑ i ∈ T, row i.val x := by
  change ∑ j, ((∑ i ∈ T, i.val) j : ℝ)*x j =
    ∑ i ∈ T, ∑ j, (i.val j:ℝ)*x j
  simp only [Finset.sum_apply,Nat.cast_sum,sum_mul]
  rw [sum_comm]

theorem join_pos (T : Finset S) (ne : T.Nonempty) (nz : ∀ p ∈ S, p ≠ 0) :
    0 < row (joinWords S T) 1 := by
  rw [join_apply]
  exact sum_pos (fun i _ => row_pos (nz _ i.property)) ne

section Compression
variable {J : Type*} [Fintype J] {B : J → Finset S}

def Partition (S : Finset (D → ℕ)) (B : J → Finset S) : Prop :=
  (∀ j, (B j).Nonempty ∧ (B j).card ≤ 2) ∧
  (∀ j k, j ≠ k → Disjoint (B j) (B k)) ∧ univ.biUnion B = univ

def Covers (c : D → ℕ) (S : Finset (D → ℕ)) (B : J → Finset S) : Prop :=
  ∀ y : Dual ℝ (LinearMap.ker (row c)), ∃ a : J → ℝ, (∀ j, 0 < a j) ∧
    ∑ j, a j • (∑ i ∈ B j, project c i.val) = y

theorem evaluate (x : D → ℝ) (h : row c x = 0)
    (a : J → ℝ) (B : J → Finset S) :
    (∑ j, a j • (∑ i ∈ B j, project c i.val)) ⟨x,h⟩ =
      ∑ j, a j * row (joinWords S (B j)) x := by
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,join_apply]
  rfl

theorem compressBlocks (hb : Blocks c S) (cover : Covers c S B) :
    ∀ x, row c x = 0 → (∀ j, row (joinWords S (B j)) x ≤ 0) → x = 0 := by
  intro x hx nonpos
  apply hb _ hx
  intro p _
  obtain ⟨a,pos,eq⟩ := cover (project c p)
  change project c p ⟨x,hx⟩ ≤ 0
  rw [← eq,evaluate x hx]
  exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (pos j).le (nonpos j)

theorem positiveLift [Nonempty J] (cn : c ≠ 0) (nz : ∀ p ∈ S, p ≠ 0)
    (parts : Partition S B) (cover : Covers c S B) :
    ∃ b : J → ℝ, (∀ j, 0 < b j) ∧
      ∑ j, b j • row (joinWords S (B j)) = row c := by
  obtain ⟨a,pa,eq⟩ := cover 0
  let g := ∑ j, a j • row (joinWords S (B j))
  have pos : 0 < g 1 := by
    unfold g
    rw [LinearMap.sum_apply]
    exact sum_pos (fun j _ => mul_pos (pa j) (join_pos _ (parts.1 j).1 nz)) univ_nonempty
  have vanish (x) (hx : row c x = 0) : g x = 0 := by
    unfold g
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [← evaluate x hx a B,eq]
    rfl
  let r := row c 1 / g 1
  have pr : 0 < r := div_pos (row_pos cn) pos
  refine ⟨fun j => r*a j,fun j => mul_pos pr (pa j),?_⟩
  simp_rw [← smul_smul,← smul_sum]
  change r • g = row c
  apply LinearMap.ext
  intro x
  have e := vanish ((row c 1) • x - (row c x) • (1 : D → ℝ)) (by
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at e
  change row c 1 / g 1 * g x = _
  rw [div_mul_eq_mul_div,e,mul_div_cancel_right₀ _ pos.ne']

theorem independent (hb : Blocks c S) (cover : Covers c S B)
    (size : Fintype.card J = Fintype.card D)
    {a : J → ℝ} (eq : ∑ j, a j • row (joinWords S (B j)) = row c) :
    LinearIndependent ℝ (fun j => row (joinWords S (B j))) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · intro g _
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    have z (j) : row (joinWords S (B j)) x = 0 :=
      ((Submodule.mem_iInf _).mp hx) j
    have ce : row c x = 0 := by
      rw [← eq]
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,z,smul_zero,sum_const_zero]
    rw [compressBlocks hb cover x ce (fun i => (z i).le)]
    exact Submodule.zero_mem _
  rw [Subspace.dual_finrank_eq,finrank_pi,size]
end Compression

/-- Both certificates for the same exposed word. The first uses an original
    subpanel. The second partitions its other entries into singletons and
    disjoint pairs and reads the summed words. No new arbitrary words enter. -/
theorem certificates (hd : 2 ≤ Fintype.card D) (ne : E.Nonempty)
    (nz : ∀ p ∈ E, p ≠ 0) (data : Fits E H A) (f : Forces E H v) :
    ∃ c ∈ E, row c v = H c ∧ ∃ S ⊆ E, c ∉ S ∧
      (∀ p ∈ S, row p v = H p) ∧
      (insert c S).card ≤ 2*Fintype.card D - 1 ∧ Forces (insert c S) H v ∧
      ∃ J : Finset S, J.card = Fintype.card D ∧ ∃ B : J → Finset S, Partition S B ∧
        let b := fun j => joinWords S (B j)
        let P := insert c (univ.image b)
        P.card = Fintype.card D + 1 ∧
        Fits P (fun p => row p v) A ∧ Forces P (fun p => row p v) v ∧
        (∀ j, row (b j) v = ∑ i ∈ B j, H i.val) ∧
        LinearIndependent ℝ (fun j => row (b j)) ∧
        ∃ a : J → ℝ, (∀ j, 0 < a j) ∧ (∑ j, a j • row (b j)) = row c ∧
          H c = ∑ j, a j * (∑ i ∈ B j, H i.val) := by
  obtain ⟨c,hc,ce,S,sub,out,tight,h,min⟩ := select ne data f
  have cn := nz _ hc
  have := blocksNonempty hd cn h
  have sz := (counts hd cn h min).2
  have ns := fun p hp => nz p (sub hp)
  obtain ⟨span,essential⟩ := projected h min
  obtain ⟨J,jd,B,small,disj,full,hit⟩ :=
    PairSums.compressed (fun i : S => project c i.val) span essential
  rw [Subspace.dual_finrank_eq,dimension cn] at jd
  have js : Fintype.card J = Fintype.card D := by rw [Fintype.card_coe,jd]
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have part : Partition S B := ⟨small,disj,full⟩
  have cover : Covers c S B := hit
  obtain ⟨a,pos,eq⟩ := positiveLift cn ns part cover
  refine ⟨c,hc,ce,S,sub,out,tight,?_,?_,J,jd,B,part,?_⟩
  · rw [card_insert_of_notMem out];omega
  · refine fixes (mem_insert_self _ _) ?_ ?_
    · intro p hp
      rcases mem_insert.mp hp with rfl|hs
      · exact ce
      exact tight _ hs
    exact fun y hy le => h y hy (fun p hp => le _ (mem_insert_of_mem hp))
  intro b P
  have read (j) : row (b j) v = ∑ i ∈ B j, H i.val := by
    unfold b
    rw [join_apply]
    exact sum_congr rfl fun i _ => tight _ i.property
  have nv : v ∈ A := by
    obtain ⟨x,hx,_⟩ := data.2 c hc
    exact f A ⟨x,hx⟩ data
  have cap : Fits P (fun p => row p v) A := by
    refine ⟨?_,fun _ _ => ⟨v,nv,rfl⟩⟩
    intro p hp x hx
    change row p x ≤ row p v
    rcases mem_insert.mp hp with rfl|mem
    · exact ce.symm ▸ data.1 _ hc _ hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    rw [read]
    unfold b
    rw [join_apply]
    exact sum_le_sum fun i _ => data.1 _ (sub i.property) _ hx
  have force : Forces P (fun p => row p v) v := by
    refine fixes (mem_insert_self _ _) (fun _ _ => rfl) ?_
    exact fun y hy le => compressBlocks h cover y hy fun j =>
      le _ (mem_insert_of_mem (mem_image_of_mem b (mem_univ j)))
  have nonzero : ∀ p ∈ P, p ≠ 0 := by
    intro p hp
    rcases mem_insert.mp hp with rfl|mem
    · exact cn
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    have lp : 0 < row (b j) 1 := join_pos _ (small j).1 ns
    intro e
    rw [e] at lp
    change 0 < ∑ i, ((0 : D → ℕ) i:ℝ) * (1 : D → ℝ) i at lp
    simp at lp
  refine ⟨le_antisymm ?_ (lower hd (insert_nonempty _ _) nonzero cap force),
    cap,force,read,independent h cover js eq,a,pos,eq,?_⟩
  · refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans_eq ?_) 1)
    rw [card_univ,js]
  rw [← ce,← eq,LinearMap.sum_apply]
  exact sum_congr rfl fun j _ => by
    rw [LinearMap.smul_apply,smul_eq_mul]
    exact congrArg (a j * ·) (read j)

/-- With one probe, every nonzero word reads a positive scalar multiple
    of the sole coordinate. A single chosen entry suffices. -/
theorem oneProbe [Unique D] (ne : E.Nonempty) (nz : ∀ p ∈ E, p ≠ 0)
    (data : Fits E H A) (f : Forces E H v) :
    ∃ c ∈ E, Forces {c} H v := by
  obtain ⟨c,hc,ce,_,_,_,_,_,_⟩ := select ne data f
  refine ⟨c,hc,fixes (mem_singleton_self _) ?_ ?_⟩
  · intro p hp
    exact (mem_singleton.mp hp).symm ▸ ce
  intro y hy _
  have eq (x) : row c x = (c default:ℝ)*x default :=
    Fintype.sum_unique _
  have h := row_pos (nz _ hc)
  rw [eq,Pi.one_apply,mul_one] at h
  rw [eq] at hy
  funext i
  rw [Subsingleton.elim i default]
  exact (mul_eq_zero.mp hy).resolve_left h.ne'


section Verification
variable {J : Type*} [Fintype J] {b : J → D → ℕ} {a : J → ℝ}

/-- Equality of word functionals is exactly the coordinate identity
    on their vectors of counts after inclusion in the real vector space. -/
theorem coordinates :
    (∑ j, a j • row (b j)) = row c ↔
    ∀ i, (c i:ℝ) = ∑ j, a j * (b j i:ℝ) := by
  constructor
  · intro eq i
    have read (p : D → ℕ) : row p (Pi.single i 1) = p i := by
      change ∑ k, (p k:ℝ) * (Pi.single i (1:ℝ) : D → ℝ) k = p i
      simp [Pi.single_apply,mul_ite]
    have h := LinearMap.congr_fun eq (Pi.single i 1)
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,read] using h.symm
  intro h
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  change (∑ j, a j * ∑ i, (b j i:ℝ)*x i) = ∑ i, (c i:ℝ)*x i
  simp_rw [h,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

/-- An independent verifier. Once the count vectors and the measured
    heights obey the same positive relation, every matching list contains
    the unique solution of the basis equations. -/
theorem verify (hc : c ∈ E) (sub : ∀ j, b j ∈ E) (data : Fits E H A)
    (size : Fintype.card J = Fintype.card D)
    (ind : LinearIndependent ℝ (fun j => row (b j)))
    (pos : ∀ j, 0 < a j)
    (vector : ∀ i, (c i:ℝ) = ∑ j, a j * (b j i:ℝ))
    (height : H c = ∑ j, a j * H (b j)) :
    ∃ v : D → ℝ, (∀ j, row (b j) v = H (b j)) ∧
      (∀ x, (∀ j, row (b j) x = H (b j)) → x = v) ∧ Forces E H v := by
  have lin := coordinates.mpr vector
  have test (x : D → ℝ) (cap : ∀ j, row (b j) x ≤ H (b j)) (hit : row c x = H c) :
      ∀ j, row (b j) x = H (b j) := by
    rw [← lin,height,LinearMap.sum_apply] at hit
    simp only [LinearMap.smul_apply,smul_eq_mul] at hit
    intro j
    apply (cap j).eq_of_not_lt
    intro lt
    exact (ne_of_lt (sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (cap k) (pos k).le)
      ⟨j,mem_univ _,mul_lt_mul_of_pos_left lt (pos j)⟩)) hit
  obtain ⟨v,hv,e⟩ := data.2 _ hc
  have base := test v (fun j => data.1 _ (sub j) _ hv) e
  have unique (x) (sol : ∀ j, row (b j) x = H (b j)) : x = v := by
    let K := LinearMap.ker (Dual.eval ℝ (D → ℝ) (x - v))
    have le : Submodule.span ℝ (Set.range (fun j => row (b j))) ≤ K := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change row (b j) (x - v) = 0
      rw [map_sub,sol,base,sub_self]
    have rank : Fintype.card J = finrank ℝ (Dual ℝ (D → ℝ)) := by
      rw [Subspace.dual_finrank_eq,finrank_pi,size]
    rw [ind.span_eq_top_of_card_eq_finrank' rank] at le
    funext i
    exact sub_eq_zero.mp (show x i - v i = 0 from
      le (Submodule.mem_top (x := (LinearMap.proj i : Dual ℝ (D → ℝ)))))
  refine ⟨v,base,unique,?_⟩
  intro X _ matchX
  obtain ⟨x,hx,ex⟩ := matchX.2 _ hc
  exact unique x (test x (fun j => matchX.1 _ (sub j) _ hx) ex) ▸ hx
end Verification

end Graviterra.Lift

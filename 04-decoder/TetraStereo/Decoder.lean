module
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Graviterra · Finite decoding before the rank threshold
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Finite panels containing the coordinate probes include every positive
budget. Competitors may use arbitrary real profiles. The polyhedron of
feasible profiles is generally unbounded.
-/

noncomputable section
namespace Graviterra.Decoder
open Finset
open scoped Classical

variable {D : Type} [Fintype D]

abbrev Profile (D : Type) := D → ℝ
abbrev Word (D : Type) := D → ℕ

def score (x : Profile D) (w : Word D) : ℝ := ∑ i, (w i:ℝ) * x i

def axis (j : D) : Word D := fun i => if i = j then 1 else 0

def budget (D : Type) [Fintype D] (N : ℕ) : Finset (Word D) :=
  (Fintype.piFinset (fun _ => range (N+1))).filter fun w => 0 < ∑ i, w i ∧ (∑ i, w i) ≤ N

def Axes (P : Finset (Word D)) := ∀ j, axis j ∈ P

def Feasible (P : Finset (Word D)) (H : Word D → ℝ) (x : Profile D) : Prop :=
  ∀ w ∈ P, score x w ≤ H w

def active (P : Finset (Word D)) (H : Word D → ℝ) (x : Profile D) :=
  P.filter fun w => score x w = H w

/-- A vertex is a feasible point that is not the midpoint of a
nontrivial feasible segment. -/
def Vertex (P : Finset (Word D)) (H : Word D → ℝ) (x : Profile D) : Prop :=
  Feasible P H x ∧ ∀ a b, Feasible P H a → Feasible P H b → a+b=x+x → a=b

def Vertices (P : Finset (Word D)) (H : Word D → ℝ) (V : Finset (Profile D)) :=
  ∀ x, x ∈ V ↔ Vertex P H x

variable {P : Finset (Word D)} {H : Word D → ℝ} {V : Finset (Profile D)}
  {x y : Profile D} {w : Word D}

theorem prefix_words (N : ℕ) (w : Word D) :
    w ∈ budget D N ↔ 0 < ∑ i, w i ∧ (∑ i, w i) ≤ N := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le
    ((single_le_sum (f := w) (fun j _ => Nat.zero_le (w j)) (mem_univ i)).trans h.2))

theorem prefix_axes {N : ℕ} (pos : 0 < N) : Axes (budget D N) := by
  intro j
  rw [prefix_words]
  simpa [axis] using (show 1 ≤ N from pos)

lemma coord (a : Profile D) (j : D) : score a (axis j) = a j := by
  simp [score,axis]

lemma add (a b : Profile D) (w : Word D) :
    score (a+b) w = score a w + score b w := by
  simp [score,mul_add,sum_add_distrib]

lemma sub (a b : Profile D) (w : Word D) :
    score (a-b) w = score a w - score b w := by
  simp [score,mul_sub,sum_sub_distrib]

lemma ray (a u : Profile D) (r : ℝ) (w : Word D) :
    score (a+r•u) w = score a w + r*score u w := by
  simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

lemma mono (h : x ≤ y) (w : Word D) : score x w ≤ score y w :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

lemma boundary (hx : Feasible P H x) (u : Profile D)
    (null : ∀ w ∈ active P H x, score u w = 0)
    (dir : ∃ w ∈ P, 0 < score u w) :
    ∃ t : ℝ, 0 < t ∧ Feasible P H (x+t•u) ∧ active P H x ⊂ active P H (x+t•u) := by
  let S := P.filter fun w => 0 < score u w
  obtain ⟨a,ha,pa⟩ := dir
  let step := fun w => (H w - score x w) / score u w
  obtain ⟨b,hb,min⟩ := exists_min_image S step ⟨a,mem_filter.mpr ⟨ha,pa⟩⟩
  obtain ⟨pb,ub⟩ := mem_filter.mp hb
  have nb : score x b ≠ H b := fun h => ub.ne' (null b (mem_filter.mpr ⟨pb,h⟩))
  have pos : 0 < step b := div_pos (sub_pos.mpr (lt_of_le_of_ne (hx b pb) nb)) ub
  refine ⟨step b,pos,?_,?_,?_⟩
  · intro w hw
    rw [ray]
    by_cases p : 0 < score u w
    · have le := (le_div_iff₀ p).mp (min w (mem_filter.mpr ⟨hw,p⟩))
      linarith
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos.le (not_lt.mp p))).trans
      (hx w hw)
  · intro w hw
    obtain ⟨pw,eq⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨pw,by rw [ray,null w hw,mul_zero,add_zero,eq]⟩
  intro sub
  have new : b ∈ active P H (x + step b • u) := by
    apply mem_filter.mpr
    refine ⟨pb,?_⟩
    rw [ray,show step b = _ from rfl,div_mul_cancel₀ _ ub.ne']
    ring
  exact nb (mem_filter.mp (sub new)).2


lemma short_ray (hx : Feasible P H x) (u : Profile D)
    (null : ∀ w ∈ active P H x, score u w = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → Feasible P H (x+s•u) := by
  by_cases dir : ∃ w ∈ P, 0 < score u w
  · obtain ⟨t,p,ht,_⟩ := boundary hx u null dir
    refine ⟨t,p,?_⟩
    intro s ps le w hw
    rw [ray]
    by_cases pos : 0 ≤ score u w
    · have h := ht w hw
      rw [ray] at h
      exact (add_le_add_right (mul_le_mul_of_nonneg_right le pos) _).trans h
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ps (le_of_not_ge pos))).trans
      (hx w hw)
  refine ⟨1,zero_lt_one,?_⟩
  intro s ps _ w hw
  rw [ray]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ps
    (not_lt.mp (fun p => dir ⟨w,hw,p⟩)))).trans (hx w hw)

theorem vertex_unique (vx : Vertex P H x) (hits : active P H x ⊆ active P H y) : x = y := by
  have eq : ∀ w ∈ active P H x, score x w = score y w :=
    fun w h => (mem_filter.mp h).2.trans (mem_filter.mp (hits h)).2.symm
  obtain ⟨t,pt,ht⟩ := short_ray vx.1 (x-y) (fun w hw => by rw [sub,eq w hw,sub_self])
  obtain ⟨r,pr,hr⟩ := short_ray vx.1 (y-x) (fun w hw => by rw [sub,eq w hw,sub_self])
  have p := lt_min pt pr
  have e := vx.2 _ _ (ht (min t r) p.le (min_le_left _ _)) (hr (min t r) p.le (min_le_right _ _))
    (by ext; simp; ring)
  ext j
  have h := congrFun e j
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at h
  exact mul_left_cancel₀ p.ne' (by linarith)

theorem finite_vertices (P : Finset (Word D)) (H : Word D → ℝ) :
    ∃ V : Finset (Profile D), Vertices P H V := by
  let f : {x // Vertex P H x} → ↥P.powerset :=
    fun x => ⟨active P H x.val,mem_powerset.mpr (filter_subset _ _)⟩
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (vertex_unique x.property (le_of_eq (congrArg Subtype.val e)))
  let _ := Fintype.ofInjective f inj
  refine ⟨univ.image (fun x : {x // Vertex P H x} => x.val),?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact a.property
  exact fun h => mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩

lemma orient {a b : Profile D} (ne : a ≠ b) (w : Word D) :
    (score b w ≤ score a w ∧ ∃ i, b i < a i) ∨
    (score a w ≤ score b w ∧ ∃ i, a i < b i) := by
  by_cases ba : b ≤ a
  · refine Or.inl ⟨mono ba w,?_⟩
    by_contra! fail
    exact ne (le_antisymm fail ba)
  by_cases ab : a ≤ b
  · refine Or.inr ⟨mono ab w,?_⟩
    by_contra! fail
    exact ba fail
  rcases le_total (score a w) (score b w) with h|h
  · exact Or.inr ⟨h,by by_contra! fail; exact ba fail⟩
  exact Or.inl ⟨h,by by_contra! fail; exact ab fail⟩

lemma improve (axes : Axes P) (hx : Feasible P H x) (nv : ¬ Vertex P H x) (w : Word D) :
    ∃ y, Feasible P H y ∧ active P H x ⊂ active P H y ∧ score x w ≤ score y w := by
  rw [Vertex,not_and] at nv
  specialize nv hx
  push Not at nv
  obtain ⟨a,b,ha,hb,eq,ne⟩ := nv
  have null (u) (hu : u ∈ active P H x) : score a u = score b u := by
    obtain ⟨pu,eu⟩ := mem_filter.mp hu
    have mid := congrArg (fun z => score z u) eq
    change score (a+b) u = score (x+x) u at mid
    rw [add,add,eu] at mid
    linarith [ha u pu,hb u pu]
  have dir : ∃ v : Profile D, (∀ u ∈ active P H x, score v u = 0) ∧ 0 ≤ score v w ∧
      ∃ u ∈ P, 0 < score v u := by
    rcases orient ne w with ⟨le,i,hi⟩|⟨le,i,hi⟩
    · refine ⟨a-b,fun u hu => by rw [sub,null u hu,sub_self],by rw [sub];exact sub_nonneg.mpr le,
        axis i,axes i,?_⟩
      rw [coord,Pi.sub_apply]
      exact sub_pos.mpr hi
    refine ⟨b-a,fun u hu => by rw [sub,null u hu,sub_self],by rw [sub];exact sub_nonneg.mpr le,
      axis i,axes i,?_⟩
    rw [coord,Pi.sub_apply]
    exact sub_pos.mpr hi
  obtain ⟨v,ker,le,p⟩ := dir
  obtain ⟨t,pt,hy,ss⟩ := boundary hx v ker p
  exact ⟨_,hy,ss,by rw [ray]; exact le_add_of_nonneg_right (mul_nonneg pt.le le)⟩

/-- Choose a vertex preserving every observed equality and weakly
improving any one future score. -/
theorem vertex_extension {x : Profile D} (axes : Axes P) (hx : Feasible P H x) (w : Word D) :
    ∃ v, Vertex P H v ∧ active P H x ⊆ active P H v ∧ score x w ≤ score v w := by
  by_cases h : Vertex P H x
  · exact ⟨x,h,Subset.rfl,le_rfl⟩
  obtain ⟨y,hy,ss,le⟩ := improve axes hx h w
  obtain ⟨v,hv,f,m⟩ := vertex_extension axes hy w
  exact ⟨v,hv,ss.1.trans f,le.trans m⟩
termination_by P.card - (active P H x).card
decreasing_by
  have less := card_lt_card ss
  have := card_le_card (show active P H y ⊆ P from filter_subset _ _)
  omega


def expose (P : Finset (Word D)) (H : Word D → ℝ) (x : Profile D) : Word D :=
  ∑ w ∈ active P H x, w

lemma word_add (x : Profile D) (a b : Word D) :
    score x (a+b) = score x a + score x b := by
  simp [score,add_mul,sum_add_distrib]

lemma sum_score (x : Profile D) (S : Finset (Word D)) :
    score x (∑ w ∈ S, w) = ∑ w ∈ S, score x w := by
  induction S using Finset.induction_on with
  | empty => simp [score]
  | @insert a S h ih => rw [sum_insert h,word_add,ih,sum_insert h]

theorem exposes (vx : Vertex P H x) (hy : Feasible P H y) (ne : y ≠ x) :
    score y (expose P H x) < score x (expose P H x) := by
  have miss : ¬ active P H x ⊆ active P H y :=
    fun h => ne (vertex_unique vx h).symm
  obtain ⟨u,hu,nu⟩ := not_subset.mp miss
  unfold expose
  rw [sum_score,sum_score]
  refine sum_lt_sum (fun w hw =>
    (hy w (mem_filter.mp hw).1).trans_eq (mem_filter.mp hw).2.symm) ⟨u,hu,?_⟩
  rw [(mem_filter.mp hu).2]
  exact lt_of_le_of_ne (hy u (mem_filter.mp hu).1)
    (fun t => nu (mem_filter.mpr ⟨(mem_filter.mp hu).1,t⟩))

def lowered (x : Profile D) (i : D) : Profile D :=
  fun j => x j - if j = i then 1 else 0

def pool (V : Finset (Profile D)) (v : Profile D) :=
  V.erase v ∪ univ.image (lowered v)

theorem pool_safe (vv : Vertices P H V) {v : Profile D} (hv : v ∈ V)
    (mem : x ∈ pool V v) : Feasible P H x ∧ x ≠ v := by
  rcases mem_union.mp mem with e|u
  · exact ⟨((vv x).mp (mem_erase.mp e).2).1,(mem_erase.mp e).1⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  have low : lowered v i ≤ v := by
    intro j
    simp only [lowered]
    exact sub_le_self _ (by split <;> simp)
  refine ⟨fun w hw => (mono low w).trans (((vv v).mp hv).1 w hw),?_⟩
  intro eq
  have h := congrFun eq i
  simp [lowered] at h

theorem avoid_vertex (axes : Axes P) (vv : Vertices P H V) {v : Profile D} (hv : v ∈ V)
    (hx : Feasible P H x) (ne : x ≠ v) :
    ∃ y ∈ pool V v, active P H x ⊆ active P H y := by
  by_cases le : x ≤ v
  · obtain ⟨i,hi⟩ : ∃ i, x i < v i := by
      by_contra! fail
      exact ne (le_antisymm le fail)
    refine ⟨lowered v i,mem_union_right _ (mem_image_of_mem _ (mem_univ _)),?_⟩
    intro w hw
    obtain ⟨pw,eq⟩ := mem_filter.mp hw
    have h := ((vv v).mp hv).1 w pw
    have both : score v w = H w := le_antisymm h (eq.symm.trans_le (mono le w))
    have zero : w i = 0 := by
      by_contra bad
      have greater : score x w < score v w := sum_lt_sum
        (fun j _ => mul_le_mul_of_nonneg_left (le j) (Nat.cast_nonneg _))
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left hi (Nat.cast_pos.mpr (Nat.pos_of_ne_zero bad))⟩
      exact greater.ne (eq.trans both.symm)
    refine mem_filter.mpr ⟨pw,?_⟩
    rw [← both]
    apply sum_congr rfl
    intro j _
    by_cases ji : j = i
    · simp [ji,zero]
    simp [lowered,ji]
  obtain ⟨i,hi⟩ : ∃ i, v i < x i := by
    by_contra! fail
    exact le fail
  obtain ⟨y,vy,hits,ge⟩ := vertex_extension axes hx (axis i)
  rw [coord,coord] at ge
  exact ⟨y,mem_union_left _ (mem_erase.mpr
    ⟨fun e => (hi.trans_le ge).ne (congrFun e.symm i),(vv y).mpr vy⟩),hits⟩


def Hits (P : Finset (Word D)) (H : Word D → ℝ) (B : Finset (Profile D)) :=
  ∀ w ∈ P, ∃ x ∈ B, score x w = H w

def Matches (P : Finset (Word D)) (H : Word D → ℝ) (B : Finset (Profile D)) :=
  (∀ x ∈ B, Feasible P H x) ∧ Hits P H B

def Small (P : Finset (Word D)) (H : Word D → ℝ) (m : ℕ) (B : Finset (Profile D)) :=
  B.card ≤ m ∧ Matches P H B

/-- The finite test τ(U) ≤ m. -/
def Test (P : Finset (Word D)) (H : Word D → ℝ) (m : ℕ) (U : Finset (Profile D)) :=
  ∃ B ⊆ U, B.card ≤ m ∧ Hits P H B

def Forced (P : Finset (Word D)) (H : Word D → ℝ) (m : ℕ) (x : Profile D) :=
  ∀ B, Small P H m B → x ∈ B

def Z (P : Finset (Word D)) (H : Word D → ℝ) (m : ℕ) (V : Finset (Profile D)) :=
  V.filter fun x => ¬ Test P H m (pool V x)

variable {m : ℕ} {B U : Finset (Profile D)}

lemma compress (hits : Hits P H B) (U : Finset (Profile D))
    (can : ∀ x ∈ B, ∃ y ∈ U, active P H x ⊆ active P H y) : Test P H B.card U := by
  choose f mem le using (fun x : B => can x.val x.property)
  refine ⟨univ.image f,?_,card_image_le.trans (by simp),?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  intro w hw
  obtain ⟨x,hx,eq⟩ := hits w hw
  exact ⟨f ⟨x,hx⟩,mem_image_of_mem _ (mem_univ _),
    (mem_filter.mp (le ⟨x,hx⟩ (mem_filter.mpr ⟨hw,eq⟩))).2⟩

lemma relax {n : ℕ} (test : Test P H m U) (le : m ≤ n) : Test P H n U := by
  obtain ⟨A,a,h,t⟩ := test
  exact ⟨A,a,h.trans le,t⟩

theorem realization (axes : Axes P) (vv : Vertices P H V) (m : ℕ) :
    (∃ B, Small P H m B) ↔ Test P H m V := by
  constructor
  · rintro ⟨B,le,mem,hits⟩
    refine relax (compress hits V ?_) le
    intro x hx
    obtain ⟨v,vertex,h,_⟩ := vertex_extension axes (mem x hx) 0
    exact ⟨v,(vv v).mpr vertex,h⟩
  rintro ⟨B,s,le,hits⟩
  exact ⟨B,le,fun x hx => ((vv x).mp (s hx)).1,hits⟩

theorem avoids (axes : Axes P) (vv : Vertices P H V) (hv : x ∈ V) (m : ℕ) :
    (∃ B, Small P H m B ∧ x ∉ B) ↔ Test P H m (pool V x) := by
  constructor
  · rintro ⟨B,⟨le,mem,hits⟩,out⟩
    refine relax (compress hits (pool V x) ?_) le
    intro y hy
    exact avoid_vertex axes vv hv (mem y hy) (fun e => out (e ▸ hy))
  rintro ⟨B,s,le,hits⟩
  exact ⟨B,⟨le,fun y hy => (pool_safe vv hv (s hy)).1,hits⟩,
    fun hx => (pool_safe vv hv (s hx)).2 rfl⟩

theorem forced_iff (axes : Axes P) (vv : Vertices P H V) (existsB : ∃ B, Small P H m B)
    (x : Profile D) : Forced P H m x ↔ x ∈ Z P H m V := by
  constructor
  · intro forced
    obtain ⟨B,s,le,hits⟩ := (realization axes vv m).mp existsB
    have hv := s (forced B ⟨le,fun y hy => ((vv y).mp (s hy)).1,hits⟩)
    refine mem_filter.mpr ⟨hv,?_⟩
    intro test
    obtain ⟨A,h,out⟩ := (avoids axes vv hv m).mpr test
    exact out (forced A h)
  intro hx B h
  obtain ⟨hv,no⟩ := mem_filter.mp hx
  by_contra out
  exact no ((avoids axes vv hv m).mp ⟨B,h,out⟩)


/-- Each profile that wins strictly on some word is indispensable. -/
def basis (B : Finset (Profile D)) :=
  B.filter fun x => ∃ w : Word D, ∀ y ∈ B, y ≠ x → score y w < score x w

/-- Every value of B is bounded by some value of A on the same word. -/
def Bounds (A B : Finset (Profile D)) :=
  ∀ w : Word D, ∀ x ∈ B, ∃ y ∈ A, score x w ≤ score y w

/-- All matching lists agree in all directions. Both orders of each
pair of lists occur in the universal quantifier. -/
def Determines (P : Finset (Word D)) (H : Word D → ℝ) (m : ℕ) :=
  ∀ A B, Small P H m A → Small P H m B → Bounds A B

theorem forced_basis (axes : Axes P) (vv : Vertices P H V) (existsB : ∃ B, Small P H m B)
    (x : Profile D) : (∀ B, Small P H m B → x ∈ basis B) ↔ x ∈ Z P H m V := by
  constructor
  · intro always
    exact (forced_iff axes vv existsB x).mp (fun B h => (mem_filter.mp (always B h)).1)
  intro hx B h
  exact mem_filter.mpr ⟨(forced_iff axes vv existsB x).mpr hx B h,
    expose P H x,fun y hy ne => exposes ((vv x).mp (mem_filter.mp hx).1) (h.2.1 y hy) ne⟩

lemma subset (axes : Axes P) (vv : Vertices P H V) (h : Small P H m B) :
    Z P H m V ⊆ B :=
  fun x hx => (forced_iff axes vv ⟨B,h⟩ x).mpr hx B h

lemma must (axes : Axes P) (vv : Vertices P H V) (det : Determines P H m)
    (h : Small P H m B) (inV : B ⊆ V) : B = Z P H m V := by
  refine Subset.antisymm ?_ (subset axes vv h)
  intro x hx
  apply (forced_iff axes vv ⟨B,h⟩ x).mp
  intro C hc
  obtain ⟨y,hy,le⟩ := det C B hc h (expose P H x) x hx
  have eq : y = x := by
    by_contra ne
    exact le.not_gt (exposes ((vv x).mp (inV hx)) (hc.2.1 y hy) ne)
  exact eq ▸ hy

lemma complete (axes : Axes P) (vv : Vertices P H V) (h : Small P H m B)
    (stop : (Z P H m V).card = m ∨ Z P H m V = V) : Bounds (Z P H m V) B := by
  rcases stop with full|all
  · have e := eq_of_subset_of_card_le (subset axes vv h) (h.1.trans_eq full.symm)
    rw [e]
    exact fun _ x hx => ⟨x,hx,le_rfl⟩
  rw [all]
  intro w x hx
  obtain ⟨y,hy,_,le⟩ := vertex_extension axes (h.2.1 x hx) w
  exact ⟨y,(vv y).mpr hy,le⟩

theorem determines_iff (axes : Axes P) (vv : Vertices P H V)
    (existsB : ∃ B, Small P H m B) :
    Determines P H m ↔ (Z P H m V).card = m ∨ Z P H m V = V := by
  constructor
  · intro det
    obtain ⟨A,s,le,hits⟩ := (realization axes vv m).mp existsB
    have h : Small P H m A := ⟨le,fun y hy => ((vv y).mp (s hy)).1,hits⟩
    have eq := must axes vv det h s
    rw [← eq]
    rcases lt_or_eq_of_le le with lt|e
    · right
      apply Subset.antisymm s
      intro v hv
      have ok : Small P H m (insert v A) := by
        refine ⟨(card_insert_le _ _).trans lt,?_,?_⟩
        · intro x hx
          exact ((vv x).mp ((insert_subset hv s) hx)).1
        intro w hw
        obtain ⟨y,hy,ey⟩ := hits w hw
        exact ⟨y,mem_insert_of_mem hy,ey⟩
      have ins := (must axes vv det ok (insert_subset hv s)).trans eq.symm
      rw [← ins]
      exact mem_insert_self _ _
    exact Or.inl e
  intro stop A B ha hb w x hx
  obtain ⟨y,hy,le⟩ := complete axes vv hb stop w x hx
  exact ⟨y,subset axes vv ha hy,le⟩

theorem decode (axes : Axes P) (vv : Vertices P H V) (h : Small P H m B)
    (stop : (Z P H m V).card = m ∨ Z P H m V = V) :
    basis B = Z P H m V ∧ Bounds (Z P H m V) B ∧ Bounds B (Z P H m V) := by
  have b := complete axes vv h stop
  refine ⟨?_,b,fun _ x hx => ⟨x,subset axes vv h hx,le_rfl⟩⟩
  apply Subset.antisymm _ (fun x hx => (forced_basis axes vv ⟨B,h⟩ x).mpr hx B h)
  intro x hx
  obtain ⟨mem,w,win⟩ := mem_filter.mp hx
  obtain ⟨y,hy,le⟩ := b w x mem
  have e : y = x := by
    by_contra ne
    exact le.not_gt (win y (subset axes vv h hy) ne)
  exact e ▸ hy


def SingleFace (P : Finset (Word D)) (H : Word D → ℝ) (v : Profile D) :=
  ∃ w ∈ P, Feasible P H v ∧ score v w = H w ∧
    ∀ x, Feasible P H x → score x w = H w → x = v

theorem unrestricted (existsB : ∃ B, Matches P H B) (v : Profile D) :
    (∀ B, Matches P H B → v ∈ B) ↔ SingleFace P H v := by
  constructor
  · intro force
    obtain ⟨A,h⟩ := existsB
    by_contra fail
    have alt (w : P) : ∃ x, Feasible P H x ∧ score x w.val = H w.val ∧ x ≠ v := by
      by_contra! bad
      obtain ⟨x,hx,e⟩ := h.2 _ w.property
      have eq := bad x (h.1 _ hx) e
      exact fail ⟨w.val,w.property,eq ▸ h.1 _ hx,eq ▸ e,bad⟩
    choose f mem hit ne using alt
    have good : Matches P H (univ.image f) := by
      constructor
      · intro x hx
        obtain ⟨w,_,rfl⟩ := mem_image.mp hx
        exact mem w
      intro w hw
      exact ⟨f ⟨w,hw⟩,mem_image_of_mem _ (mem_univ _),hit ⟨w,hw⟩⟩
    obtain ⟨w,_,e⟩ := mem_image.mp (force _ good)
    exact ne w e
  rintro ⟨w,hw,_,_,uniq⟩ B h
  obtain ⟨x,hx,eq⟩ := h.2 _ hw
  exact uniq x (h.1 _ hx) eq ▸ hx

theorem unrestricted_pool (axes : Axes P) (vv : Vertices P H V)
    (existsB : ∃ B, Matches P H B) {v : Profile D} (hv : v ∈ V) :
    SingleFace P H v ↔ ¬ Hits P H (pool V v) := by
  rw [← unrestricted existsB]
  constructor
  · intro force hit
    exact (pool_safe vv hv (force _
      ⟨fun _ h => (pool_safe vv hv h).1,hit⟩)).2 rfl
  intro bad B h
  by_contra out
  obtain ⟨A,s,_,hit⟩ := (avoids axes vv hv B.card).mp ⟨B,⟨le_rfl,h⟩,out⟩
  apply bad
  intro w hw
  obtain ⟨y,hy,e⟩ := hit w hw
  exact ⟨y,s hy,e⟩

/-- A single finite test at the stated budget covers all cap sizes. -/
theorem decoder (D : Type) [Fintype D] (N : ℕ) (pos : 0 < N) (H : Word D → ℝ) :
    ∃ V : Finset (Profile D), Vertices (budget D N) H V ∧
      ∀ m : ℕ, ((∃ B, Small (budget D N) H m B) ↔ Test (budget D N) H m V) ∧
      (Test (budget D N) H m V →
        (∀ x, Forced (budget D N) H m x ↔ x ∈ Z (budget D N) H m V) ∧
        (Determines (budget D N) H m ↔
          (Z (budget D N) H m V).card = m ∨ Z (budget D N) H m V = V) ∧
        (Determines (budget D N) H m → ∀ B, Small (budget D N) H m B →
          basis B = Z (budget D N) H m V ∧ Bounds (Z (budget D N) H m V) B ∧
          Bounds B (Z (budget D N) H m V))) := by
  have axes := prefix_axes (D := D) pos
  obtain ⟨V,vv⟩ := finite_vertices (budget D N) H
  refine ⟨V,vv,fun m => ⟨realization axes vv m,?_⟩⟩
  intro test
  have ex := (realization axes vv m).mpr test
  exact ⟨forced_iff axes vv ex,determines_iff axes vv ex,
    fun det B h => decode axes vv h ((determines_iff axes vv ex).mp det)⟩


/-- Enumerate subsystems of the measured equalities. Keep their unique
solutions when they satisfy all measured inequalities. -/
theorem vertex_test (P : Finset (Word D)) (H : Word D → ℝ) (x : Profile D) :
    Vertex P H x ↔ Feasible P H x ∧ ∃ S ∈ P.powerset,
      (∀ w ∈ S, score x w = H w) ∧
      ∀ y, (∀ w ∈ S, score y w = H w) → y = x := by
  constructor
  · intro h
    refine ⟨h.1,active P H x,mem_powerset.mpr (filter_subset _ _),
      fun w hw => (mem_filter.mp hw).2,?_⟩
    intro y hy
    exact (vertex_unique h (fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,hy w hw⟩)).symm
  rintro ⟨feas,S,sub,eq,unique⟩
  refine ⟨feas,?_⟩
  intro a b ha hb mid
  have both (w) (hw : w ∈ S) : score a w = H w ∧ score b w = H w := by
    have same := congrArg (fun z => score z w) mid
    change score (a+b) w = score (x+x) w at same
    rw [add,add,eq w hw] at same
    have pw := mem_powerset.mp sub hw
    constructor <;> linarith [ha w pw,hb w pw]
  exact (unique a (fun w h => (both w h).1)).trans
    (unique b (fun w h => (both w h).2)).symm

theorem vertex_bound (vv : Vertices P H V) : V.card ≤ 2 ^ P.card := by
  have inj : Set.InjOn (active P H) (↑V) :=
    fun x hx y _ eq => vertex_unique ((vv x).mp hx) (le_of_eq eq)
  rw [← card_image_of_injOn inj,← card_powerset]
  apply card_le_card
  intro S h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact mem_powerset.mpr (filter_subset _ _)

/-- A single numerical envelope attained by every matching list. -/
def Envelope (B : Finset (Profile D)) (G : Word D → ℝ) :=
  ∀ w, (∀ x ∈ B, score x w ≤ G w) ∧ ∃ x ∈ B, score x w = G w

theorem common_envelope [Nonempty D] (axes : Axes P) (existsB : ∃ B, Small P H m B) :
    Determines P H m ↔ ∃ G, ∀ B, Small P H m B → Envelope B G := by
  constructor
  · intro det
    obtain ⟨B,h⟩ := existsB
    obtain ⟨i⟩ := ‹Nonempty D›
    obtain ⟨u,hu,_⟩ := h.2.2 _ (axes i)
    choose f mem top using (fun w : Word D =>
      exists_max_image B (fun x => score x w) ⟨u,hu⟩)
    refine ⟨fun w => score (f w) w,?_⟩
    intro A ha w
    have le (x : Profile D) (hx : x ∈ A) : score x w ≤ score (f w) w := by
      obtain ⟨y,hy,t⟩ := det B A h ha w x hx
      exact t.trans (top w y hy)
    obtain ⟨y,hy,t⟩ := det A B ha h w (f w) (mem w)
    exact ⟨le,y,hy,le_antisymm (le y hy) t⟩
  rintro ⟨G,agree⟩ A B ha hb w x hx
  obtain ⟨y,hy,e⟩ := (agree A ha w).2
  exact ⟨y,hy,((agree B hb w).1 _ hx).trans_eq e.symm⟩

end Graviterra.Decoder

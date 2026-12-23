module
public import TetraStereo.Height
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Graviterra · Geometric input for the height obstruction

Use the real coordinates determined by the four negative primitive top
directions. The finite set P gives the residues of the superlattice.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Height
open Finset
open scoped Classical

def unit (i : Fin 4) : Point := fun j => if j = i then 1 else 0
def vertices (C : Finset Point) (q : Point) : Finset Point := insert 0 (insert q C)
def Hull (A : Finset Point) (x : Point) :=
  ∀ f : Point →ₗ[ℝ] ℝ, ∀ b : ℝ, (∀ v ∈ A, b ≤ f v) → b ≤ f x

/-- Simple top in primitive edge coordinates. The four anchors and upper
orthant inequalities are the coordinate data of the four top edges.
Hull means the intersection of all closed supporting half-spaces. -/
structure Geometry (L : AddSubgroup Point) (P H C : Finset Point) (q : Point)
    (g : Point → Point →ₗ[ℝ] ℝ) : Prop where
  integers : ∀ v : Fin 4 → ℤ, (fun i => (v i : ℝ)) ∈ L
  all : AllClasses L P
  classes : ∀ u, u ∈ H ↔ u ∈ L ∧ Box u ∧ Integral u
  lattice : ∀ x ∈ vertices C q, x ∈ L
  upper : ∀ x ∈ vertices C q, ∀ i, x i ≤ q i
  axes : ∀ i, q - unit i ∈ C
  parity : ∀ x ∈ L, ∃ p ∈ vertices C q, ∃ y ∈ L, y + y = x + p
  empty : ∀ x ∈ L, Hull (vertices C q) x → x ∈ vertices C q
  exposed : ∀ v ∈ C, g v v = 0 ∧ 0 < g v q ∧ ∀ w ∈ C, w ≠ v → 0 < g v w

variable {L : AddSubgroup Point} {P H C : Finset Point} {q u v : Point}
  {g : Point → Point →ₗ[ℝ] ℝ}

theorem top_vertex (C : Finset Point) (q : Point) : q ∈ vertices C q := by simp [vertices]
theorem contact {x : Point} (hx : x ∈ C) : x ∈ vertices C q := by simp [vertices,hx]

theorem unit_in (r : Geometry L P H C q g) (i : Fin 4) : unit i ∈ L := by
  unfold unit; simpa using r.integers (fun j => if j = i then 1 else 0)

theorem unit_inj : Function.Injective unit := by
  intro i j e
  by_contra hn
  have h := congrFun e i
  simp [unit,hn] at h

theorem box_finite (r : Geometry L P H C q g) (B : ℝ) :
    ∃ S : Finset Point, ∀ z ∈ L, (∀ i, |z i| ≤ B) → z ∈ S := by
  let I := Finset.Icc ⌊-B⌋ ⌊B⌋
  let T := Fin 4 → ↥I
  let f : Point × T → Point := fun z i => z.1 i + ((z.2 i).val : ℝ)
  refine ⟨(P ×ˢ (univ : Finset T)).image f,?_⟩
  intro z hz le
  have floor_mem (i) : ⌊z i⌋ ∈ I :=
    mem_Icc.mpr ⟨Int.floor_mono (abs_le.mp (le i)).1,Int.floor_mono (abs_le.mp (le i)).2⟩
  have zp : part z ∈ P := (r.all _).mpr
    ⟨L.sub_mem hz (r.integers fun i => ⌊z i⌋),part_box _⟩
  exact mem_image.mpr ⟨(part z,fun i => ⟨⌊z i⌋,floor_mem i⟩),
    mem_product.mpr ⟨zp,mem_univ _⟩,funext fun _ => Int.fract_add_floor _⟩

/-- A terminal invariant class of the averaging map is contained in
every supporting half-space of the digit set A. -/
theorem trapped (A S : Finset Point) (ne : S.Nonempty)
    (step : ∀ x ∈ S, ∃ p ∈ A, ∃ y ∈ S, y+y=x+p) :
    ∃ x ∈ S, Hull A x := by
  let closed := fun T : Finset Point =>
    T.Nonempty ∧ ∀ x ∈ T, ∃ p ∈ A, ∃ y ∈ T, y+y=x+p
  let family := S.powerset.filter closed
  have fam : S ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S), ne, step⟩
  obtain ⟨T,hT,minT⟩ := exists_min_image family card ⟨S,fam⟩
  obtain ⟨inc,nT,nextT⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp inc
  obtain ⟨x,hx⟩ := nT
  refine ⟨x,sub hx,?_⟩
  intro f b support
  let U := T.filter (fun z => b ≤ f z)
  have nonempty : U.Nonempty := by
    obtain ⟨z,hz,maxz⟩ := exists_max_image T f ⟨x,hx⟩
    obtain ⟨p,hp,y,hy,e⟩ := nextT z hz
    have eq := congrArg f e
    rw [map_add,map_add] at eq
    exact ⟨z,mem_filter.mpr ⟨hz,by linarith [support p hp,maxz y hy]⟩⟩
  have su : U ⊆ T := filter_subset _ _
  have member : U ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans su sub), nonempty, ?_⟩
    intro z hz
    obtain ⟨p,hp,y,hy,e⟩ := nextT z (su hz)
    have eq := congrArg f e
    rw [map_add,map_add] at eq
    exact ⟨p,hp,y,mem_filter.mpr ⟨hy,by linarith [support p hp,(mem_filter.mp hz).2]⟩,e⟩
  have eq := eq_of_subset_of_card_le su (minT U member)
  have : x ∈ U := eq.symm ▸ hx
  exact (mem_filter.mp this).2

theorem weak (r : Geometry L P H C q g) (hv : v ∈ C)
    (hu : u ∈ vertices C q) : 0 ≤ g v u := by
  obtain ⟨eq,p,e⟩ := r.exposed v hv
  simp only [vertices,mem_insert] at hu
  rcases hu with rfl|rfl|hu
  · simp
  · exact p.le
  by_cases ne : u = v
  · rw [ne,eq]
  exact (e u hu ne).le

/-- Averaging with a parity-matching point forces every strict solution
to dominate the top, also in signed real edge coordinates. -/
theorem descend (r : Geometry L P H C q g) (hu : u ∈ L)
    (win : ∀ v ∈ C, 0 < g v u) (i : Fin 4) : q i ≤ u i := by
  by_contra! low
  let A := vertices C q
  let M := (insert u A) ×ˢ (univ : Finset (Fin 4))
  let cost : Point × Fin 4 → ℝ := fun x => |x.1 x.2|
  obtain ⟨a,_,b⟩ := exists_max_image M cost
    ⟨(u,i),mem_product.mpr ⟨mem_insert_self _ _,mem_univ _⟩⟩
  obtain ⟨W,w⟩ := box_finite r (cost a)
  let S := W.filter fun z => z ∈ L ∧ (∀ j, |z j| ≤ cost a) ∧
    (∀ v ∈ C, 0 < g v z) ∧ z i < q i
  have bu : ∀ j, |u j| ≤ cost a := fun j =>
    b (u,j) (mem_product.mpr ⟨mem_insert_self _ _,mem_univ _⟩)
  have ne : S.Nonempty := ⟨u,mem_filter.mpr ⟨w u hu bu,hu,bu,win,low⟩⟩
  have step : ∀ x ∈ S, ∃ p ∈ A, ∃ y ∈ S, y+y=x+p := by
    intro x hx
    obtain ⟨lx,bx,wx,lo⟩ := (mem_filter.mp hx).2
    obtain ⟨p,hp,y,hy,e⟩ := r.parity x lx
    have by' (j) : |y j| ≤ cost a := by
      have eq := congrFun e j
      simp only [Pi.add_apply] at eq
      have bp : |p j| ≤ cost a :=
        b (p,j) (mem_product.mpr ⟨mem_insert_of_mem hp,mem_univ _⟩)
      apply abs_le.mpr
      obtain ⟨bp₁,bp₂⟩ := abs_le.mp bp
      obtain ⟨bx₁,bx₂⟩ := abs_le.mp (bx j)
      constructor <;> linarith
    refine ⟨p,hp,y,mem_filter.mpr ⟨w y hy by',hy,by',?_,?_⟩,e⟩
    · intro v hv
      have eq := congrArg (g v) e
      rw [map_add,map_add] at eq
      linarith [wx v hv,weak r hv hp]
    · have eq := congrFun e i
      simp only [Pi.add_apply] at eq
      linarith [r.upper p hp i]
  obtain ⟨x,hx,hull⟩ := trapped A S ne step
  obtain ⟨lx,_,wx,lo⟩ := (mem_filter.mp hx).2
  have vx := r.empty _ lx hull
  simp only [vertices,mem_insert] at vx
  rcases vx with rfl|rfl|cx
  · simpa using wx _ (r.axes 0)
  · exact (lt_irrefl _ lo)
  · exact (wx _ cx).ne (r.exposed _ cx).1.symm


theorem pair_dom (r : Geometry L P H C q g) (hu : u ∈ C) (hv : v ∈ C) (ne : u ≠ v) :
    ∀ i, q i ≤ u i + v i := by
  have hx := L.add_mem (r.lattice _ (contact hu)) (r.lattice _ (contact hv))
  refine descend r hx ?_
  intro w hw
  change 0 < g w (u+v)
  rw [map_add]
  by_cases e : u = w
  · subst w
    rw [(r.exposed _ hu).1,zero_add]
    exact (r.exposed _ hu).2.2 v hv ne.symm
  exact add_pos_of_pos_of_nonneg ((r.exposed _ hw).2.2 u hu e)
    (weak r hw (contact hv))

theorem large₁ (r : Geometry L P H C q g) (i : Fin 4) : 1 ≤ q i := by
  obtain ⟨j,ne⟩ := exists_ne i
  have h := pair_dom r (r.axes i) (r.axes j) (by
    intro he;exact ne (unit_inj (sub_right_inj.mp he)).symm) i
  simp only [Pi.sub_apply,unit,ite_true] at h
  simp [ne.symm] at h
  linarith

theorem unit_sum (z : Point) (f : Point →ₗ[ℝ] ℝ) :
    f z = ∑ i, z i * f (unit i) := by
  have e : z = ∑ i, z i • unit i := by
    ext j
    simp [unit]
  conv_lhs => rw [e,map_sum]
  simp

theorem anchor_sum (q z : Point) (f : Point →ₗ[ℝ] ℝ) :
    f (anchor q z) = ∑ i, z i * f (q - unit i) := by
  have e : anchor q z = ht z • q - z := by ext i;simp [anchor]
  rw [e,map_sub,map_smul,smul_eq_mul,unit_sum z f]
  simp only [ht,map_sub,mul_sub,sum_sub_distrib,sum_mul]

theorem mix_ge (r : Geometry L P H C q g) (z : Point)
    (nn : ∀ i, 0 ≤ z i) (hz : anchor q z ∈ L)
    (i j : Fin 4) (ne : i ≠ j) (pi : 0 < z i) (pj : 0 < z j) :
    ∀ k, q k ≤ anchor q z k := by
  apply descend r hz
  intro v hv
  rw [anchor_sum]
  apply sum_pos' (fun k _ => mul_nonneg (nn k) (weak r hv (contact (r.axes k))))
  by_cases e : q - unit i = v
  · refine ⟨j,mem_univ _,mul_pos pj ((r.exposed _ hv).2.2 _ (r.axes _) ?_)⟩
    intro h
    exact ne (unit_inj (sub_right_inj.mp (e.trans h.symm)))
  exact ⟨i,mem_univ _,mul_pos pi ((r.exposed _ hv).2.2 _ (r.axes _) e)⟩

theorem primitive (r : Geometry L P H C q g) (z : Point) (b : Box z)
    (hz : anchor q z ∈ L) (i : Fin 4) (p : 0 < z i) :
    ∃ j, j ≠ i ∧ 0 < z j := by
  by_contra! h
  have only : ∀ j, j ≠ i → z j = 0 :=
    fun j ne => le_antisymm (h _ ne) (b _).1
  have form (f : Point →ₗ[ℝ] ℝ) : f (anchor q z) = z i * f (q-unit i) := by
    rw [anchor_sum, sum_eq_single_of_mem i (mem_univ _)
      (fun j _ ne => by rw [only j ne,zero_mul])]
  have x := r.empty _ hz (by
    intro f c hs
    rw [form]
    have a : c ≤ 0 := by simpa using hs 0 (by simp [vertices])
    have d := hs _ (contact (r.axes i))
    nlinarith [(b i).2])
  have gx (v) (hv : v ∈ C) := r.exposed v hv
  have proj (f : Point →ₗ[ℝ] ℝ) := form f
  obtain ⟨j,ne⟩ := exists_ne i
  have oth : 0 < g (q-unit j) (q-unit i) :=
    (gx _ (r.axes j)).2.2 _ (r.axes i)
      (fun h => ne (unit_inj (sub_right_inj.mp h)).symm)
  have v : anchor q z = q - unit i := by
    simp only [vertices,mem_insert] at x
    rcases x with e|e|cx
    · have f := form (g (q-unit j))
      rw [e,map_zero] at f
      exact False.elim ((mul_pos p oth).ne f)
    · have f := form (g (q-unit i))
      rw [e,(gx _ (r.axes i)).1,mul_zero] at f
      exact False.elim ((gx _ (r.axes i)).2.1.ne f.symm)
    by_contra hn
    have f := form (g (q-unit i))
    rw [(gx _ (r.axes i)).1,mul_zero] at f
    exact ((gx _ (r.axes i)).2.2 _ cx hn).ne f.symm
  have f := proj (g (q-unit j))
  rw [v] at f
  exact (mul_lt_of_lt_one_left oth (b i).2).ne f.symm


theorem simplex_weak (q u : Point) (f : Point →ₗ[ℝ] ℝ) (c : ℝ)
    (nn : ∀ i, 0 ≤ u i) (low : ht u ≤ 1)
    (top : c ≤ f q) (axes : ∀ i, c ≤ f (q - unit i)) :
    c ≤ f (q-u) := by
  have h : ∑ i, u i * f (unit i) ≤ ∑ i, u i * (f q-c) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (nn i)
    have a := axes i
    rw [map_sub] at a
    linarith
  rw [map_sub,unit_sum u f]
  rw [← sum_mul] at h
  exact le_sub_comm.mp (h.trans (mul_le_of_le_one_left (sub_nonneg.mpr top) low))

theorem simplex (r : Geometry L P H C q g) (x : Point) (hx : x ∈ L)
    (b : Box x) (nz : x ≠ 0) : 1 < ht x := by
  by_contra! low
  have lx := L.sub_mem (r.lattice q (top_vertex _ _)) hx
  have hull : Hull (vertices C q) (q-x) := fun f c h =>
    simplex_weak q x f c (fun i => (b i).1) low (h _ (top_vertex _ _))
      (fun i => h _ (contact (r.axes i)))
  have v := r.empty _ lx hull
  simp only [vertices,mem_insert] at v
  rcases v with z|z|cx
  · have e := congrFun z 0
    simp only [Pi.sub_apply,Pi.zero_apply] at e
    linarith [(b 0).2,large₁ r 0]
  · exact nz (sub_eq_self.mp z)
  have ne (i) : q-unit i ≠ q-x := by
    intro he
    have e := congrFun he i
    simp only [Pi.sub_apply,unit,ite_true] at e
    linarith [(b i).2]
  obtain ⟨eq,pos,strict⟩ := r.exposed _ cx
  let f := g (q-x)
  obtain ⟨i,_,small⟩ := exists_min_image (univ : Finset (Fin 4))
    (fun j => f (q-unit j)) univ_nonempty
  have m := simplex_weak q x f (min (f q) (f (q-unit i))) (fun j => (b j).1)
    low (min_le_left _ _) (fun j => (min_le_right _ _).trans (small j (mem_univ _)))
  exact (lt_of_lt_of_le (lt_min pos (strict _ (r.axes i) (ne i))) m).ne eq.symm

theorem residues (r : Geometry L P H C q g) : Residues L H :=
  ⟨r.integers,simplex r,r.classes⟩

theorem odd (r : Geometry L P H C q g) (i : Fin 4) :
    ∃ x ∈ L, ∀ y ∈ L, x i ≠ y i + y i := by
  let S := (insert (unit i) P).filter fun x => 0 < x i
  have nonempty : S.Nonempty := ⟨unit i,mem_filter.mpr ⟨mem_insert_self _ _, by simp [unit]⟩⟩
  obtain ⟨x,hx,le⟩ := exists_min_image S (fun z => z i) nonempty
  have small := le (unit i) (mem_filter.mpr ⟨mem_insert_self _ _,by simp [unit]⟩)
  simp only [unit,ite_true] at small
  obtain ⟨hc,hp⟩ := mem_filter.mp hx
  refine ⟨x,?_,?_⟩
  · rcases mem_insert.mp hc with rfl|hc
    · exact unit_in r _
    · exact ((r.all x).mp hc).1
  intro y hy e
  have py : part y i = y i :=
    Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  have p : part y ∈ P := (r.all _).mpr ⟨part_mem (residues r) hy,part_box _⟩
  have h := le (part y) (mem_filter.mpr ⟨mem_insert_of_mem p,by linarith⟩)
  linarith


theorem half_forbidden (r : Geometry L P H C q g) (i j : Fin 4) (ne : i ≠ j)
    (x : Point) (hx : x ∈ L) (e : x+x=unit i+unit j) : False := by
  have eq (k) := congrFun e k
  simp only [Pi.add_apply,unit] at eq
  have b : Box x := by
    intro k
    have h := eq k
    split_ifs at h <;> first | exact (ne (by grind)).elim | constructor <;> linarith
  have nz : x ≠ 0 := by
    intro hz
    simpa [hz,ne] using eq i
  have h := congrArg ht e
  have d (l) : ht (unit l) = 1 := by simp [ht,unit]
  rw [ht_add,ht_add,d,d] at h
  linarith [simplex r x hx b nz]

theorem top_large (r : Geometry L P H C q g) (i : Fin 4) : 1 < q i := by
  by_contra! upper
  have one := le_antisymm upper (large₁ r i)
  have restrict (p : Point) (hp : p ∈ vertices C q) (h : p i ≠ 1) :
      p ∈ ({0,q-unit i} : Finset Point) := by
    have low := r.upper p hp i
    simp only [vertices,mem_insert] at hp
    rcases hp with rfl|rfl|cp
    · simp
    · exact (h one).elim
    by_cases e : p = q-unit i
    · simp [e]
    have t := pair_dom r cp (r.axes i) e i
    simp only [Pi.sub_apply,unit,ite_true] at t
    exact (h (by linarith)).elim
  obtain ⟨x,hx,oddx⟩ := odd r i
  have info (j) := r.parity _ (L.add_mem hx (r.lattice _ (contact (r.axes j))))
  choose p hp y hy eq using info
  let A := (univ : Finset (Fin 4)).erase i
  let B : Finset Point := {0,q-unit i}
  have mp : Set.MapsTo p A B := by
    intro j hj
    have ne := (mem_erase.mp hj).1
    apply restrict _ (hp j)
    intro e
    apply oddx (y j-unit i) (L.sub_mem (hy j) (unit_in r i))
    have h := congrFun (eq j) i
    simp [unit,ne.symm,e,one] at h ⊢
    linarith
  have inj : Set.InjOn p A := by
    intro j _ k _ e
    by_contra ne
    apply half_forbidden r j k ne (y j - y k + unit j)
      (L.add_mem (L.sub_mem (hy j) (hy k)) (unit_in r _))
    ext l
    have e₁ := congrFun (eq j) l
    have e₂ := congrFun (eq k) l
    simp only [Pi.add_apply, Pi.sub_apply, e] at e₁ e₂ ⊢
    linarith
  have le := card_le_card_of_injOn p mp inj
  have ca : A.card = 3 := by simp [A]
  have cb : B.card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  omega

/-- No extra primitivity, descent or lower coordinate hypotheses are
needed to apply the integral-height obstruction in a simple frame. -/
theorem frame (r : Geometry L P H C q g) : Frame L H q :=
  ⟨residues r,r.lattice _ (top_vertex _ _),top_large r,primitive r,mix_ge r⟩

theorem simple_bound (r : Geometry L P H C q g) :
    (∃ a ∈ H, ∀ v ∈ H, ∃ k : ℕ, k < H.card ∧ v = part (k • a)) ∧
    (excess q = 0 ∨ excess q = 1) ∧
    2 * (H.card:ℝ) + 1 ≤ (1 + (excess q:ℝ)) * m q ∧
    (H.card:ℝ) < m q ∧
    ((∀ i, q i < m q / 2) → (H.card:ℝ) ≤ (m q - 1) / 2) := by
  have fr := frame r
  exact ⟨cyclic (residues r),(height_bound fr).1,(height_bound fr).2,
    strict_bound fr,small_bound fr⟩


def Affordable (C : Finset Point) (w : Point) (N : ℕ) :=
  (∀ i, 1 ≤ w i) ∧ ∀ x ∈ C, ∑ i, w i * x i ≤ N

theorem cost_bound (r : Geometry L P H C q g) {w : Point} {N : ℕ}
    (cost : Affordable C w N) : m q ≤ N := by
  let a := q - unit 0
  have low (i) : 0 < a i := by
    simp only [a,Pi.sub_apply,unit]
    split <;> linarith [top_large r i]
  have h : ht a = m q := by simp [a,m,ht,unit,sum_sub_distrib]
  rw [← h]
  exact (sum_le_sum (fun i _ => le_mul_of_one_le_left (low i).le
    (cost.1 i))).trans (cost.2 _ (r.axes 0))

theorem simple_index (r : Geometry L P H C q g) {w : Point} {N : ℕ}
    (cost : Affordable C w N) (budget : N ≤ 29)
    (det : P.card * (∏ i, q i) < 2 * (ht q - 1)^3) :
    P.card ≤ 1806 ∧ (H.card:ℝ) < m q ∧ m q ≤ N := by
  have low := cost_bound r cost
  have bound : (N:ℝ) ≤ 29 := by exact_mod_cast budget
  have le : ht q ≤ 30 := by unfold m at low; linarith
  exact ⟨index_cap q P.card (top_large r) le det,strict_bound (frame r),low⟩

end Graviterra.Height

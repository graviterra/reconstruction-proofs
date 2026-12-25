module
public import TetraStereo.Parity
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-!
# Graviterra · The finite premise problem and a win at the next budget
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- A gain row is the root score minus a rival's score. -/
def Premise (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, ∀ j, j ≠ i → 0 < total (g j) x.val)

/-- Every word of cost 1 through N is blocked. For each rival there is one such
word on which it beats the root strictly and the root beats every other rival strictly.
On some word of cost exactly N+1 the root beats every rival strictly. -/
def Exits (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, total (g i) x.val < 0 ∧
    ∀ j, j ≠ i → 0 < total (g j) x.val) ∧
  ∃ q : D → ℕ, cost q = N+1 ∧ ∀ i, 0 < total (g i) q

def H (d N : ℕ) : ℕ :=
  sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = n ∧ Premise N g}

def J (d N : ℕ) : ℕ :=
  sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = n ∧ Exits N g}

def P (d N : ℕ) := ∑ k ∈ range (min N d), Nat.choose d (k+1)

theorem budget (g : I → D → ℝ) (p : Premise N g) :
    Fintype.card I ≤ P (Fintype.card D) N := by
  apply budget_helly (v := g) (N := N)
  constructor
  · intro w h
    obtain ⟨i,le⟩ := p.1 w
    exact le.not_gt ((div_pos_iff_of_pos_right (pos_cost w)).mp (h i))
  intro i
  obtain ⟨w,win⟩ := p.2 i
  exact ⟨w,fun j hj => div_pos (win j hj) (pos_cost w)⟩

omit [Fintype I] in
theorem basic (g : I → D → ℝ) (p : Exits N g) : Premise N g := by
  refine ⟨p.1,fun i => ?_⟩
  obtain ⟨w,_,e⟩ := p.2.1 i
  exact ⟨w,e⟩

theorem le_H (g : I → D → ℝ) (p : Premise N g) :
    Fintype.card I ≤ H (Fintype.card D) N := by
  refine le_csSup ?_ ⟨I,D,inferInstance,inferInstance,g,rfl,rfl,p⟩
  refine ⟨P (Fintype.card D) N,?_⟩
  rintro n ⟨I',D',_,_,u,e,rfl,h⟩
  exact (budget u h).trans_eq (congrArg (fun d => P d N) e)

theorem le_J (g : I → D → ℝ) (p : Exits N g) :
    Fintype.card I ≤ J (Fintype.card D) N := by
  refine le_csSup ?_ ⟨I,D,inferInstance,inferInstance,g,rfl,rfl,p⟩
  refine ⟨P (Fintype.card D) N,?_⟩
  rintro n ⟨I',D',_,_,u,e,rfl,h⟩
  exact (budget u (basic u h)).trans_eq (congrArg (fun d => P d N) e)

theorem upper (d N : ℕ) : J d N ≤ H d N ∧ H d N ≤ P d N := by
  constructor
  · apply csSup_le'
    rintro n ⟨I,D,_,_,u,rfl,rfl,h⟩
    exact le_H u (basic u h)
  apply csSup_le'
  rintro n ⟨I,D,_,_,u,rfl,rfl,h⟩
  exact budget u h

lemma strengthen (g : D → ℝ) (s : Finset (D → ℕ)) :
    ∃ f : D → ℝ, (∀ x ∈ s, 0 < total g x → 0 < total f x) ∧
      (∀ x, 0 < cost x → total g x ≤ 0 → total f x < 0) := by
  let r := fun x => total g x / ((cost x : ℝ)+1)
  let A := s.filter (fun x => 0 < total g x)
  obtain ⟨ε,hε,min⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ A, ε ≤ r x := by
    by_cases hn : A.Nonempty
    · obtain ⟨x,hx,h⟩ := exists_min_image A r hn
      exact ⟨r x,div_pos (mem_filter.mp hx).2 (by positivity),h⟩
    exact ⟨1,by norm_num,fun x hx => (hn ⟨x,hx⟩).elim⟩
  let f := fun j => g j - ε
  have val x : total f x = total g x - (cost x : ℝ)*ε := by
    simp [total,f,mul_sub,sum_sub_distrib,← sum_mul,cost]
  refine ⟨f,?_,?_⟩
  · intro x hx h
    have t := min x (mem_filter.mpr ⟨hx,h⟩)
    have le := (le_div_iff₀ (by positivity : 0 < (cost x : ℝ)+1)).mp t
    rw [val]
    linarith
  intro x hp h
  rw [val]
  exact sub_neg.mpr (h.trans_lt (mul_pos (Nat.cast_pos.mpr hp) hε))

/-- For each old word, one inequality blocks it, preserves every
private witness except possibly its own and, if supplied, preserves
the designated future win. -/
def Cuts (v : I → Word D N) (q : D → ℕ) : Prop :=
  ∀ x : Word D N, ∃ i, ∃ f : D → ℝ, total f x.val ≤ 0 ∧
    (∀ j, j ≠ i → 0 < total f (v j).val) ∧ (cost q = N+1 → 0 < total f q)

theorem certify (v : I → Word D N) (q : D → ℕ) (cut : Cuts v q) :
    Fintype.card I ≤ H (Fintype.card D) N ∧
    (cost q = N+1 → Fintype.card I ≤ J (Fintype.card D) N) := by
  choose tag g no keep yes using cut
  let W := Word D N
  let blocked := fun s : Finset W => ∀ x : Word D N, ∃ z ∈ s, total (g z) x.val ≤ 0
  let pool := univ.powerset.filter blocked
  have hn : univ ∈ pool := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),fun x => ⟨x,mem_univ _,no x⟩⟩
  obtain ⟨A,hA,min⟩ := exists_min_image pool card ⟨_,hn⟩
  have cover := (mem_filter.mp hA).2
  have sur : Function.Surjective (fun a : A => tag a.val) := by
    intro i
    obtain ⟨z,hz,h⟩ := cover (v i)
    exact ⟨⟨z,hz⟩,Classical.byContradiction fun n => h.not_gt (keep z i (Ne.symm n))⟩
  have size := Fintype.card_le_of_surjective _ sur
  have witness (a : A) : ∃ x : Word D N, ∀ z ∈ A, z ≠ a.val → 0 < total (g z) x.val := by
    by_contra! bad
    have mem : A.erase a.val ∈ pool := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
      intro x
      obtain ⟨z,hz,ne,le⟩ := bad x
      exact ⟨z,mem_erase.mpr ⟨ne,hz⟩,le⟩
    exact (card_erase_lt_of_mem a.property).not_ge (min _ mem)
  let old := univ.image (fun w : Word D N => w.val)
  choose f pos neg using fun a : A => strengthen (g a.val) (insert q old)
  have blocks : ∀ x : Word D N, ∃ a, total (f a) x.val ≤ 0 := by
    intro x
    obtain ⟨z,hz,h⟩ := cover x
    exact ⟨⟨z,hz⟩,(neg ⟨z,hz⟩ x.val x.property.1 h).le⟩
  have own (a : A) : ∃ x : Word D N, total (f a) x.val < 0 ∧
      ∀ b, b ≠ a → 0 < total (f b) x.val := by
    obtain ⟨x,hx⟩ := witness a
    refine ⟨x,neg a _ x.property.1 ?_,?_⟩
    · obtain ⟨z,hz,h⟩ := cover x
      have e : z = a.val := Classical.byContradiction fun ne => h.not_gt (hx z hz ne)
      rwa [← e]
    intro b ne
    exact pos b _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ x)))
      (hx b.val b.property (fun e => ne (Subtype.ext e)))
  constructor
  · apply size.trans (le_H f ⟨blocks,?_⟩)
    intro i
    obtain ⟨x,_,h⟩ := own i
    exact ⟨x,h⟩
  intro hq
  exact size.trans (le_J f ⟨blocks,own,q,hq,fun a => pos a q (mem_insert_self _ _) (yes a.val hq)⟩)

/-- The set of probes used by a word. -/
def supp (x : D → ℕ) : Finset D := univ.filter fun i => 0 < x i

lemma supp_bound (x : D → ℕ) : (supp x).card ≤ cost x := by
  calc
    _ = ∑ _ ∈ supp x, 1 := by simp
    _ ≤ ∑ i ∈ supp x, x i := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def indicator (A : Finset D) (i : D) : ℕ := if i ∈ A then 1 else 0

lemma cost_ind (A : Finset D) : cost (indicator A) = A.card := by
  simp [cost,indicator]

lemma boost (x : Word D N) (f : D → ℝ) (q : D → ℕ) (big : N < (supp q).card) :
    ∃ g : D → ℝ, total g x.val = total f x.val ∧ 0 < total g q ∧
      ∀ u, total f u ≤ total g u := by
  obtain ⟨i,hq,hx⟩ : ∃ i ∈ supp q, i ∉ supp x.val := by
    by_contra! bad
    have h := card_le_card (show supp q ⊆ supp x.val from fun i => bad i)
    exact big.not_ge (h.trans ((supp_bound _).trans x.property.2))
  have z : x.val i = 0 := by simpa [supp] using hx
  let c := (|total f q| + 1) / (q i : ℝ)
  have hp : 0 < (q i : ℝ) := Nat.cast_pos.mpr (mem_filter.mp hq).2
  have hc : 0 < c := div_pos (by positivity) hp
  let g := fun j => f j + if j = i then c else 0
  have val u : total g u = total f u + (u i : ℝ)*c := by
    simp [g,total,mul_add,sum_add_distrib,mul_ite]
  refine ⟨g,by simp [val,z],?_,fun u => by rw [val]; exact le_add_of_nonneg_right (by positivity)⟩
  rw [val,show (q i : ℝ)*c = |total f q| + 1 from mul_div_cancel₀ _ hp.ne']
  linarith [neg_le_abs (total f q)]

theorem early (d N : ℕ) (early : N < d) : J d N = H d N := by
  refine le_antisymm (upper d N).1 ?_
  apply csSup_le'
  rintro n ⟨I,D,_,_,g,rfl,rfl,p⟩
  obtain ⟨A,_,hA⟩ := exists_subset_card_eq (show N+1 ≤ (univ : Finset D).card from by simpa using early)
  let q := indicator A
  have hq : cost q = N+1 := (cost_ind A).trans hA
  have big : N < (supp q).card := by
    have eq : supp q = A := by ext i; by_cases hi : i ∈ A <;> simp [supp,q,indicator,hi]
    rw [eq,hA]; exact Nat.lt_succ_self _
  choose v win using p.2
  suffices h : Cuts v q from (certify v q h).2 hq
  intro x
  obtain ⟨i,h⟩ := p.1 x
  obtain ⟨f,e,pos,le⟩ := boost x (g i) q big
  exact ⟨i,f,e.trans_le h,fun j ne => (win j i (Ne.symm ne)).trans_le (le _),fun _ => pos⟩


def vect (x : D → ℕ) : D → ℝ := fun i => x i

def mass : (D → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

lemma mass_vect (x : D → ℕ) : mass (vect x) = (cost x : ℝ) := by
  simp [mass,vect,cost]

lemma readout (f : (D → ℝ) →ₗ[ℝ] ℝ) (x : D → ℕ) :
    total (fun i => f (Pi.single i 1)) x = f (vect x) := by
  have e : (∑ i, (x i : ℝ) • (Pi.single i 1 : D → ℝ)) = vect x := by
    funext j
    simp [Pi.single_apply,vect]
  rw [← e,map_sum]
  simp [total]

theorem separate (V : I → D → ℕ) (pos : ∀ j, 0 < cost (V j)) (i : I)
    (x : Word D N)
    (outside : ∀ a : I → ℝ, (∀ j, 0 ≤ a j) → a i = 0 →
      ∑ j, a j • vect (V j) ≠ vect x.val) :
    ∃ f : D → ℝ, total f x.val < 0 ∧ ∀ j, j ≠ i → 0 < total f (V j) := by
  let S : Set (I → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ (∑ j, t j) = 1 ∧ t i = 0}
  have compact : IsCompact S := by
    have hh : S = (⋂ j : I, {t | 0 ≤ t j}) ∩
        ({t | ∑ j, t j = (1:ℝ)} ∩ {t | t i = 0}) := by
      ext t; simp [S]
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0:I → ℝ)) (b := 1))
    · rw [hh]
      exact IsClosed.inter (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j))
        ((isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const).inter
          (isClosed_eq (continuous_apply i) continuous_const))
    intro t ht
    exact ⟨ht.1,fun j => (single_le_sum (f := t) (fun k _ => ht.1 k) (mem_univ j)).trans_eq ht.2.1⟩
  have cv : Convex ℝ S := by
    intro y hy z hz a b ha hb h
    refine ⟨fun j => add_nonneg (mul_nonneg ha (hy.1 j)) (mul_nonneg hb (hz.1 j)),?_,?_⟩
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
        hy.2.1,hz.2.1,mul_one,h]
    simp [hy.2.2,hz.2.2]
  let freq := fun v : D → ℕ => (cost v : ℝ)⁻¹ • vect v
  let L : (I → ℝ) →ₗ[ℝ] (D → ℝ) :=
    { toFun := fun t => ∑ j, t j • freq (V j)
      map_add' := fun s t => by simp [add_smul,sum_add_distrib]
      map_smul' := fun a t => by simp [smul_sum,mul_smul] }
  have cl := (compact.image L.continuous_of_finiteDimensional).isClosed
  have dis : freq x.val ∉ L '' S := by
    rintro ⟨t,ht,e⟩
    let a := fun j => (cost x.val : ℝ) * (t j * (cost (V j) : ℝ)⁻¹)
    have h (j) : 0 ≤ a j := by
      have := ht.1 j
      unfold a
      positivity
    apply outside a h (by simp [a,ht.2.2])
    calc
      _ = (cost x.val : ℝ) • L t := by simp [a,L,freq,smul_sum,mul_smul]
      _ = _ := by rw [e]; exact smul_inv_smul₀ (pos_cost x).ne' _
  obtain ⟨f,b,lt,gt⟩ := geometric_hahn_banach_point_closed (cv.linear_image L) cl dis
  let h := f.toLinearMap - b • (mass : (D → ℝ) →ₗ[ℝ] ℝ)
  have eq (v : D → ℕ) (hv : 0 < cost v) :
      h (vect v) = (cost v : ℝ) * (f (freq v) - b) := by
    have posv : 0 < (cost v : ℝ) := Nat.cast_pos.mpr hv
    simp [h,mass_vect,freq,mul_sub,posv.ne',mul_comm b]
  refine ⟨fun j => h (Pi.single j 1),?_,?_⟩
  · rw [readout,eq x.val x.property.1]
    exact mul_neg_of_pos_of_neg (pos_cost x) (sub_neg.mpr lt)
  intro j ne
  rw [readout,eq (V j) (pos j)]
  refine mul_pos (Nat.cast_pos.mpr (pos j)) (sub_pos.mpr (gt _ ?_))
  refine ⟨Pi.single j 1,?_,?_⟩
  · refine ⟨fun k => ?_,?_,?_⟩
    · simp [Pi.single_apply,ite_nonneg]
    · simp [Pi.single_apply]
    simp [Ne.symm ne]
  simp [L,Pi.single_apply]


/-- Every nonnegative real representation of an affordable word uses
a single ray, whose index is in A. Normalizing by total cost identifies
this with extremality and emptiness of the indicated frequencies. -/
def Thin (N : ℕ) (V : I → D → ℕ) (A : Finset I) : Prop :=
  ∀ (x : Word D N) (a : I → ℝ), (∀ j, 0 ≤ a j) →
    ∑ j, a j • vect (V j) = vect x.val →
    ∀ i, 0 < a i → i ∈ A ∧ ∀ j, 0 < a j → j = i

lemma some_pos (V : I → D → ℕ) (x : Word D N) (a : I → ℝ)
    (nonneg : ∀ j, 0 ≤ a j) (eq : ∑ j, a j • vect (V j) = vect x.val) :
    ∃ i, 0 < a i := by
  by_contra! bad
  have z : a = 0 := funext fun j => le_antisymm (bad j) (nonneg j)
  have h := congrArg mass eq
  rw [mass_vect] at h
  simp [z] at h
  exact (pos_cost x).ne (by exact_mod_cast h)

theorem hullBound (V : I → D → ℕ) (A : Finset I) (pos : ∀ i, 0 < cost (V i))
    (old : ∀ i ∈ A, cost (V i) ≤ N) (thin : Thin N V A) :
    A.card ≤ H (Fintype.card D) N ∧
    (∀ w, cost (V w) = N+1 → A.card ≤ J (Fintype.card D) N) := by
  by_cases ne : A.Nonempty
  · let v : A → Word D N := fun i => ⟨V i.val,pos _,old _ i.property⟩
    have cuts (q : D → ℕ) (top : cost q = N+1 → ∃ w, V w = q) : Cuts v q := by
      intro x
      have pick : ∃ i ∈ A, ∀ a : I → ℝ, (∀ j, 0 ≤ a j) → a i = 0 →
          ∑ j, a j • vect (V j) ≠ vect x.val := by
        by_cases rep : ∃ a : I → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j • vect (V j) = vect x.val
        · obtain ⟨a,ha,h⟩ := rep
          obtain ⟨i,hi⟩ := some_pos V x a ha h
          refine ⟨i,(thin x a ha h i hi).1,?_⟩
          intro b hb z e
          obtain ⟨j,hj⟩ := some_pos V x b hb e
          let c := fun k => (1/2:ℝ) * (a k + b k)
          have nonneg k : 0 ≤ c k := mul_nonneg (by norm_num) (add_nonneg (ha k) (hb k))
          have sum : ∑ k, c k • vect (V k) = vect x.val := by
            simp only [c,mul_smul,add_smul,← smul_sum,sum_add_distrib,h,e]
            rw [smul_add,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
          have ci : 0 < c i := mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hi (hb i))
          have cj : 0 < c j := mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (ha j) hj)
          exact hj.ne' ((congrArg b ((thin x c nonneg sum i ci).2 j cj)).trans z)
        obtain ⟨i,hi⟩ := ne
        exact ⟨i,hi,fun a ha _ h => rep ⟨a,ha,h⟩⟩
      obtain ⟨i,hi,h⟩ := pick
      obtain ⟨f,hf,gt⟩ := separate V pos i x h
      refine ⟨⟨i,hi⟩,f,hf.le,fun j hj => gt j.val (fun e => hj (Subtype.ext e)),?_⟩
      intro hq
      obtain ⟨w,rfl⟩ := top hq
      exact gt w (fun e => by subst w; have := old i hi; omega)
    have h0 := (certify v 0 (cuts 0 (by simp [cost]))).1
    refine ⟨by simpa using h0,fun w hw => ?_⟩
    simpa using (certify v (V w) (cuts _ (fun _ => ⟨w,rfl⟩))).2 hw
  simp [not_nonempty_iff_eq_empty.mp ne]


def read (v : D → ℝ) : (D → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, x j * v j
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' a x := by simp [mul_sum,mul_assoc]

theorem thin_of_premise (g : I → D → ℝ) (p : Premise N g) :
    ∃ v : I → Word D N, Thin N (fun i => (v i).val) univ := by
  have minimal : Minimal (avg (N := N) g) := by
    constructor
    · intro w h
      obtain ⟨i,le⟩ := p.1 w
      exact le.not_gt ((div_pos_iff_of_pos_right (pos_cost w)).mp (h i))
    intro i
    obtain ⟨w,win⟩ := p.2 i
    exact ⟨w,fun j hj => div_pos (win j hj) (pos_cost w)⟩
  obtain ⟨b,_,no,exist⟩ := contacts minimal
  choose v hv using exist
  refine ⟨v,?_⟩
  intro x a nonneg eq
  obtain ⟨k,fail⟩ := not_forall.mp (no x)
  let f := read (g k) - b k • (mass : (D → ℝ) →ₗ[ℝ] ℝ)
  have val (w : Word D N) :
      f (vect w.val) = (avg g k w - b k) * (cost w.val : ℝ) := by
    simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,mass_vect,avg,
      sub_mul,div_mul_cancel₀ _ (pos_cost w).ne']
    rfl
  have zero : f (vect (v k).val) = 0 := by rw [val,(hv k).1,sub_self,zero_mul]
  have pos (j) (ne : j ≠ k) : 0 < f (vect (v j).val) := by
    rw [val]
    exact mul_pos (sub_pos.mpr ((hv j).2 k (Ne.symm ne))) (pos_cost _)
  have non j : 0 ≤ a j * f (vect (v j).val) := by
    by_cases h : j = k
    · simp [h,zero]
    exact mul_nonneg (nonneg j) (pos j h).le
  have neg : f (vect x.val) ≤ 0 := by
    rw [val]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt fail)) (pos_cost _).le
  have sum := congrArg f eq
  simp only [map_sum,map_smul,smul_eq_mul] at sum
  have uniq (i) (hi : 0 < a i) : i = k := by
    by_contra d
    have le := single_le_sum (f := fun j => a j * f (vect (v j).val))
      (fun j _ => non j) (mem_univ i)
    exact (le.trans (sum.trans_le neg)).not_gt (mul_pos hi (pos i d))
  exact fun i hi => ⟨mem_univ _,fun j hj => (uniq j hj).trans (uniq i hi).symm⟩

/-- Exact discrete Helly characterization by the largest empty family
of rays, in unnormalized word coordinates. -/
theorem characterization (d N : ℕ) :
    H d N = sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (v : I → Word D N),
      Fintype.card D = d ∧ Fintype.card I = n ∧ Thin N (fun i => (v i).val) univ} := by
  let S : Set ℕ := {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (v : I → Word D N),
      Fintype.card D = d ∧ Fintype.card I = n ∧ Thin N (fun i => (v i).val) univ}
  have ub : ∀ n ∈ S, n ≤ H d N := by
    rintro n ⟨I,D,_,_,v,rfl,rfl,h⟩
    simpa using (hullBound (fun i => (v i).val) univ (fun i => (v i).property.1)
      (fun i _ => (v i).property.2) h).1
  refine le_antisymm ?_ (csSup_le' ub)
  apply csSup_le'
  rintro n ⟨I,D,_,_,g,rfl,rfl,p⟩
  obtain ⟨v,h⟩ := thin_of_premise g p
  exact le_csSup ⟨_,fun n hn => ub n hn⟩ ⟨I,D,_,_,v,rfl,rfl,h⟩

end Graviterra.Uniform

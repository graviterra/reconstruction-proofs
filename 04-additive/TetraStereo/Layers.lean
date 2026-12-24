module
public import TetraStereo.Opening
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring

/-!
# Graviterra · Sharp growth of least generators under a cost cutoff

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Probe counts are unrestricted nonnegative integers of bounded positive sum.
Distinct count vectors on the same ray give identical comparisons.
-/
@[expose] public section
noncomputable section
namespace Graviterra.Layers
open Finset
open scoped Classical
variable {D X : Type*} [Fintype D]

def cost (p : D → ℕ) := ∑ i, p i
def valid (n : ℕ) (p : D → ℕ) := 0 < cost p ∧ cost p ≤ n
def score (s : X → D → ℝ) (p : D → ℕ) (x : X) := ∑ i, (p i : ℝ) * s x i

def Covers (s : X → D → ℝ) (C : Finset X) (n : ℕ) (S : Finset X) :=
  S ⊆ C ∧ ∀ p, valid n p → ∀ x ∈ C, ∃ y ∈ S, score s p x ≤ score s p y

def Least (s : X → D → ℝ) (C : Finset X) (n : ℕ) (S : Finset X) :=
  Covers s C n S ∧ ∀ T, Covers s C n T → S ⊆ T

def Wins (s : X → D → ℝ) (C : Finset X) (p : D → ℕ) (x : X) :=
  ∀ y ∈ C, y ≠ x → score s p y < score s p x

/-- Scale the empirical frequencies to integers of fixed total K. -/
def ray (K : ℕ) (p : D → ℕ) : D → ℕ := fun i => (K / cost p) * p i

def rays (D : Type*) [Fintype D] (K n : ℕ) : Finset (D → ℕ) := by
  classical
  let v := fun x : D → Fin (n+1) => fun i => (x i).val
  exact (univ.filter fun x => valid n (v x)).image (fun x => ray K (v x))

def Common (K H : ℕ) := 0 < K ∧ ∀ m, 0 < m → m ≤ H → m ∣ K

variable {s : X → D → ℝ} {C S T : Finset X} {a b H K : ℕ} {p : D → ℕ}

private lemma required (h : Covers s C a S) {x : X} (hx : x ∈ C)
    (hp : valid a p) (hw : Wins s C p x) : x ∈ S := by
  obtain ⟨y,hy,le⟩ := h.2 p hp x hx
  have e : y = x := by
    by_contra ne
    exact (hw y (h.1 hy) ne).not_ge le
  exact e ▸ hy

/-- A tied maximum need not determine a least generator. This criterion
characterizes it even for a family of tests not closed under addition. -/
theorem least_iff :
    Least s C a S ↔ Covers s C a S ∧ ∀ x ∈ S, ∃ p, valid a p ∧ Wins s C p x := by
  constructor
  · rintro ⟨gen,least⟩
    refine ⟨gen,?_⟩
    intro x hx
    by_contra! bad
    have gen' : Covers s C a (C.erase x) := by
      refine ⟨erase_subset _ _,?_⟩
      intro p hp y hy
      by_cases e : y = x
      · subst y
        have fail := bad p hp
        unfold Wins at fail
        push Not at fail
        obtain ⟨z,hz,ne,h⟩ := fail
        exact ⟨z,mem_erase.mpr ⟨ne,hz⟩,h⟩
      exact ⟨y,mem_erase.mpr ⟨e,hy⟩,le_rfl⟩
    exact notMem_erase _ _ (least _ gen' hx)
  · rintro ⟨gen,test⟩
    refine ⟨gen,?_⟩
    intro U hU x hx
    obtain ⟨p,hp,hw⟩ := test x hx
    exact required hU (gen.1 hx) hp hw

private lemma incl (hab : a ≤ b) (hp : valid a p) : valid b p := ⟨hp.1,hp.2.trans hab⟩

private lemma mem_rays {q : D → ℕ} :
    q ∈ rays D K a ↔ ∃ p, valid a p ∧ ray K p = q := by
  unfold rays
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    exact ⟨_,(mem_filter.mp hx).2,e⟩
  rintro ⟨u,hu,rfl⟩
  have bound (i : D) : u i ≤ a :=
    (single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hu.2
  let x := fun i => (⟨u i,Nat.lt_succ_of_le (bound i)⟩ : Fin (a+1))
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩

private lemma ray_cost (hk : Common K H) (hp : valid H p) :
    cost (ray K p) = K := by
  change (∑ i, (K / cost p) * p i) = K
  rw [← Finset.mul_sum]
  exact Nat.div_mul_cancel (hk.2 _ hp.1 hp.2)

private lemma scale_score (K : ℕ) (p : D → ℕ) (s : X → D → ℝ) (x : X) :
    score s (ray K p) x = ((K / cost p : ℕ) : ℝ) * score s p x := by
  simp only [score,ray,Nat.cast_mul,mul_assoc,Finset.mul_sum]

private lemma ray_win (hk : Common K H) (hp : valid H p) (x : X) :
    Wins s C (ray K p) x ↔ Wins s C p x := by
  have h : (0:ℝ) < ((K / cost p : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hk.1 (hk.2 _ hp.1 hp.2)) hp.1
  simp only [Wins,scale_score,mul_lt_mul_iff_right₀ h]

/-- Each newly indispensable label consumes a different new frequency. -/
theorem layer_bound [DecidableEq X] (hk : Common K H) (hab : a ≤ b) (hb : b ≤ H)
    (old : Least s C a S) (new : Least s C b T) :
    S ⊆ T ∧ (T \ S).card ≤ (rays D K b \ rays D K a).card := by
  have grow : S ⊆ T := old.2 T ⟨new.1.1,fun p hp => new.1.2 p (incl hab hp)⟩
  refine ⟨grow,?_⟩
  have tests : ∀ x ∈ T, ∃ p, valid b p ∧ Wins s C p x := (least_iff.mp new).2
  choose! f hf win using tests
  refine card_le_card_of_injOn (fun x => ray K (f x)) ?_ ?_
  · intro x hx
    obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_rays.mpr ⟨_,hf x xt,rfl⟩,?_⟩
    intro earlier
    obtain ⟨u,hu,e⟩ := mem_rays.mp earlier
    apply xs
    apply required old.1 (new.1.1 xt) hu
    apply (ray_win hk (incl (hab.trans hb) hu) _).mp
    rw [e]
    exact (ray_win hk (incl hb (hf x xt)) x).mpr (win x xt)
  · intro x hx y hy e
    have xt := (mem_sdiff.mp hx).1
    have yt := (mem_sdiff.mp hy).1
    have wx := (ray_win hk (incl hb (hf x xt)) x).mpr (win x xt)
    have wy := (ray_win hk (incl hb (hf y yt)) y).mpr (win y yt)
    change ray K (f x) = ray K (f y) at e
    rw [e] at wx
    by_contra ne
    exact (wx y (new.1.1 yt) (Ne.symm ne)).not_ge (wy x (new.1.1 xt) ne).le


/-- One fixed nonnegative integer score table. A label is a frequency vector
scaled to have sum K. The table uses a shifted quadratic score. -/
def table (K : ℕ) (x : D → ℕ) (i : D) : ℕ :=
  K^2 + 2*K*x i - ∑ j, (x j)^2

def matrix (K : ℕ) (x : D → ℕ) (i : D) : ℝ := table K x i

private lemma coord_le {x : D → ℕ} (h : cost x = K) (i : D) : x i ≤ K :=
  (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.le

private lemma norm_le {x : D → ℕ} (h : cost x = K) : ∑ i, (x i)^2 ≤ K^2 := by
  calc
    _ ≤ ∑ i, K * x i := sum_le_sum fun i _ => by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (coord_le h i)
    _ = K^2 := by rw [← Finset.mul_sum,show ∑ i, x i = K from h,pow_two]

private lemma table_bound {x : D → ℕ} (K : ℕ) (i : D) :
    table K x i ≤ 2*K^2 := by
  have part : (x i)^2 ≤ ∑ j, (x j)^2 :=
    single_le_sum (f := fun j => (x j)^2) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold table
  have aux : 2*K*x i ≤ K^2 + (x i)^2 := by
    have e : (2:ℤ)*K*x i ≤ (K:ℤ)^2 + (x i:ℤ)^2 := by
      nlinarith [sq_nonneg ((K:ℤ) - x i)]
    exact_mod_cast e
  omega

private lemma expanded {u x : D → ℕ} (hu : cost u = K) (hx : cost x = K) :
    score (matrix K) u x = (K : ℝ) * ((K:ℝ)^2 +
      ∑ i, (2*(u i:ℝ)*(x i:ℝ) - (x i:ℝ)^2)) := by
  have entry (i) : matrix K x i = (K:ℝ)^2 + 2*K*x i - ∑ j, (x j:ℝ)^2 := by
    unfold matrix table
    rw [Nat.cast_sub ((norm_le hx).trans (Nat.le_add_right _ _))]
    push_cast
    rfl
  have weight : ∑ i, (u i:ℝ) = K := by exact_mod_cast (show ∑ i, u i = K from hu)
  unfold score
  simp_rw [entry]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, weight]
  have e : (∑ i, (u i:ℝ) * (2*K*x i)) = (K:ℝ) * ∑ i, 2*(u i:ℝ)*x i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  rw [e]
  ring

/-- Exact separating margin at a normalized frequency. -/
theorem quadratic_gap {u x : D → ℕ} (hu : cost u = K) (hx : cost x = K) :
    score (matrix K) u u - score (matrix K) u x =
      (K : ℝ) * ∑ i, ((u i:ℝ) - x i)^2 := by
  rw [expanded hu hu,expanded hu hx,← mul_sub,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)

private lemma level (hk : Common K H) (ha : a ≤ H) {x : D → ℕ}
    (hx : x ∈ rays D K a) : cost x = K := by
  obtain ⟨p,hp,rfl⟩ := mem_rays.mp hx
  exact ray_cost hk (incl ha hp)

private lemma nested (K : ℕ) (D : Type*) [Fintype D] (hab : a ≤ b) :
    rays D K a ⊆ rays D K b := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_rays.mp hx
  exact mem_rays.mpr ⟨p,incl hab hp,rfl⟩

private lemma separates (hk : Common K H) (hp : valid H p) :
    Wins (matrix K) (rays D K H) p (ray K p) := by
  apply (ray_win hk hp _).mp
  intro x hx ne
  apply sub_pos.mp
  rw [quadratic_gap (ray_cost hk hp) (level hk le_rfl hx)]
  refine mul_pos (Nat.cast_pos.mpr hk.1) (sum_pos' (fun i _ => sq_nonneg _) ?_)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm ne)
  have hi' : (ray K p i : ℝ) ≠ x i := by exact_mod_cast hi
  exact ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi')⟩

private lemma keep (hk : Common K H) {U V : Finset (D → ℕ)}
    (small : U ⊆ V) (large : V ⊆ rays D K H) (seen : U ⊆ rays D K a)
    (rep : ∀ p, valid a p → ∀ x ∈ V, ∃ y ∈ U, score (matrix K) p x ≤ score (matrix K) p y)
    (ha : a ≤ H) : Least (matrix K) V a U := by
  refine least_iff.mpr ⟨⟨small,rep⟩,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_rays.mp (seen hx)
  exact ⟨p,hp,fun y hy => separates hk (incl ha hp) y (large hy)⟩

private lemma all_at (hk : Common K H) {V : Finset (D → ℕ)}
    (small : rays D K a ⊆ V) (large : V ⊆ rays D K H) (ha : a ≤ H) :
    Least (matrix K) V a (rays D K a) := by
  refine keep hk small large (Subset.refl _) ?_ ha
  intro p hp x hx
  refine ⟨ray K p,mem_rays.mpr ⟨p,hp,rfl⟩,?_⟩
  by_cases e : x = ray K p
  · exact e ▸ le_rfl
  exact (separates hk (incl ha hp) x (large hx) e).le

/-- One catalogue achieves the maximal growth simultaneously on all intervals
up to H. Every affordable count has its own ray as unique winning label. -/
theorem all_layers_sharp (D : Type*) [Fintype D] (hk : Common K H) :
    (∀ x ∈ rays D K H, ∀ i, table K x i ≤ 2*K^2) ∧
    (∀ p : D → ℕ, valid H p → Wins (matrix K) (rays D K H) p (ray K p)) ∧
    (∀ n ≤ H, Least (matrix K) (rays D K H) n (rays D K n)) := by
  exact ⟨fun _ _ => table_bound K,fun _ hp => separates hk hp,
    fun _ hn => all_at hk (nested _ _ hn) (Subset.refl _) hn⟩

/-- Any prescribed subset of new rays can be the exact jump between two
specified budgets. This does not prescribe intermediate generators. -/
theorem select_jump (hk : Common K b) (hab : a ≤ b)
    {U : Finset (D → ℕ)} (sel : U ⊆ rays D K b \ rays D K a) :
    let C := rays D K a ∪ U
    (∀ n ≤ a, Least (matrix K) C n (rays D K n)) ∧
      Least (matrix K) C b C ∧ C \ rays D K a = U := by
  let V := rays D K a ∪ U
  have small : rays D K a ⊆ V := subset_union_left
  have large : V ⊆ rays D K b :=
    union_subset (nested _ _ hab) (fun _ hx => (mem_sdiff.mp (sel hx)).1)
  refine ⟨fun n hn => all_at hk (Subset.trans (nested _ _ hn) small) large (hn.trans hab),
    keep hk (Subset.refl V) large large (fun _ _ x hx => ⟨x,hx,le_rfl⟩) le_rfl,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨mem,notin⟩ := mem_sdiff.mp hx
    exact (mem_union.mp mem).resolve_left notin
  exact fun hx => mem_sdiff.mpr ⟨mem_union_right _ hx,(mem_sdiff.mp (sel hx)).2⟩

/-- The interval spectrum is exact even using the same fixed integral table
at both endpoints. The factorial is one explicit common denominator. -/
theorem jump_iff (D : Type*) [Fintype D] (hab : a ≤ b) (j : ℕ) :
    (∃ C S T : Finset (D → ℕ),
        Least (matrix (Nat.factorial b)) C a S ∧
        Least (matrix (Nat.factorial b)) C b T ∧ (T \ S).card = j) ↔
      j ≤ (rays D (Nat.factorial b) b \ rays D (Nat.factorial b) a).card := by
  have hk : Common (Nat.factorial b) b :=
    ⟨Nat.factorial_pos _,fun _ => Nat.dvd_factorial⟩
  constructor
  · rintro ⟨C,S,T,old,new,rfl⟩
    exact (layer_bound hk hab le_rfl old new).2
  intro h
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq h
  obtain ⟨old,new,e⟩ := select_jump hk hab sub
  exact ⟨_,_,_,old a le_rfl,new,by rw [e,size]⟩

def Primitive (p : D → ℕ) : Prop := ∀ m : ℕ, (∀ i, m ∣ p i) → m = 1

private lemma ratio {q : D → ℕ} (hk : Common K H)
    (hp : valid H p) (hq : valid H q) :
    ray K p = ray K q ↔ ∀ i, cost q * p i = cost p * q i := by
  have scale {v : D → ℕ} (hv : valid H v) (i) : cost v * ray K v i = K * v i := by
    rw [ray,← mul_assoc,Nat.mul_div_cancel' (hk.2 _ hv.1 hv.2)]
  have eq (i) : ray K p i = ray K q i ↔ cost q * p i = cost p * q i := by
    conv_rhs => rw [← Nat.mul_right_inj hk.1.ne',mul_left_comm K _ (p i),
      mul_left_comm K _ (q i),← scale hp,← scale hq,mul_left_comm (cost q)]
    simp only [Nat.mul_right_inj hp.1.ne',Nat.mul_right_inj hq.1.ne']
  exact ⟨fun h i => (eq i).mp (congrFun h i),fun h => funext fun i => (eq i).mpr (h i)⟩

/-- Every cost on a primitive word's ray is a multiple of its cost. -/
theorem primitive_divides (hk : Common K H) (hp : valid H p) (prim : Primitive p)
    {q : D → ℕ} (hq : valid H q) (e : ray K p = ray K q) : cost p ∣ cost q := by
  obtain ⟨g,m,n,hg,cop,hp',hq'⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (cost q) hp.1)
  have small : m = 1 := by
    apply prim
    intro i
    have same := (ratio hk hp hq).mp e i
    rw [hp',hq',mul_comm m g,mul_comm n g,mul_assoc,mul_assoc] at same
    exact cop.dvd_of_dvd_mul_left ⟨q i, Nat.mul_left_cancel hg same⟩
  rw [hp',hq',small,one_mul]
  exact dvd_mul_left _ _

/-- The first occurrence of a frequency is exactly its primitive word. -/
theorem first_iff (hk : Common K H) (hp : valid H p) :
    ray K p ∉ rays D K (cost p - 1) ↔ Primitive p := by
  constructor
  · intro first m hm
    let q : D → ℕ := fun i => p i / m
    have mulq (i) : m * q i = p i := Nat.mul_div_cancel' (hm i)
    have eq : m * cost q = cost p := by
      unfold cost
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => mulq i
    have pos : 0 < m * cost q := eq.symm ▸ hp.1
    have posm : 0 < m := Nat.pos_of_mul_pos_right pos
    have posq : 0 < cost q := Nat.pos_of_mul_pos_left pos
    by_contra bad
    have lt : cost q < cost p := by
      rw [← eq]
      exact lt_mul_of_one_lt_left posq (by omega)
    have hq : valid H q := ⟨posq,lt.le.trans hp.2⟩
    apply first
    refine mem_rays.mpr ⟨q,⟨posq,by omega⟩,?_⟩
    symm
    apply (ratio hk hp hq).mpr
    intro i
    rw [← eq,← mulq i]
    ring
  intro prim earlier
  obtain ⟨q,hq,e⟩ := mem_rays.mp earlier
  have le := Nat.le_of_dvd hq.1
    (primitive_divides hk hp prim (incl (Nat.sub_le _ 1 |>.trans hp.2) hq) e.symm)
  have := hq.2
  have := hp.1
  omega

private lemma two_cost (p : Fin 2 → ℕ) : cost p = p 0 + p 1 := by
  simp [cost,Fin.sum_univ_succ]

private lemma coprime_pair (p : Fin 2 → ℕ) :
    Primitive p ↔ Nat.Coprime (cost p) (p 0) := by
  constructor
  · intro h
    apply h
    intro i
    fin_cases i
    · exact Nat.gcd_dvd_right _ _
    have hi := Nat.gcd_dvd_left (cost p) (p 0)
    have hz := Nat.gcd_dvd_right (cost p) (p 0)
    rw [two_cost] at hi hz ⊢
    exact (Nat.dvd_add_iff_right hz).mpr hi
  intro co m h
  have c : m ∣ cost p := by rw [two_cost];exact dvd_add (h 0) (h 1)
  exact Nat.eq_one_of_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd c (h 0))

/-- With two probes, exactly Euler's totient of n new frequencies appear
at budget n ≥ 2. Both pure probes already appear at budget one. -/
theorem two_probe_count (hk : Common K H) (hn : 2 ≤ a) (ha : a ≤ H) :
    (rays (Fin 2) K a \ rays (Fin 2) K (a - 1)).card = Nat.totient a := by
  let pair := fun i : ℕ => (![i,a-i] : Fin 2 → ℕ)
  have weight (i) (hi : i ≤ a) : cost (pair i) = a := by
    rw [two_cost]
    exact Nat.add_sub_of_le hi
  symm
  rw [Nat.totient_eq_card_coprime]
  refine card_bij (fun i _ => ray K (pair i)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨lt,co⟩ := mem_filter.mp hi
    have h := weight i (mem_range.mp lt).le
    have v : valid a (pair i) := ⟨by omega,h.le⟩
    have primitive : Primitive (pair i) := by
      rw [coprime_pair,h]
      exact co
    refine mem_sdiff.mpr ⟨mem_rays.mpr ⟨_,v,rfl⟩,?_⟩
    simpa only [h] using (first_iff hk (incl ha v)).mpr primitive
  · intro i hi j hj eq
    have wi := weight i (mem_range.mp (mem_filter.mp hi).1).le
    have wj := weight j (mem_range.mp (mem_filter.mp hj).1).le
    have vi : valid H (pair i) := ⟨by omega,by omega⟩
    have vj : valid H (pair j) := ⟨by omega,by omega⟩
    have e := (ratio hk vi vj).mp eq 0
    rw [wi,wj] at e
    exact Nat.mul_left_cancel (by omega : 0 < a) e
  · intro q hq
    obtain ⟨seen,late⟩ := mem_sdiff.mp hq
    obtain ⟨p,hp,rfl⟩ := mem_rays.mp seen
    have e : cost p = a := by
      by_contra ne
      have := hp.2
      exact late (mem_rays.mpr ⟨p,⟨hp.1,by omega⟩,rfl⟩)
    have prim : Primitive p := (first_iff hk (incl ha hp)).mp (by rw [e];exact late)
    have co := (coprime_pair p).mp prim
    rw [e] at co
    have sum := (two_cost p).symm.trans e
    have lt : p 0 < a := by
      by_contra bad
      have hz : p 0 = a := by omega
      rw [hz] at co
      have eq : a = 1 := by simpa using co.gcd_eq_one
      omega
    refine ⟨p 0,mem_filter.mpr ⟨mem_range.mpr lt,co⟩,?_⟩
    have same : pair (p 0) = p := by
      funext i
      fin_cases i
      · rfl
      · change a - p 0 = p 1
        omega
    exact congrArg (ray K) same

/-- At each cost n ≥ 2 exactly the jumps 0 through φ(n) occur for two
probes, even with the indicated fixed integral scores. -/
theorem two_probe_jump (n j : ℕ) (hn : 2 ≤ n) :
    (∃ C S T : Finset (Fin 2 → ℕ),
        Least (matrix (Nat.factorial n)) C (n-1) S ∧
        Least (matrix (Nat.factorial n)) C n T ∧ (T \ S).card = j) ↔
      j ≤ Nat.totient n := by
  have hk : Common (Nat.factorial n) n :=
    ⟨Nat.factorial_pos _,fun _ => Nat.dvd_factorial⟩
  rw [jump_iff (Fin 2) (Nat.sub_le _ _),two_probe_count hk hn le_rfl]

/-- The three single-probe columns of the opening table. -/
def opening (x : Fin 5) : Fin 3 → ℝ :=
  ![Opening.totals 1 0 0 x,Opening.totals 0 1 0 x,Opening.totals 0 0 1 x]

private lemma opening_score (p : Fin 3 → ℕ) (x : Fin 5) :
    score opening p x = (Opening.totals (p 0) (p 1) (p 2) x : ℝ) := by
  fin_cases x <;> norm_num [score,opening,Opening.totals,Fin.sum_univ_succ] <;> ring

private lemma opening_covers (n : ℕ) (U : Finset (Fin 5)) :
    Covers opening univ n U ↔ Opening.Generates n U := by
  constructor
  · intro h a b c pos le x
    have valid' : valid n (![a,b,c] : Fin 3 → ℕ) := by
      simpa [valid,cost,Fin.sum_univ_succ,← add_assoc] using And.intro pos le
    obtain ⟨y,hy,e⟩ := h.2 _ valid' x (mem_univ x)
    refine ⟨y,hy,?_⟩
    rw [opening_score,opening_score] at e
    exact Int.cast_le.mp e
  intro h
  refine ⟨subset_univ _,?_⟩
  intro p hp x _
  simp only [valid,cost,Fin.sum_univ_succ] at hp
  obtain ⟨y,hy,e⟩ := h (p 0) (p 1) (p 2) (by simpa [add_assoc] using hp.1)
    (by simpa [add_assoc] using hp.2) x
  refine ⟨y,hy,?_⟩
  rw [opening_score,opening_score]
  exact Int.cast_le.mpr e

/-- The budgeted generator in the five-label example agrees exactly
with the general least-generator definition, for every budget and subset. -/
theorem opening_iff (n : ℕ) (U : Finset (Fin 5)) :
    Least opening univ n U ↔ Opening.First n U := by
  simp only [Least,Opening.First,opening_covers]

#print axioms two_probe_jump
#print axioms all_layers_sharp
#print axioms opening_iff

end Graviterra.Layers

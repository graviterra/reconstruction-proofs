module
public import TetraStereo.Grids
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sum

@[expose] public section
/-!
# Graviterra · Binary descent on parity transversals
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The decoder is read from the outside in. Undoing a midpoint with digit
a replaces y by 2y−a. The first element of the list is the outermost digit.
-/
noncomputable section

namespace Graviterra.Basins
open Finset
open scoped Classical

variable {E : Type} [AddCommGroup E] {A : Set E} {T : E → E}

/-- On a lattice these two identities say exactly that A is a complete
system of distinct parity representatives, with its midpoint map T. -/
def Rule (A : Set E) (T : E → E) : Prop :=
  (∀ x, T x + T x - x ∈ A) ∧ ∀ y, ∀ a ∈ A, T (y + y - a) = y

def Hull (A : Set E) (x : E) : Prop :=
  ∀ f : E →ₗ[ℤ] ℤ, ∀ b : ℤ, (∀ y ∈ A, b ≤ f y) → b ≤ f x

def readBack : List A → E → E
  | [], x => x
  | a::w, x => readBack w x + readBack w x - a.val

def value : List A → E
  | [] => 0
  | a::w => value w + value w + a.val

def Reduced (w : List A) (a : A) : Prop := ∀ v : List A, w ≠ v ++ [a]

def Rigid (A : Set E) : Prop :=
  ∀ a b : A, Hull A (a.val + a.val - b.val) → a = b

def EmptyHull (A : Set E) : Prop := ∀ x, Hull A x → x ∈ A

def Trapped (T : E → E) : Prop :=
  ∀ x, ∃ B : Finset E, ∀ n : ℕ, T^[n] x ∈ B

theorem weighted (w : List A) (x : E) :
    readBack w x + value w = (2:ℕ)^w.length • x := by
  induction w with
  | nil => simp [readBack,value]
  | cons a w ih =>
    rw [readBack,value,List.length_cons,pow_succ',mul_smul,two_smul,← ih]
    abel

lemma fixed (r : Rule A T) {x : E} (h : x ∈ A) : T x = x := by
  simpa using r.2 x x h

lemma lower (w : List A) (x : E) (f : E →ₗ[ℤ] ℤ) (b : ℤ)
    (all : ∀ y ∈ A, b ≤ f y) (small : f x < b) :
    f (readBack w x) ≤ f x ∧ (0 < w.length → f (readBack w x) < f x) := by
  induction w with
  | nil => simp [readBack]
  | cons a w ih =>
    simp only [readBack,map_sub,map_add]
    have := all _ a.property
    constructor <;> intros <;> omega

theorem cycle_hull (w : List A) (hw : 0 < w.length) (x : E)
    (loopEq : readBack w x = x) : Hull A x := by
  intro f b all
  by_contra! small
  have e := (lower w x f b all small).2 hw
  rw [loopEq] at e
  exact lt_irrefl _ e

lemma terminal (r : Rule A T) (w : List A) (x : E) :
    T^[w.length] (readBack w x) = x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,Function.iterate_succ_apply,readBack,r.2 _ _ a.property,ih]

lemma recover (r : Rule A T) (x : E) (n : ℕ) :
    ∃ w : List A, w.length = n ∧ readBack w (T^[n] x) = x := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw,e⟩ := ih (T x)
    refine ⟨⟨_,r.1 x⟩::w,congrArg Nat.succ hw,?_⟩
    rw [Function.iterate_succ_apply,readBack,e]
    exact sub_sub_cancel _ _

lemma constant_word (r : Rule A T) (w : List A) {x : E} (hx : x ∈ A)
    (e : readBack w x = x) : ∀ a ∈ w, a.val = x := by
  induction w with
  | nil => simp
  | cons b w ih =>
    have t : readBack w x = x := by
      have h := congrArg T e
      rw [readBack,r.2 _ _ b.property,fixed r hx] at h
      exact h
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hw
    · rw [readBack,t] at e
      exact sub_right_inj.mp (e.trans (by simp : x = x+x-x))
    exact ih t a hw

lemma rigid_of_empty (r : Rule A T) (empty : EmptyHull A) : Rigid A := by
  intro a b h
  have e := fixed r (empty _ h)
  rw [r.2 _ _ b.property] at e
  exact Subtype.ext (sub_right_inj.mp ((show a.val + a.val - a.val = a.val by simp).trans e))

theorem rigid_of_exposed
    (exposed : ∀ a : A, ∃ f : E →ₗ[ℤ] ℤ, ∀ b : A, b ≠ a → f a.val < f b.val) :
    Rigid A := by
  intro a b h
  by_contra ne
  obtain ⟨f,hf⟩ := exposed a
  have lo : ∀ y ∈ A, f a.val ≤ f y := by
    intro y hy
    by_cases eq : (⟨y,hy⟩ : A) = a
    · exact le_of_eq (congrArg Subtype.val eq ▸ rfl)
    exact (hf ⟨y,hy⟩ eq).le
  have e := h f _ lo
  rw [map_sub,map_add] at e
  have := hf b (Ne.symm ne)
  omega

lemma hull_step (r : Rule A T) {x : E} (hx : Hull A x) : Hull A (T x) := by
  intro f b hb
  have h := hb _ (r.1 x)
  rw [map_sub,map_add] at h
  have := hx _ _ hb
  omega

lemma outside_step (r : Rule A T) (rigid : Rigid A) {x : E} (hx : Hull A x) (ne : x ∉ A) :
    T x ∉ A := by
  intro h
  let a : A := ⟨T x,h⟩
  let b : A := ⟨_,r.1 x⟩
  have e : a.val + a.val - b.val = x := by
    change T x + T x - (T x + T x - x) = x
    abel
  have same : a = b := rigid _ _ (e.symm ▸ hx)
  rw [← same,add_sub_cancel_right] at e
  exact ne (e ▸ a.property)

omit [AddCommGroup E] in
lemma repetition (T : E → E) (x : E) (B : Finset E)
    (mem : ∀ n : ℕ, T^[n] x ∈ B) :
    ∃ i k : ℕ, 0 < k ∧ i+k ≤ B.card ∧ T^[k] (T^[i] x) = T^[i] x := by
  obtain ⟨m,hm,n,hn,ne,eq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (s := range (B.card+1)) (t := B)
      (f := fun n => T^[n] x) (by simp) (fun n _ => mem n)
  rw [mem_range] at hm hn
  have build (a b : ℕ) (lt : a < b) (bd : b ≤ B.card) (e : T^[a] x = T^[b] x) :
      ∃ i k : ℕ, 0 < k ∧ i+k ≤ B.card ∧ T^[k] (T^[i] x) = T^[i] x := by
    refine ⟨a,b-a,by omega,by omega,?_⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le,← e]
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact build _ _ h (by omega) eq
  exact build _ _ h (by omega) eq.symm

/-- A finite test with two independent obstructions. Only lattice points of
the hull outside the digits need to count toward the word-length budget. -/
theorem empty_iff (r : Rule A T) (B : Finset E)
    (bound : ∀ x, Hull A x → x ∉ A → x ∈ B) :
    EmptyHull A ↔ Rigid A ∧
      ∀ w : List A, 0 < w.length → w.length ≤ B.card →
        ∀ x : E, readBack w x = x → ∀ a ∈ w, a.val = x := by
  constructor
  · intro he
    refine ⟨rigid_of_empty r he,?_⟩
    intro w hw _ x eq
    exact constant_word r w (he _ (cycle_hull w hw x eq)) eq
  rintro ⟨rigid,noCycle⟩ x hx
  by_contra ne
  have out (n : ℕ) : Hull A (T^[n] x) ∧ T^[n] x ∉ A := by
    induction n with
    | zero => exact ⟨hx,ne⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hull_step r ih.1,outside_step r rigid ih.1 ih.2⟩
  obtain ⟨i,k,hk,hik,e⟩ := repetition T x B (fun n => bound _ (out n).1 (out n).2)
  obtain ⟨w,hw,eq⟩ := recover r (T^[i] x) k
  rw [e] at eq
  have hc := noCycle w (by omega) (by omega) _ eq
  cases w with
  | nil => simp at hw; omega
  | cons a w =>
    have t := hc a (by simp)
    exact (out i).2 (t ▸ a.property)

lemma append_read (u v : List A) (x : E) :
    readBack (u ++ v) x = readBack u (readBack v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [readBack,ih]

omit [AddCommGroup E] in
lemma tail_red {a b : A} {w : List A} (h : Reduced (b::w) a) : Reduced w a := by
  intro v e
  exact h (b::v) (congrArg (b :: ·) e)

lemma nonterm (r : Rule A T) {a b : A} {w : List A} (red : Reduced (b::w) a) :
    readBack (b::w) a.val ∉ A := by
  induction w generalizing b with
  | nil =>
    intro h
    have e := fixed r h
    rw [readBack,r.2 _ _ b.property] at e
    have hb : a = b := Subtype.ext (sub_right_inj.mp
      ((show a.val + a.val - a.val = a.val by simp).trans e))
    exact red [] (by rw [hb]; rfl)
  | cons c w ih =>
    intro h
    have e := fixed r h
    rw [readBack,r.2 _ _ b.property] at e
    exact ih (tail_red red) (e.symm ▸ h)

lemma uniqueness (r : Rule A T) {a b : A} {v w : List A}
    (hv : Reduced v a) (hw : Reduced w b)
    (e : readBack v a.val = readBack w b.val) : v = w ∧ a = b := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨rfl,Subtype.ext e⟩
    | cons x w => exact False.elim (nonterm r hw (e ▸ a.property))
  | cons d v ih =>
    cases w with
    | nil => exact False.elim (nonterm r hv (e.symm ▸ b.property))
    | cons x w =>
      rw [readBack,readBack] at e
      have eq := congrArg T e
      rw [r.2 _ _ d.property,r.2 _ _ x.property] at eq
      obtain ⟨rfl,rfl⟩ := ih (tail_red hv) (tail_red hw) eq
      have same : d = x := Subtype.ext (sub_right_inj.mp e)
      exact ⟨by rw [same],rfl⟩

lemma shorten (v : List A) (a : A) :
    ∃ w : List A, Reduced w a ∧ readBack w a.val = readBack v a.val := by
  by_cases h : Reduced v a
  · exact ⟨v,h,rfl⟩
  unfold Reduced at h
  push Not at h
  obtain ⟨w,rfl⟩ := h
  obtain ⟨t,red,ht⟩ := shorten w a
  refine ⟨t,red,?_⟩
  rw [ht,append_read,readBack,readBack,add_sub_cancel_right]
termination_by v.length
decreasing_by simp_all

lemma eventually_digit (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A) (x : E) :
    ∃ n : ℕ, T^[n] x ∈ A := by
  obtain ⟨B,hB⟩ := trap x
  obtain ⟨i,k,hk,_,loopEq⟩ := repetition T x B hB
  obtain ⟨w,hw,e⟩ := recover r (T^[i] x) k
  rw [loopEq] at e
  exact ⟨i,empty _ (cycle_hull w (by omega) _ e)⟩

theorem unique_code (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A) (x : E) :
    ∃! z : List A × A, Reduced z.1 z.2 ∧ readBack z.1 z.2.val = x := by
  obtain ⟨n,h⟩ := eventually_digit r trap empty x
  obtain ⟨v,_,e⟩ := recover r x n
  obtain ⟨w,hw,he⟩ := shorten v ⟨_,h⟩
  have eq : readBack w (T^[n] x) = x := he.trans e
  refine ⟨(w,⟨_,h⟩),⟨hw,eq⟩,?_⟩
  rintro ⟨u,b⟩ ⟨red,ee⟩
  obtain ⟨h₁,h₂⟩ := uniqueness r red hw (ee.trans eq.symm)
  exact Prod.ext h₁ h₂

/-- The converse uses only the absence of reflected hull points. -/
theorem coding_iff (r : Rule A T) (trap : Trapped T) (rigid : Rigid A) :
    EmptyHull A ↔ ∀ x : E, ∃! z : List A × A, Reduced z.1 z.2 ∧ readBack z.1 z.2.val = x := by
  refine ⟨fun emp => unique_code r trap emp,?_⟩
  intro all x hx
  by_contra ne
  obtain ⟨⟨w,a⟩,⟨_,e⟩,_⟩ := all x
  have out (n : ℕ) : Hull A (T^[n] x) ∧ T^[n] x ∉ A := by
    induction n with
    | zero => exact ⟨hx,ne⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hull_step r ih.1,outside_step r rigid ih.1 ih.2⟩
  apply (out w.length).2
  rw [← e,terminal r]
  exact a.property

theorem trapped_lattice {I : Type} [Fintype I] {S : Set (I → ℤ)} {U : (I → ℤ) → I → ℤ}
    (r : Rule S U) (fin : S.Finite) : Trapped U := by
  intro x
  obtain ⟨l,hl⟩ := (fin.insert x).bddBelow
  obtain ⟨u,hu⟩ := (fin.insert x).bddAbove
  refine ⟨Icc l u,?_⟩
  intro n
  induction n with
  | zero => exact mem_Icc.mpr ⟨hl (Set.mem_insert x S),hu (Set.mem_insert x S)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := Set.mem_insert_of_mem x (r.1 (U^[n] x))
    have h₁ := hl h
    have h₂ := hu h
    obtain ⟨low,hi⟩ := mem_Icc.mp ih
    apply mem_Icc.mpr
    have one (j : I) : l j ≤ U (U^[n] x) j ∧ U (U^[n] x) j ≤ u j := by
      have l₁ := h₁ j
      have u₁ := h₂ j
      simp only [Pi.sub_apply,Pi.add_apply] at l₁ u₁
      have hj := low j
      have hk := hi j
      exact (show ∀ a b c d : ℤ, a ≤ b → b ≤ d → a ≤ c + c - b → c + c - b ≤ d → a ≤ c ∧ c ≤ d from by intros; omega) _ _ _ _ hj hk l₁ u₁
    exact ⟨fun j => (one j).1,fun j => (one j).2⟩

variable {I : Type} {g : I → E →ₗ[ℤ] ℤ} {q : E} {f : E →ₗ[ℤ] ℤ}

def Win (g : I → E →ₗ[ℤ] ℤ) (x : E) := ∀ i, 0 < g i x

/-- Only tests on the digits are imposed on the inequalities. -/
def Seed (A : Set E) (q : E) (g : I → E →ₗ[ℤ] ℤ) :=
  q ∈ A ∧ Win g q ∧ (∀ a ∈ A, ∀ i, 0 ≤ g i a) ∧ ∀ a ∈ A, Win g a → a = q

def Top (A : Set E) (q : E) (f : E →ₗ[ℤ] ℤ) :=
  ∀ a ∈ A, a ≠ q → f a < f q

def FirstStep (A : Set E) (q : E) (g : I → E →ₗ[ℤ] ℤ) (x : E) :=
  Win g x ∧ x ≠ q ∧ ∃ a ∈ A, x = q + q - a

def Second (q : E) (g : I → E →ₗ[ℤ] ℤ) (f : E →ₗ[ℤ] ℤ) (x : E) :=
  Win g x ∧ x ≠ q ∧ ∀ y, Win g y → y ≠ q → f x ≤ f y

lemma win_step (r : Rule A T) (seed : Seed A q g) {x : E} (win : Win g x) :
    Win g (T x) := by
  intro i
  have h := seed.2.2.1 _ (r.1 x) i
  rw [map_sub,map_add] at h
  have := win i
  omega

lemma win_iter (r : Rule A T) (seed : Seed A q g) {x : E} (win : Win g x) (n : ℕ) :
    Win g (T^[n] x) := by
  induction n with
  | zero => exact win
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact win_step r seed ih

theorem win_code (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A)
    (seed : Seed A q g) {x : E} (win : Win g x) :
    ∃! w : List A, Reduced w (⟨q,seed.1⟩ : A) ∧ readBack w q = x := by
  obtain ⟨⟨w,a⟩,⟨red,e⟩,_⟩ := unique_code r trap empty x
  change readBack w a.val = x at e
  have t := win_iter r seed win w.length
  rw [← e,terminal r] at t
  have he : a = ⟨q,seed.1⟩ := Subtype.ext (seed.2.2.2 _ a.property t)
  subst a
  refine ⟨w,⟨red,e⟩,?_⟩
  rintro v ⟨hv,ev⟩
  exact (uniqueness r hv red (ev.trans e.symm)).1

/-- Every leading digit contributes a nonnegative deficit. -/
lemma excess (w : List A) (dom : ∀ a ∈ A, f a ≤ f q) :
    f q ≤ f (readBack w q) := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [readBack,map_sub,map_add]
    have := dom _ a.property
    omega

theorem simultaneous (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A)
    (seed : Seed A q g) {x : E} (win : Win g x) :
    ∀ h : E →ₗ[ℤ] ℤ, (∀ a ∈ A, h a ≤ h q) → h q ≤ h x := by
  intro h dom
  obtain ⟨w,⟨_,e⟩,_⟩ := win_code r trap empty seed win
  rw [← e]
  exact excess w dom

lemma top_dom (top : Top A q f) : ∀ a ∈ A, f a ≤ f q := by
  intro a ha
  by_cases e : a = q
  · exact le_of_eq (congrArg f e)
  exact (top a ha e).le

/-- A nonterminal winner has a strict reflected winner with no greater cost.
Every winner that requires more than one inverse step is strictly more expensive. -/
theorem reflection (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A)
    (seed : Seed A q g) (top : Top A q f) {x : E} (win : Win g x) (ne : x ≠ q) :
    ∃ y, FirstStep A q g y ∧ f q < f y ∧ f y ≤ f x ∧ (y ≠ x → f y < f x) := by
  obtain ⟨w,⟨red,e⟩,unique⟩ := win_code r trap empty seed win
  clear unique
  subst x
  induction w with
  | nil => exact False.elim (ne rfl)
  | cons a w ih =>
    cases w with
    | nil =>
      have ht : a.val ≠ q := by
        intro h
        exact red [] (by rw [show a = ⟨_,seed.1⟩ from Subtype.ext h]; rfl)
      refine ⟨_,⟨win,ne,a.val,a.property,rfl⟩,?_,le_rfl,fun h => False.elim (h rfl)⟩
      rw [readBack,readBack,map_sub,map_add]
      have := top a.val a.property ht
      omega
    | cons b w =>
      have wt := win_step r seed win
      rw [readBack,r.2 _ _ a.property] at wt
      have rd := tail_red red
      have nt : readBack (b::w) q ≠ q := fun h => nonterm r rd (h.symm ▸ seed.1)
      obtain ⟨y,hy,gt,le,_⟩ := ih rd wt nt
      have lt : f y < f (readBack (a::b::w) q) := by
        rw [readBack,map_sub,map_add]
        have := top_dom top a.val a.property
        omega
      exact ⟨y,hy,gt,lt.le,fun _ => lt⟩

/-- The complete second layer of the strict cone can be extracted by testing
only points of the form 2q−a. All ties are retained. -/
theorem second_iff (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A)
    (seed : Seed A q g) (top : Top A q f) (x : E) :
    Second q g f x ↔ FirstStep A q g x ∧ ∀ y, FirstStep A q g y → f x ≤ f y := by
  constructor
  · rintro ⟨win,ne,opt⟩
    obtain ⟨y,hy,_,_,lt⟩ := reflection r trap empty seed top win ne
    have eq : y = x := by_contra fun h => (lt h).not_ge (opt y hy.1 hy.2.1)
    exact ⟨eq ▸ hy,fun z hz => opt z hz.1 hz.2.1⟩
  rintro ⟨hx,opt⟩
  refine ⟨hx.1,hx.2.1,?_⟩
  intro y hy ne
  obtain ⟨z,hz,_,le,_⟩ := reflection r trap empty seed top hy ne
  exact (opt _ hz).trans le

lemma growth (r : Rule A T) (top : Top A q f) (x : E) (n : ℕ) :
    (2:ℤ)^n * (f (T^[n] x) - f q) ≤ f x - f q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := top_dom top _ (r.1 (T^[n] x))
    rw [map_sub,map_add] at h
    rw [Function.iterate_succ_apply',pow_succ,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (by omega) (by positivity)) ih

/-- A budget bound gives a finite decoding depth once a lower bound on the
second gap is known. That lower bound itself requires only one-digit tests. -/
theorem window (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A)
    (seed : Seed A q g) (top : Top A q f) {δ : ℤ}
    (gap : ∀ y, FirstStep A q g y → δ ≤ f y - f q)
    (n : ℕ) {x : E} (win : Win g x) (budget : f x - f q < (2:ℤ)^n * δ) :
    T^[n] x = q ∧ ∃! w : List A, w.length = n ∧ readBack w q = x := by
  have eq : T^[n] x = q := by
    by_contra ne
    obtain ⟨y,hy,_,le,_⟩ := reflection r trap empty seed top (win_iter r seed win n) ne
    have low : δ ≤ f (T^[n] x) - f q := (gap _ hy).trans (by omega)
    exact budget.not_ge ((mul_le_mul_of_nonneg_left low (by positivity)).trans (growth r top x n))
  obtain ⟨w,hw,hx⟩ := recover r x n
  rw [eq] at hx
  refine ⟨eq, w,⟨hw,hx⟩,?_⟩
  rintro v ⟨hv,ev⟩
  have e : readBack v q = readBack w q := ev.trans hx.symm
  have len : v.length = w.length := hv.trans hw.symm
  clear ev hx hv hw
  induction v generalizing w with
  | nil => cases w with
    | nil => rfl
    | cons => simp at len
  | cons d v ih =>
    cases w with
    | nil => simp at len
    | cons a w =>
      rw [readBack,readBack] at e
      have et := congrArg T e
      rw [r.2 _ _ d.property,r.2 _ _ a.property] at et
      have ea : d = a := Subtype.ext (sub_right_inj.mp ((congrArg (fun z => z + z - d.val) et.symm).trans e))
      rw [ea,ih w et (by simpa using len)]

/-- A sharp one-dimensional example at every depth. -/
theorem sharp_window :
    ∃ (A : Set ℤ) (T : ℤ → ℤ) (g : Unit → ℤ →ₗ[ℤ] ℤ) (f : ℤ →ₗ[ℤ] ℤ),
      A.Finite ∧ Rule A T ∧ Trapped T ∧ EmptyHull A ∧ Seed A 1 g ∧ Top A 1 f ∧
      Second 1 g f 2 ∧ f 2 - f 1 = 1 ∧
      ∀ n : ℕ, ∃ x : ℤ, Win g x ∧ f x - f 1 = (2:ℤ)^n ∧ T^[n] x ≠ 1 := by
  let A : Set ℤ := {0,1}
  let T : ℤ → ℤ := fun x => (x+1)/2
  let f : ℤ →ₗ[ℤ] ℤ := LinearMap.id
  let g : Unit → ℤ →ₗ[ℤ] ℤ := fun _ => f
  have one (x : ℤ) : Win g x ↔ 0 < x := ⟨fun h => h (),fun h _ => h⟩
  have box (x : ℤ) (n : ℕ) : T^[n] x ∈ Icc (min x 0) (max x 1) := by
    induction n with
    | zero => simpa only [Function.iterate_zero_apply,mem_Icc] using
        And.intro (min_le_left x 0) (le_max_left x 1)
    | succ n ih =>
      rw [Function.iterate_succ_apply',mem_Icc]
      rw [mem_Icc] at ih
      unfold T at *
      omega
  have lift (n : ℕ) : T^[n] (1 + (2:ℤ)^n) = 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply,pow_succ,
        show T (1 + (2:ℤ)^n * 2) = 1 + (2:ℤ)^n by unfold T; omega,ih]
  refine ⟨A,T,g,f,by simp [A],⟨?_,?_⟩,fun x => ⟨_,box x⟩,?_,⟨by simp [A],
    (one 1).mpr (by decide),?_,?_⟩,?_,⟨(one 2).mpr (by decide),by decide,?_⟩,rfl,?_⟩
  · intro x
    simp only [A,T,Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  · rintro y a (rfl|rfl) <;> unfold T <;> omega
  · intro x h
    have hl := h f 0 (by simp [A,f])
    have hu := h (-f) (-1) (by simp [A,f])
    simp only [f,LinearMap.id_apply,LinearMap.neg_apply] at hl hu
    simp only [A,Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  · rintro x (rfl|rfl) i <;> simp [g,f]
  · intro x hx hw
    rw [one] at hw
    simp only [A,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    omega
  · rintro a (rfl|rfl) h
    · exact (show (0:ℤ) < 1 by decide)
    exact False.elim (h rfl)
  · intro y hw ne
    rw [one] at hw
    change (2:ℤ) ≤ y
    omega
  · intro n
    refine ⟨1+(2:ℤ)^n,(one _).mpr (by positivity),?_,by rw [lift];decide⟩
    change 1 + (2:ℤ)^n - 1 = _
    omega

end Graviterra.Basins

namespace Graviterra.GridApplication
open Graviterra.Ceiling Graviterra.Grids Graviterra.Basins Finset
open scoped Classical
variable {J : Type} [Fintype J]

omit [Fintype J] in
lemma sameParity {x y : Pt J} (z : Pt J) (h : z + z = x + y) :
    parityMap x = parityMap y := by
  apply Prod.ext
  · funext i
    apply (residueDigit_eq _ _).mpr
    have e : z.1 i + z.1 i = x.1 i + y.1 i := congrArg (fun a => a.1 i) h
    omega
  funext i
  apply (residueDigit_eq _ _).mpr
  have e : z.2 i + z.2 i = x.2 i + y.2 i := congrArg (fun a => a.2 i) h
  omega

theorem cube_rule (J : Type) [Fintype J] :
    ∃ T : Pt J → Pt J, Rule (D J) T ∧ Trapped T ∧ EmptyHull (D J) := by
  choose digit mem T eq using (pairs (J:=J))
  have r : Rule (D J) T := by
    constructor
    · intro x
      rw [eq,add_sub_cancel_left]
      exact mem x
    intro y a ha
    let x := y + y - a
    have e : y + y = x + a := (sub_add_cancel _ _).symm
    have same : digit x = a :=
      parityMap_injective (mem x) ha
        ((sameParity _ (eq x)).symm.trans (sameParity _ e))
    have tie : T x + T x = y + y := by rw [eq,same,← e]
    apply Prod.ext
    · funext j
      have h : (T x).1 j + (T x).1 j = y.1 j + y.1 j := congrArg (fun v => v.1 j) tie
      change (T x).1 j = y.1 j
      omega
    funext j
    have h : (T x).2 j + (T x).2 j = y.2 j + y.2 j := congrArg (fun v => v.2 j) tie
    change (T x).2 j = y.2 j
    omega
  refine ⟨T,r,?_,lattice_empty population⟩
  intro x
  obtain ⟨l,hl⟩ := (population.insert x).bddBelow
  obtain ⟨u,hu⟩ := (population.insert x).bddAbove
  refine ⟨Icc l u,?_⟩
  intro n
  induction n with
  | zero => exact mem_Icc.mpr ⟨hl (Set.mem_insert x _), hu (Set.mem_insert x _)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',mem_Icc]
    obtain ⟨lb,ub⟩ := mem_Icc.mp ih
    have hd := Set.mem_insert_of_mem x (mem (T^[n] x))
    have l' := hl hd
    have u' := hu hd
    have m (l u x y z : ℤ) (hx : l ≤ x) (hx' : x ≤ u)
        (hy : l ≤ y) (hy' : y ≤ u) (ez : z+z=x+y) : l ≤ z ∧ z ≤ u := by omega
    have first (i : Fin 5) := m _ _ _ _ ((T (T^[n] x)).1 i) (lb.1 i) (ub.1 i)
      (l'.1 i) (u'.1 i) (congrArg (fun v => v.1 i) (eq (T^[n] x)))
    have second (j : J) := m _ _ _ _ ((T (T^[n] x)).2 j) (lb.2 j) (ub.2 j)
      (l'.2 j) (u'.2 j) (congrArg (fun v => v.2 j) (eq (T^[n] x)))
    exact ⟨⟨fun i => (first i).1, fun j => (second j).1⟩,
      ⟨fun i => (first i).2,fun j => (second j).2⟩⟩

variable (a b c : ℤ)

def mass : Pt J →ₗ[ℤ] ℤ where
  toFun x := ∑ i, forward a b c x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' d x := by
    change ∑ i, (forward a b c (d • x)) i = d • ∑ i, (forward a b c x) i
    rw [map_smul,Finset.smul_sum]
    rfl

omit [Fintype J] in
lemma injective_coordinate : Function.Injective (forward (J:=J) a b c) := by
  intro x y e
  have h₁ : r₁ x.1 = r₁ y.1 := congrFun e (.inl 0)
  have h₂ : r₂ x.1 = r₂ y.1 := congrFun e (.inl 1)
  have h₃ : r₃ x.1 = r₃ y.1 := congrFun e (.inl 2)
  have h₄ : r₄ x.1 = r₄ y.1 := congrFun e (.inl 3)
  have h₅ : r₅ x.1 = r₅ y.1 := by
    have h := congrFun e (.inl 4)
    simp [forward,h₁,h₂,h₃] at h
    exact h
  apply Prod.ext
  · unfold r₅ at h₅
    simp only [r₁,r₂,r₃,r₄] at *
    funext i
    fin_cases i
    · change x.1 0 = y.1 0; omega
    · change x.1 1 = y.1 1; omega
    · change x.1 2 = y.1 2; omega
    · change x.1 3 = y.1 3; omega
    · change x.1 4 = y.1 4; omega
  funext j
  have h := congrFun e (.inr j)
  simp [forward,h₄] at h
  exact h

lemma dominates (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {x : Pt J} (hx : x ∈ D J) :
    forward a b c x ≤ forward a b c (q J) := by
  intro i
  by_cases h : x = 0
  · rw [h,map_zero]
    exact ((reserve _ _ _ 0 ha hb (by simpa using hc) q_mem q_ne).1 i).1.le
  exact ((reserve _ _ _ 0 ha hb (by simpa using hc) hx h).1 i).2

theorem mass_top (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Top (D J) (q J) (mass a b c) := by
  intro x hx ne
  have le := dominates a b c ha hb hc hx
  have lt : ∃ j, forward a b c x j < forward a b c (q J) j := by
    by_contra! h
    exact ne (injective_coordinate a b c (funext fun j => le_antisymm (le j) (h j)))
  obtain ⟨j,hj⟩ := lt
  exact sum_lt_sum (fun i _ => le i) ⟨j,mem_univ _,hj⟩

def Separates (g : Contact J → Pt J →ₗ[ℤ] ℤ) :=
  ∀ u, g u u.val = 0 ∧ ∀ z ∈ D J, z ≠ 0 → z ≠ u.val → 0 < g u z

theorem cube_seed (J : Type) [Fintype J] :
    (∃ g : Contact J → Pt J →ₗ[ℤ] ℤ, Separates g) ∧
    ∀ g : Contact J → Pt J →ₗ[ℤ] ℤ, Separates g → Seed (D J) (q J) g := by
  constructor
  · choose g h₁ h₂ using exposed_rays (J:=J) population
    exact ⟨g,fun i => ⟨h₁ i,h₂ i⟩⟩
  intro g sep
  refine ⟨q_mem,fun i => (sep i).2 _ q_mem q_ne (Ne.symm i.property.2.2),?_,?_⟩
  · intro x hx i
    by_cases e : x = 0
    · rw [e,map_zero]
    by_cases e' : x = i.val
    · rw [e',(sep i).1]
    exact ((sep i).2 x hx e e').le
  intro x hx win
  have nz : x ≠ 0 := by
    intro h
    have many : 2^5 ≤ 2^(5+Fintype.card J) := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨i⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (Contact J) by
      rw [card_contacts];omega)).1
    have w := win i
    rw [h,map_zero] at w
    exact lt_irrefl _ w
  by_contra ne
  let i : Contact J := ⟨x,hx,nz,ne⟩
  exact (win i).ne' (sep i).1

/-- Classification at every budget for every separating system on the signed cubes. -/
theorem cube_optimizer (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {g : Contact J → Pt J →ₗ[ℤ] ℤ} (sep : Separates g) :
    let f : Pt J →ₗ[ℤ] ℤ := mass a b c
    (∀ x, Win g x → x ≠ q J → f (q J) < f x) ∧
    (∀ x, Second (q J) g f x ↔ FirstStep (D J) (q J) g x ∧
      ∀ y, FirstStep (D J) (q J) g y → f x ≤ f y) ∧
    ∃ z, Second (q J) g f z ∧
      ∀ (n : ℕ) (x : Pt J), Win g x →
        f x - f (q J) < (2:ℤ)^n * (f z - f (q J)) →
        ∃! w : List (D J), w.length = n ∧ readBack w (q J) = x := by
  let f : Pt J →ₗ[ℤ] ℤ := mass a b c
  obtain ⟨T,r,trap,empty⟩ := cube_rule J
  have seed := (cube_seed J).2 g sep
  have top : Top (D J) (q J) f := mass_top a b c ha hb hc
  refine ⟨?_,second_iff r trap empty seed top,?_⟩
  · intro x win ne
    obtain ⟨y,_,lt,le,_⟩ := reflection r trap empty seed top win ne
    exact lt.trans_le le
  let S := {y | FirstStep (D J) (q J) g y}
  have fin : S.Finite := (population.image (fun x : Pt J => q J + q J - x)).subset (by
    rintro z ⟨_,_,d,hd,rfl⟩
    exact ⟨d,hd,rfl⟩)
  have start : q J + q J ∈ S := by
    refine ⟨?_,?_,0,zero_mem,by simp⟩
    · intro i
      rw [map_add]
      exact add_pos (seed.2.1 i) (seed.2.1 i)
    simpa using (q_ne (J:=J))
  obtain ⟨z,hz,least⟩ := exists_min_image fin.toFinset f
    ⟨_,fin.mem_toFinset.mpr start⟩
  have best : Second (q J) g f z := (second_iff r trap empty seed top _).mpr
    ⟨fin.mem_toFinset.mp hz,fun _ hy => least _ (fin.mem_toFinset.mpr hy)⟩
  refine ⟨z,best,?_⟩
  intro n x win bound
  exact (window r trap empty seed top
    (δ := f z - f (q J)) (fun y hy => by have := best.2.2 y hy.1 hy.2.1; omega) n win bound).2

end Graviterra.GridApplication
end

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Graviterra · Exact integer tables for the first win

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The last two coordinates of a four-probe row are zero. The mask
requires the same two coordinates of each test word to vanish.
-/
namespace Graviterra.Tables

@[expose] public section

structure Pt where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving DecidableEq

def dot (u x : Pt) :=
  u.a*x.a + u.b*x.b + u.c*x.c + u.d*x.d + u.e*x.e + u.f*x.f

def one : Pt := ⟨1,1,1,1,1,1⟩
def zero : Pt := ⟨0,0,0,0,0,0⟩
def size (x : Pt) : ℕ := dot one x

structure Reading where
  word : Pt
  root : ℕ
  best : ℕ

structure Table where
  mask : Pt
  budget : ℕ
  root : Pt
  pairs : List (Pt × Pt)
  marks : List Reading

def high (x : Pt) : ℕ := max x.a (max x.b (max x.c (max x.d (max x.e x.f))))

def peak (t : Table) : ℕ := t.pairs.foldr (fun a n => max (high a.1) n) (high t.root)

def Permitted (t : Table) (x : Pt) := dot t.mask x = 0 ∧ 0 < size x

def Output (t : Table) :=
  (∀ i, i < t.pairs.length →
    let w := (t.pairs[i]?.getD (zero,zero)).2
    Permitted t w ∧ size w ≤ t.budget ∧
      ∀ j, j < t.pairs.length →
        let rival := (t.pairs[j]?.getD (zero,zero)).1
        if i = j then dot t.root w < dot rival w else dot rival w < dot t.root w) ∧
  (∀ m ∈ t.marks, Permitted t m.word ∧ size m.word = t.budget+1 ∧
    dot t.root m.word = m.root ∧ m.best < m.root ∧
    (∀ a ∈ t.pairs, dot a.1 m.word ≤ m.best) ∧ ∃ a ∈ t.pairs, dot a.1 m.word = m.best) ∧
  (∀ x, Permitted t x → size x ≤ t.budget+1 →
    ((∀ a ∈ t.pairs, dot a.1 x < dot t.root x) ↔ ∃ m ∈ t.marks, x = m.word) ∧
    ((¬ ∃ m ∈ t.marks, x = m.word) → ∃ a ∈ t.pairs, dot t.root x < dot a.1 x))

end

@[expose] public section

def below (u v : Pt) : Bool := u.a ≤ v.a && u.b ≤ v.b && u.c ≤ v.c &&
    u.d ≤ v.d && u.e ≤ v.e && u.f ≤ v.f

private lemma mono {u v : Pt} (h : below u v) (x : Pt) : dot u x ≤ dot v x := by
  simp [below] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  unfold dot
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ b))
    (Nat.mul_le_mul_right _ c)) (Nat.mul_le_mul_right _ d))
    (Nat.mul_le_mul_right _ e)) (Nat.mul_le_mul_right _ f)

private lemma exactHit {u v : Pt} (h : below u v) (e : size v ≤ size u) : v = u := by
  cases u
  cases v
  simp [size,dot,one,below] at h e
  congr <;> omega

def plus (u v : Pt) : Pt := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d,u.e+v.e,u.f+v.f⟩
def scale (n : ℕ) (u : Pt) : Pt := ⟨n*u.a,n*u.b,n*u.c,n*u.d,n*u.e,n*u.f⟩

private lemma add (u v x : Pt) : dot (plus u v) x = dot u x + dot v x := by
  simp only [dot,plus];ring

private lemma mul (n : ℕ) (u x : Pt) : dot (scale n u) x = n * dot u x := by
  simp only [dot,scale];ring

@[simp] private lemma dot_zero (x : Pt) : dot zero x = 0 := by simp [dot,zero]

structure Row where
  lhs : Pt
  rhs : Pt
  l : ℕ
  r : ℕ

def holds (x : Pt) (c : Row) := dot c.lhs x + c.l ≤ dot c.rhs x + c.r
def empty : Row := ⟨zero,zero,0,0⟩
def weighted (n : ℕ) (u v : Row) : Row :=
  ⟨plus (scale n u.lhs) v.lhs,plus (scale n u.rhs) v.rhs,n*u.l+v.l,n*u.r+v.r⟩

private lemma combine {x : Pt} {u v : Row} (a : holds x u) (b : holds x v) (n : ℕ) :
    holds x (weighted n u v) := by
  unfold holds at *
  simp only [weighted,add,mul]
  have := Nat.mul_le_mul_left n a
  simp only [Nat.mul_add] at this
  omega

def mix (cs : List Row) : List (ℕ × ℕ) → Row
  | [] => empty
  | (i,n)::tl => weighted n (cs[i]?.getD empty) (mix cs tl)

private lemma ok_mix {x : Pt} {cs : List Row} (h : ∀ c ∈ cs, holds x c) (w) :
    holds x (mix cs w) := by
  induction w with
  | nil => simp [mix,holds,empty]
  | cons a tl ih =>
    obtain ⟨i,n⟩ := a
    refine combine ?_ ih n
    by_cases hi : i < cs.length
    · simp [hi,h _ (List.getElem_mem hi)]
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hi),holds,empty]

def rejects (c : Row) : Bool := below c.rhs c.lhs && c.r < c.l

private lemma impossible {x : Pt} {cs : List Row} (h : ∀ c ∈ cs, holds x c)
    (w : List (ℕ × ℕ)) (bad : rejects (mix cs w)) : False := by
  simp only [rejects,Bool.and_eq_true,decide_eq_true_eq] at bad
  have le := ok_mix h w
  unfold holds at le
  have := mono bad.1 x
  omega

inductive Axis where
  | a | b | c | d | e | f

def unit : Axis → Pt
  | .a => ⟨1,0,0,0,0,0⟩
  | .b => ⟨0,1,0,0,0,0⟩
  | .c => ⟨0,0,1,0,0,0⟩
  | .d => ⟨0,0,0,1,0,0⟩
  | .e => ⟨0,0,0,0,1,0⟩
  | .f => ⟨0,0,0,0,0,1⟩

def put (l : Pt) (n : ℕ) : Axis → Pt
  | .a => {l with a := n}
  | .b => {l with b := n}
  | .c => {l with c := n}
  | .d => {l with d := n}
  | .e => {l with e := n}
  | .f => {l with f := n}

private lemma put_le {l x : Pt} {n : ℕ} {i : Axis} (h : below l x) (e : n ≤ dot (unit i) x) :
    below (put l n i) x := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  cases i <;> simp [put,dot,unit] at e ⊢ <;> tauto

inductive Tree where
  | hit
  | reject (w : List (ℕ × ℕ))
  | split (i : Axis) (n : ℕ) (left right : Tree)

def small (i : Axis) (n : ℕ) : Row := ⟨unit i,zero,0,n⟩
def large (i : Axis) (n : ℕ) : Row := ⟨zero,unit i,n+1,0⟩

def check (t : Table) (l : Pt) (cs : List Row) : Tree → Bool
  | .hit => t.budget+1 ≤ size l && t.marks.any (fun m => decide (m.word = l))
  | .reject w => rejects (mix cs w)
  | .split i n s u => check t l (small i n :: cs) s &&
      check t (put l (n+1) i) (large i n :: cs) u

private lemma path (t : Table) (x : Pt) (sizeX : size x ≤ t.budget+1) (z : Tree) :
    ∀ l cs, below l x → (∀ c ∈ cs, holds x c) → check t l cs z →
      ∃ m ∈ t.marks, x = m.word := by
  induction z with
  | hit =>
    intro l cs low _ hit
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hit
    obtain ⟨m,hm,e⟩ := hit.2
    exact ⟨m,hm,(exactHit low (sizeX.trans hit.1)).trans e.symm⟩
  | reject w =>
    intro l cs _ h bad
    exact (impossible h w bad).elim
  | split i n s u ih1 ih2 =>
    intro l cs low h ok
    rw [check,Bool.and_eq_true] at ok
    by_cases little : dot (unit i) x ≤ n
    · refine ih1 _ _ low ?_ ok.1
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · simpa [holds,small] using little
      exact h c hc
    refine ih2 _ _ (put_le low (show n+1 ≤ dot (unit i) x by omega)) ?_ ok.2
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · simp [holds,large];omega
    exact h c hc

def initial (t : Table) : List Row :=
  (t.pairs.map (fun a => ⟨a.1,t.root,0,0⟩)) ++
    [⟨one,zero,0,t.budget+1⟩,⟨zero,one,1,0⟩,⟨t.mask,zero,0,0⟩]

def privateTests (t : Table) : Bool :=
  (List.range t.pairs.length).all fun i =>
    let w := (t.pairs[i]?.getD (zero,zero)).2
    (dot t.mask w == 0) && (0 < size w) && (size w ≤ t.budget) &&
      (List.range t.pairs.length).all fun j =>
        let r := (t.pairs[j]?.getD (zero,zero)).1
        if i = j then decide (dot t.root w < dot r w) else decide (dot r w < dot t.root w)

def marksTest (t : Table) : Bool :=
  t.marks.all fun m =>
    (dot t.mask m.word == 0) && (0 < size m.word) &&
    (size m.word == t.budget+1) && (dot t.root m.word == m.root) && (m.best < m.root) &&
    t.pairs.all (fun a => dot a.1 m.word ≤ m.best) &&
    t.pairs.any (fun a => dot a.1 m.word == m.best)

def verified (t : Table) (z : Tree) : Bool :=
  privateTests t && marksTest t && check t zero (initial t) z

/-- Each rejected branch is a nonnegative integer combination of valid
inequalities with an impossible right side. Each surviving branch fixes
a listed word by the total budget. -/
theorem certify (t : Table) (z : Tree) (good : verified t z) : Output t := by
  simp only [verified,privateTests,marksTest,List.all_eq_true,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
  obtain ⟨⟨del,marks⟩,pruning⟩ := good
  refine ⟨?_,?_,?_⟩
  · intro i hi w
    obtain ⟨⟨⟨mask,pos⟩,small⟩,beats⟩ := del i hi
    refine ⟨⟨mask,pos⟩,small,?_⟩
    intro j hj r
    have := beats j hj
    unfold w r
    split <;> simp_all only [ite_true,ite_false,decide_eq_true_eq]
  · intro m hm
    obtain ⟨⟨⟨⟨⟨⟨mask,pos⟩,big⟩,root⟩,strict⟩,le⟩,best⟩ := marks m hm
    exact ⟨⟨mask,pos⟩,big,root,strict,le,best⟩
  intro x px total
  have weak (h : ∀ a ∈ t.pairs, dot a.1 x ≤ dot t.root x) :
      ∃ m ∈ t.marks, x = m.word := by
    apply path t x total z zero (initial t) _ _ pruning
    · simp [below,zero]
    intro c hc
    simp only [initial,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with ⟨a,ha,rfl⟩|rfl|rfl|rfl
    · simpa [holds] using h a ha
    · simpa [holds,size] using total
    · simpa [holds,size] using (show 1 ≤ size x from px.2)
    simp [holds,px.1]
  refine ⟨⟨fun h => weak (fun a ha => (h a ha).le),?_⟩,?_⟩
  · rintro ⟨m,hm,rfl⟩ a ha
    obtain ⟨⟨⟨⟨_,root⟩,strict⟩,le⟩,_⟩ := marks m hm
    exact (le a ha).trans_lt (strict.trans_eq root.symm)
  intro absent
  by_contra! all
  exact absent (weak all)

end
end Graviterra.Tables

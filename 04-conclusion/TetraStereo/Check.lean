module
public import TetraStereo.Reduction
@[expose] public section
/-! Graviterra · An auditable coverage tree for four-dimensional smooth configurations. -/
namespace Graviterra.Smooth
open Finset

def top : Q := ⟨3,7,9,11⟩
def row0 : List Q :=
  [⟨2,7,9,11⟩,
   ⟨3,6,9,11⟩,
   ⟨2,6,7,9⟩,
   ⟨3,7,8,11⟩,
   ⟨2,5,6,7⟩,
   ⟨3,6,8,9⟩,
   ⟨2,6,8,9⟩,
   ⟨3,7,9,10⟩,
   ⟨2,7,9,10⟩,
   ⟨1,4,5,6⟩,
   ⟨2,4,5,6⟩,
   ⟨3,7,8,10⟩,
   ⟨2,5,6,8⟩,
   ⟨3,6,8,10⟩]
def row1 : List Q :=
  [⟨2,7,9,11⟩,
   ⟨3,6,9,11⟩,
   ⟨2,6,7,9⟩,
   ⟨3,7,8,11⟩,
   ⟨2,5,6,7⟩,
   ⟨3,6,8,9⟩,
   ⟨2,6,8,9⟩,
   ⟨3,7,9,10⟩,
   ⟨2,5,7,8⟩,
   ⟨1,4,5,6⟩,
   ⟨2,4,5,6⟩,
   ⟨3,7,8,10⟩,
   ⟨2,5,6,8⟩,
   ⟨3,6,8,10⟩]
def row2 : List Q :=
  [⟨2,7,9,11⟩,
   ⟨3,6,9,11⟩,
   ⟨2,6,7,9⟩,
   ⟨3,7,8,11⟩,
   ⟨2,5,6,7⟩,
   ⟨3,6,8,9⟩,
   ⟨2,4,6,7⟩,
   ⟨3,7,9,10⟩,
   ⟨2,5,7,8⟩,
   ⟨1,4,5,6⟩,
   ⟨2,4,5,6⟩,
   ⟨3,7,8,10⟩,
   ⟨2,5,6,8⟩,
   ⟨3,6,8,10⟩]

def Listed (q : Q) (U : Finset Q) : Prop :=
  q = top ∧ (U = row0.toFinset ∨ U = row1.toFinset ∨ U = row2.toFinset)

def upto (m r : ℕ) := (List.range ((m+r)/2)).map (fun i => 2*(i+1)-r)

def choices (q : Q) (p : ℕ) : List Q :=
  (upto q.a (p%2)).flatMap fun a =>
  (upto q.b (p/2%2)).flatMap fun b =>
  (upto q.c (p/4%2)).flatMap fun c =>
  (upto q.d (p/8%2)).map fun d => ⟨a,b,c,d⟩

private theorem here {n m r : ℕ} (a : 0 < n) (b : n ≤ m) (c : r = n%2) :
    n ∈ upto m r :=
  List.mem_map.mpr ⟨(n-1)/2,List.mem_range.mpr (by omega),by omega⟩

private theorem exhaustive {q x : Q} (a : Pos x) (b : Below x q) : x ∈ choices q (code x) := by
  unfold choices
  exact List.mem_flatMap.mpr ⟨x.a,here a.1 b.1 (by unfold code; omega),
    List.mem_flatMap.mpr ⟨x.b,here a.2.1 b.2.1 (by unfold code; omega),
    List.mem_flatMap.mpr ⟨x.c,here a.2.2.1 b.2.2.1 (by unfold code; omega),
    List.mem_map.mpr ⟨x.d,here a.2.2.2 b.2.2.2 (by unfold code; omega),rfl⟩⟩⟩⟩

def pick (s : List Q) (x : Q) (n : ℕ) := s[n]?.getD x

def bad (q : Q) (s : List Q) (x : Q) (n : ℕ) : Bool :=
  if 1 < divisor x then true else
  let y := pick s x (n%16)
  let z := pick s x (n/16%16)
  let u := pick s x (n/256%16)
  let a := n/4096%65536
  let b := n/268435456%65536
  let c := n/17592186044416%65536
  let d := n/1152921504606846976%65536
  let t := mix a b c d x y z u
  let g := divisor t
  0 < a && 0 < b && decide (x ≠ y) &&
    (t.a < g*q.a || t.b < g*q.b || t.c < g*q.c || t.d < g*q.d)

variable {q : Q} {U : Finset Q} {s : List Q} {x : Q}
private theorem never_bad (ok : Safe q U) (prev : ∀ p ∈ s, p ∈ U)
    (now : x ∈ U) (n : ℕ) : bad q s x n = false := by
  have get (i) : pick s x i ∈ U := by
    unfold pick
    by_cases h : i < s.length
    · simp [h,prev _ (List.getElem_mem h)]
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h),now]
  by_contra! h
  simp only [bad,not_lt.mpr (ok.prim _ now),ite_false,Bool.not_eq_false,
    Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨pa,pb⟩,ne⟩,badrow⟩ := h
  have lim := ok.clean x now _ (get (n%16)) _ (get (n/16%16)) _ (get (n/256%16)) ne
    _ _ (n/17592186044416%65536) (n/1152921504606846976%65536) pa pb
  simp only [Below,times] at lim
  omega

def remaining (q : Q) (s : List Q) (n : ℕ) : List Q → List Q
  | [] => []
  | x::xs =>
    let tail := remaining q s (n/75557863725914323419136) xs
    if bad q s x n then tail else x::tail

private theorem retained (ok : Safe q U) (prev : ∀ p ∈ s, p ∈ U) (now : x ∈ U)
    (xs : List Q) (n : ℕ) (mem : x ∈ xs) :
    x ∈ remaining q s n xs := by
  induction xs generalizing n with
  | nil => simp at mem
  | cons y ys ih =>
    rw [remaining]
    rcases List.mem_cons.mp mem with rfl|tail
    · simp [never_bad ok prev now]
    have := ih (n/75557863725914323419136) tail
    split <;> simp [this]

inductive Tree where
  | stop
  | matchRow
  | cut (index bits : ℕ)
  | ask (p flags : ℕ) (present : Tree)
  | both (hit tail : Tree)

def seen (s row : List Q) : Bool := row.all fun x => decide (x ∈ s)

def run (q : Q) (s : List Q) (pending : Option (List Q)) : Tree → Bool
  | .stop => match pending with
    | none => false
    | some xs => xs.isEmpty
  | .matchRow => decide (q = top) && (seen s row0 || seen s row1 || seen s row2)
  | .cut i n => 1 < divisor q || bad q s (pick s q i) n && i < s.length
  | .ask p flags t =>
    0 < p && p < 16 && decide (p ≠ code q) &&
    run q s (some (remaining q s flags (choices q p))) t
  | .both hit tail => match pending with
    | some (x::xs) => run q (x::s) none hit && run q s (some xs) tail
    | _ => false

private theorem seen_eq (ok : Safe q U) (prev : ∀ p ∈ s, p ∈ U)
    (r : List Q) (cnt : r.toFinset.card = 14) (hs : seen s r) : U = r.toFinset := by
  have sub : r.toFinset ⊆ U := by
    intro x hx
    exact prev x (of_decide_eq_true (List.all_eq_true.mp hs x (List.mem_toFinset.mp hx)))
  exact (eq_of_subset_of_card_le sub (ok.size.trans cnt.symm).le).symm

theorem classification (ok : Safe q U) (z : Tree) (s : List Q) (pending : Option (List Q))
    (prev : ∀ p ∈ s, p ∈ U)
    (live : ∀ xs, pending = some xs → ∃ x ∈ U, x ∈ xs)
    (h : run q s pending z) : Listed q U := by
  induction z generalizing s pending with
  | stop =>
    cases pending with
    | none => simp [run] at h
    | some xs =>
      obtain ⟨x,_,hx⟩ := live xs rfl
      cases xs <;> simp_all [run]
  | matchRow =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨h.1,?_⟩
    rcases h.2 with (a|a)|a
    · exact .inl (seen_eq ok prev row0 (by decide +kernel) a)
    · exact .inr (.inl (seen_eq ok prev row1 (by decide +kernel) a))
    exact .inr (.inr (seen_eq ok prev row2 (by decide +kernel) a))
  | cut i n =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    rcases h with a|⟨a,b⟩
    · exact (not_lt.mpr ok.top a).elim
    have mem : pick s q i ∈ U := by simp [pick,b,prev _ (List.getElem_mem b)]
    exact Bool.false_ne_true ((never_bad ok prev mem n).symm.trans a) |>.elim
  | ask p flags present ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨lo,hi⟩,na⟩,branches⟩ := h
    obtain ⟨x,hx,rfl⟩ := ok.covers _ lo hi na
    refine ih _ _ prev ?_ branches
    intro xs eq
    cases eq
    exact ⟨x,hx,retained ok prev hx _ _ (exhaustive (ok.pos _ hx) (ok.bound _ hx))⟩
  | both hit tail ih1 ih2 =>
    rcases pending with _|(_|⟨x,xs⟩)
    · simp [run] at h
    · simp [run] at h
    rw [run,Bool.and_eq_true] at h
    obtain ⟨y,hy,mem⟩ := live _ rfl
    rcases List.mem_cons.mp mem with rfl|mem
    · refine ih1 _ _ ?_ (by simp) h.1
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact hy
      exact prev _ hp
    exact ih2 _ _ prev (by intro ls eq; cases eq; exact ⟨y,hy,mem⟩) h.2
end Graviterra.Smooth

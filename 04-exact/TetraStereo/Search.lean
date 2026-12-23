module
public import TetraStereo.Dip

@[expose] public section
/-!
# Graviterra · Integer certificates for the four-probe upper bounds
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

To query a parity, handle every possible contact of that parity. The
two omission codes are fixed at the root and cannot be queried.
A point can be discarded when a nonnegative combination with previous
contacts is an affordable ray and uses two distinct contacts.
-/
namespace Graviterra.Four
open Finset Graviterra.Uniform
open scoped Classical

def digit (c : ℕ) : Q := ⟨c%2,c/2%2,c/4%2,c/8%2⟩

/-- Lexicographically increasing nonnegative increments of total weight at most five.
The first coordinate varies slowest and the last fastest. Filtering for a fixed
budget and parity retains the ordering used by the seven-copy checker. -/
def deltas : List Q :=
  (List.range 6).flatMap fun a =>
    (List.range (6-a)).flatMap fun b =>
      (List.range (6-a-b)).flatMap fun c =>
        (List.range (6-a-b-c)).map fun d => ⟨a,b,c,d⟩

private theorem delta_mem (x : Q) (small : wt x ≤ 5) : x ∈ deltas := by
  unfold wt at small
  exact List.mem_flatMap.mpr ⟨x.a,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨x.b,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨x.c,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨x.d,List.mem_range.mpr (by omega),rfl⟩⟩⟩⟩

def choices (N c : ℕ) : List Q :=
  (deltas.map (fun d => plus (digit c) (times 2 d))).filter (fun x => wt x ≤ N)

private theorem exhaustive {N : ℕ} (cap : N ≤ 11) {x : Q}
    (small : wt x ≤ N) : x ∈ choices N (code x) := by
  have h : wt x ≤ 11 := small.trans cap
  unfold wt at h
  let u : Q := ⟨x.a/2,x.b/2,x.c/2,x.d/2⟩
  have le : wt u ≤ 5 := by simp only [wt,u]; omega
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨u,delta_mem u le,?_⟩,decide_eq_true small⟩
  cases x
  simp only [digit,code,plus,times,u]
  congr <;> omega

def pick (s : List Q) (x : Q) (n : ℕ) := s[n]?.getD x

def bad (N : ℕ) (s : List Q) (x : Q) (n : ℕ) : Bool :=
  let y := pick s x (n%16)
  let u := pick s x (n/16%16)
  let z := pick s x (n/256%16)
  let a := n/4096%4096
  let b := n/16777216%4096
  let c := n/68719476736%4096
  let d := n/281474976710656%4096
  (0 < a) && (0 < b) && (decide (x ≠ y)) &&
    cheap N (plus (plus (times a x) (times b y)) (plus (times c u) (times d z)))

private theorem never_bad {N : ℕ} {U : Finset Q} (ok : Clean N U)
    {s : List Q} (prev : ∀ p ∈ s, p ∈ U) {x : Q} (now : x ∈ U) (n) :
    bad N s x n = false := by
  have get (i) : pick s x i ∈ U := by
    unfold pick
    by_cases h : i < s.length
    · simp [h,prev _ (List.getElem_mem h)]
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h),now]
  by_contra! h
  simp only [Bool.not_eq_false,bad,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,e⟩,w⟩ := h
  have forbid {a b : ℕ} (c d : ℕ) {y u z : Q} (pa : 0 < a) (pb : 0 < b)
      (ne : x ≠ y) (hy : y ∈ U) (hu : u ∈ U) (hz : z ∈ U) :
      ¬ cheap N (plus (plus (times a x) (times b y)) (plus (times c u) (times d z))) := by
    intro bad
    obtain ⟨r,pr,cr,eq⟩ := affordable bad
    obtain ⟨f,neg,add,mul,nn,pos⟩ := ok r pr cr
    have gain := congrArg f eq
    simp only [add,mul] at gain
    have pa' : (1:ℝ) ≤ a := by exact_mod_cast pa
    have pb' : (1:ℝ) ≤ b := by exact_mod_cast pb
    have t := mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (nn _ hu)
    have u := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (nn _ hz)
    have left : 0 < (a:ℝ)*f x+(b:ℝ)*f y := by
      linarith [mul_le_mul_of_nonneg_right pa' (nn _ now),
        mul_le_mul_of_nonneg_right pb' (nn _ hy),pos _ now _ hy ne]
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) neg).not_gt
      ((add_pos_of_pos_of_nonneg left (add_nonneg t u)).trans_eq gain)
  exact forbid _ _ a b e (get _) (get _) (get _) w

def remaining (N : ℕ) (s : List Q) (n : ℕ) : List Q → List Q
  | [] => []
  | x::xs =>
    let tail := remaining N s (n/1152921504606846976) xs
    if bad N s x n then tail else x::tail

private theorem retained {N : ℕ} {U : Finset Q} (ok : Clean N U)
    {s : List Q} (prev : ∀ p ∈ s, p ∈ U) {x : Q} (now : x ∈ U)
    (xs : List Q) (n : ℕ) (mem : x ∈ xs) :
    x ∈ remaining N s n xs := by
  induction xs generalizing n with
  | nil => simp at mem
  | cons y ys ih =>
    rw [remaining]
    rcases List.mem_cons.mp mem with rfl|tail
    · simp [never_bad ok prev now]
    have := ih (n/1152921504606846976) tail
    split <;> simp [this]

inductive Search where
  | endBranch
  | ask (p flags : ℕ) (present : Search)
  | both (hit tail : Search)

def run (N a b : ℕ) (s : List Q) (pending : Option (List Q)) : Search → Bool
  | .endBranch => match pending with
    | none => false
    | some xs => xs.isEmpty
  | .ask p bits present =>
    decide (pending = none) && (0 < p) && (p < 16) && decide (p ≠ a) && decide (p ≠ b) &&
    run N a b s (some (remaining N s bits (choices N p))) present
  | .both hit tail => match pending with
    | some (x::xs) => run N a b (x::s) none hit && run N a b s (some xs) tail
    | _ => false

def Attains (N a b : ℕ) : Prop :=
  ∃ U, Clean N U ∧ (∀ x ∈ U, wt x ≤ N) ∧
    ∀ p : ℕ, 0 < p → p < 16 → p ≠ a → p ≠ b → ∃ x ∈ U, code x = p

private theorem impossible {N a b : ℕ} {U : Finset Q} (ok : Clean N U)
    (cap : N ≤ 11) (valid : ∀ x ∈ U, wt x ≤ N)
    (allowed : ∀ p : ℕ, 0 < p → p < 16 → p ≠ a → p ≠ b → ∃ x ∈ U, code x = p)
    (z : Search) (s : List Q) (pending : Option (List Q))
    (prev : ∀ p ∈ s, p ∈ U)
    (live : ∀ xs, pending = some xs → ∃ x ∈ U, x ∈ xs) :
    run N a b s pending z ≠ true := by
  induction z generalizing s pending with
  | endBranch =>
    cases pending with
    | none => simp [run]
    | some xs =>
      obtain ⟨x,_,hx⟩ := live xs rfl
      cases xs <;> simp_all [run]
  | ask p flags present ih =>
    intro h
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨_,lo⟩,hi⟩,na⟩,nb⟩,branches⟩ := h
    obtain ⟨x,hx,rfl⟩ := allowed _ lo hi na nb
    refine ih _ _ prev ?_ branches
    intro xs eq
    cases eq
    exact ⟨x,hx,retained ok prev hx _ _ (exhaustive cap (valid _ hx))⟩
  | both hit tail ih1 ih2 =>
    intro h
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

theorem checked {N a b : ℕ} (cap : N ≤ 11)
    (z : Search) (h : run N a b [] none z) : ¬ Attains N a b := by
  rintro ⟨U,ok,valid,allowed⟩
  exact impossible ok cap valid allowed z [] none (by simp) (by simp) h

def roots8 : List (ℕ × ℕ) :=
  [(1,2),(1,3),(1,6),(1,7),(1,14),(1,15),(3,5),(3,7),(3,12),(3,13),(3,15),(7,11),(7,15)]

def roots9 : List (ℕ × ℕ) := [(1,1),(3,3),(7,7),(15,15)]

/-- Each triple stores a budget, followed by the two omission codes.
Equal codes represent a single omitted class. -/
def tasks (N : ℕ) (roots : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  roots.map fun t => (N,t)

/-- Require exactly one tree for each triple in order. A length mismatch
rejects the entire list, including when there are excess trees. -/
def accept : List (ℕ × ℕ × ℕ) → List Search → Bool
  | [], [] => true
  | (N,a,b)::rs, z::zs => run N a b [] none z && accept rs zs
  | _, _ => false

end Graviterra.Four


module
public import TetraStereo.Paths
public import TetraStereo.Reject
@[expose] public section
/-!
# Graviterra · Parallel coverage of consecutive paths
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
namespace Graviterra.Four.Bits
namespace Scan

def tail1 (x : B) := x.map (· >>> 1)
def after (x : V) : V := ⟨tail1 x.a,tail1 x.b,tail1 x.c,tail1 x.d⟩

theorem val_tail1 (x : B) (i : ℕ) : val (tail1 x) i = val x (i+1) := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    change val ((a >>> 1)::tail1 t) i = _
    simp only [val,ih,Nat.testBit_shiftRight,Nat.add_comm i 1]

theorem after_at (x : V) (i : ℕ) : point (after x) i = point x (i+1) := by
  simp only [after,point,val_tail1]

def tiny (m : ℕ) (x : B) := rm m (nz x.tail)
def eqB (m : ℕ) (x y : B) := rm m (diff x y)

theorem tiny_at {m i} (on : Nat.testBit m i = true) (x : B) :
    (tiny m x).testBit i = true ↔ val x i < 2 := by
  cases x with
  | nil => simp [tiny,val,rm_at,nz,on]
  | cons a x =>
    simp only [tiny,List.tail_cons,rm_at,nz_at,on,val]
    cases a.testBit i <;> simp
    omega

theorem eqB_at {m i} (on : Nat.testBit m i = true) (x y : B) :
    (eqB m x y).testBit i = true ↔ val x i = val y i := by
  simp [eqB,rm_at,diff_at,on]

def two (m : ℕ) : B := [0,m]
theorem two_at {m i} (on : Nat.testBit m i = true) : val (two m) i = 2 := by
  simp [two,val,on]

def high (m N : ℕ) (x : V) := lt (lit m 4 N) (add (weight x) (two m))

def first (m : ℕ) (x : V) := tiny m x.a &&& tiny m x.b &&& tiny m x.c &&& tiny m x.d
def last (m N : ℕ) (x : V) :=
  eqB m (tag x) [] ||| (high m N x &&& tiny m x.b &&& tiny m x.c &&& tiny m x.d)
def next (m N : ℕ) (x y : V) :=
  eqB m (tag x) (tag y) &&&
    ((eqB m x.a y.a &&& eqB m x.b y.b &&& eqB m x.c y.c &&& eqB m y.d (add x.d (two m))) |||
     (high m N x &&& tiny m y.d &&&
       ((eqB m x.a y.a &&& eqB m x.b y.b &&& eqB m y.c (add x.c (two m))) |||
        (tiny m x.d &&& tiny m y.c &&&
          ((eqB m x.a y.a &&& eqB m y.b (add x.b (two m))) |||
           (tiny m x.c &&& tiny m y.b &&& eqB m y.a (add x.a (two m))))))))
def legal (m N a b : ℕ) (x : V) :=
  rm m (lt (lit m 4 N) (weight x)) &&& diff (tag x) (lit m 4 a) &&& diff (tag x) (lit m 4 b)

variable {m N a b i : ℕ}

theorem first_at (on : m.testBit i = true) (x : V) :
    (first m x).testBit i = true ↔ First (point x i) := by
  simp only [first,Nat.testBit_and,Bool.and_eq_true,tiny_at on,First,and_assoc,point]

theorem high_at (on : m.testBit i = true) (cap : N < 16) (x : V) :
    (high m N x).testBit i = true ↔ N < wt (point x i) + 2 := by
  simp only [high,lt_at,exactLit _ _ _ on cap,val_add,weight_at,two_at on,decide_eq_true_eq]

theorem last_at (on : m.testBit i = true) (cap : N < 16) (x : V) :
    (last m N x).testBit i = true ↔ Last N (point x i) := by
  simp only [last,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,eqB_at on,
    tag_at,val,high_at on cap,tiny_at on,Last,and_assoc,point]

theorem next_at (on : m.testBit i = true) (cap : N < 16) (x y : V) :
    (next m N x y).testBit i = true ↔ Next N (point x i) (point y i) := by
  simp only [next,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
    eqB_at on,tag_at,high_at on cap,tiny_at on,val_add,two_at on,Next,and_assoc,point]

theorem legal_at (on : m.testBit i = true) (cap : N < 16) (ha : a < 16) (hb : b < 16)
    (x : V) : (legal m N a b x).testBit i = true ↔ InRange N a b (point x i) := by
  simp [legal,Nat.testBit_and,rm_at,on,lt_at,diff_at,tag_at,weight_at,
    exactLit _ _ _ on cap,exactLit _ _ _ on ha,exactLit _ _ _ on hb,InRange,and_assoc]

def row (xs : List V) (j : ℕ) := xs.map fun q => point q j
def every (m : ℕ) (f : V → ℕ) : List V → ℕ
  | [] => m
  | x::xs => f x &&& every m f xs

theorem every_at {f : V → ℕ} {P : Q → Prop} {xs : List V}
    (e : ∀ x, (f x).testBit i = true ↔ P (point x i))
    (h : (every m f xs).testBit i = true) : ∀ z ∈ row xs i, P z := by
  induction xs with
  | nil => simp [row]
  | cons x xs ih =>
    simp only [every,Nat.testBit_and,Bool.and_eq_true,e] at h
    exact List.forall_mem_cons.mpr ⟨h.1,ih h.2⟩

def adjacent (m N : ℕ) : List V → ℕ
  | [] => m
  | x::xs => rm (adjacent m N xs) (distinct x (after x)) |||
    (next m N x (after x) &&& every m (last m N) xs &&& (every m (first m) xs >>> 1))

theorem adjacent_at (on : m.testBit i = true) (on' : m.testBit (i+1) = true)
    (cap : N < 16) (xs : List V) (h : (adjacent m N xs).testBit i = true) :
    Adj N (row xs i) (row xs (i+1)) := by
  induction xs with
  | nil => exact trivial
  | cons x xs ih =>
    change Adj N (point x i :: row xs i) (point x (i+1) :: row xs (i+1))
    rw [Adj]
    simp only [adjacent,Nat.testBit_or,Bool.or_eq_true,rm_at,Bool.and_eq_true,
      Bool.not_eq_true',Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_comm 1 i] at h
    rcases h with ⟨u,v⟩|⟨⟨p,l⟩,f⟩
    · exact Or.inl ⟨(same_at v).trans (after_at x i),ih u⟩
    have p' := (next_at on cap x (after x)).mp p
    rw [after_at] at p'
    exact Or.inr ⟨p',every_at (last_at on cap) l,every_at (first_at on') f⟩

def mask (n : ℕ) : ℕ := (1 <<< n) - 1

theorem mask_at {n : ℕ} (h : i < n) : (mask n).testBit i = true := by
  simp [mask,Nat.shiftLeft_eq,h]

structure Frame where
  xs : List V
  x : V
  y : V
  z : V
  w : V
  t : V
  u : B
  v : B
  c : B
  d : B
  k : B

def accepted (N a b n : ℕ) (g : Frame) : Bool :=
  let m := mask (n+1)
  ((every m (legal m N a b) g.xs &&&
    reject N a b m g.xs g.x g.y g.z g.w g.t g.u g.v g.c g.d g.k &&& m) == m) &&
  ((adjacent m N g.xs &&& mask n) == mask n)

structure Law (N a b : ℕ) (f : List Q → ℕ → Q) : Prop where
  respond : Respond N a b f
  valid : ∀ xs, Hit f [] xs → ∃ U, Ready N a b U ∧ ∀ x ∈ xs, x ≠ zeroQ →
      x ∈ U ∧ ∀ k y, 1 < k → x ≠ times k y
  order : ∀ xs, Hit f [] xs → ∀ r, ((moved r (digit a) = digit a ∧ moved r (digit b) = digit b) ∨
        (moved r (digit a) = digit b ∧ moved r (digit b) = digit a)) → ∀ x ∈ xs,
        code (moved r x) = code x → (∀ y ∈ xs, y ≠ x → moved r y = y) → ¬ Lex x (moved r x)

structure Span (N a b : ℕ) (l r : List Q) : Prop where
  start : LegalRow N a b l
  stop : LegalRow N a b r
  skip : ∀ f, Law N a b f → (Hit f [] l ∨ Ahead f [] l) → Ahead f [] r

theorem Span.join {l r t : List Q} (p : Span N a b l r) (q : Span N a b r t) :
    Span N a b l t :=
  ⟨p.start,q.stop,fun f law h => q.skip f law (Or.inr (p.skip f law h))⟩

theorem Span.finish {l r : List Q} (p : Span N a b l r) (ha : a < 16) (hb : b < 16)
    (lo : ∀ z ∈ l, First z) (hi : ∀ z ∈ r, Last N z) : ¬ Attains N a b := by
  intro h
  obtain ⟨f,z,ans,v,o⟩ := select_path h ha hb
  have law : Respond N a b f := by
    intro s x hx
    by_cases e : code x = 0
    · unfold Target
      rw [e,z]
      simp [code,wt,zeroQ]
    obtain ⟨c,w⟩ := ans s (code x) (by omega) (by unfold code; omega) hx.2.1 hx.2.2
    exact ⟨c.symm,w,fun eq => (e eq).elim⟩
  exact terminal law [] r p.stop hi (p.skip f ⟨law,v,o⟩ (initial law [] l p.start lo))

theorem chunk (ha : a < 16) (hb : b < 16) (cap : N ≤ 11) (g : Frame) (n : ℕ)
    (h : accepted N a b n g = true) : Span N a b (row g.xs 0) (row g.xs n) := by
  let m := mask (n+1)
  have size : N < 16 := by omega
  have on : ∀ j, j ≤ n → m.testBit j = true := fun j hj => mask_at (by omega)
  simp only [accepted,Bool.and_eq_true,beq_iff_eq] at h
  have allok (j : ℕ) (hj : j ≤ n) :
      (every m (legal m N a b) g.xs).testBit j = true ∧
      (reject N a b m g.xs g.x g.y g.z g.w g.t g.u g.v g.c g.d g.k).testBit j = true := by
    have t := congrArg (fun k : ℕ => k.testBit j) h.1
    simp only [Nat.testBit_and,show (mask (n+1)).testBit j = true from on j hj,
      Bool.and_true,Bool.and_eq_true] at t
    exact t
  have safe (j : ℕ) (hj : j ≤ n) : LegalRow N a b (row g.xs j) :=
    every_at (legal_at (on j hj) size ha hb) (allok j hj).1
  refine ⟨safe 0 (Nat.zero_le _),safe n le_rfl,?_⟩
  intro f law beginAt
  have nr (j : ℕ) (hj : j ≤ n) : ¬ Hit f [] (row g.xs j) :=
    reject_at ha hb cap (on j hj) law.valid law.order (allok j hj).2
  suffices ∀ j, j ≤ n → Ahead f [] (row g.xs j) from this n le_rfl
  intro j hj
  induction j with
  | zero => exact beginAt.resolve_left (nr _ hj)
  | succ j ih =>
    have dj : j < n := hj
    have t := congrArg (fun k : ℕ => k.testBit j) h.2
    simp only [Nat.testBit_and,mask_at dj,Bool.and_true] at t
    have adj := adjacent_at (on j dj.le) (on _ hj) size g.xs t
    exact (advance law.respond [] _ _ (safe j dj.le) (safe _ hj) adj (ih dj.le)).resolve_left (nr _ hj)

def readV (s : B) : V :=
  ⟨s.take 4, (s.drop 4).take 4, (s.drop 8).take 4, (s.drop 12).take 4⟩
def readRows : ℕ → B → List V
  | 0, _ => []
  | n+1, s => readV s :: readRows n (s.drop 16)

def decode (s : B) : Frame :=
  let e := s.drop 224
  let h := e.drop 80
  ⟨readRows 14 s,readV e,readV (e.drop 16),readV (e.drop 32),readV (e.drop 48),
    readV (e.drop 64),h.take 12,(h.drop 12).take 12,(h.drop 24).take 12,
    (h.drop 36).take 12,(h.drop 48).take 12⟩

theorem packed (N a b n : ℕ) (s : B) (l r : List Q)
    (h : (decide (a < 16 ∧ b < 16 ∧ N ≤ 11) && accepted N a b n (decode s) &&
      decide (row (decode s).xs 0 = l) && decide (row (decode s).xs n = r)) = true) :
    Span N a b l r := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hb,cap⟩,ok⟩,rfl⟩,rfl⟩ := h
  exact chunk ha hb cap _ _ ok

#print axioms packed
#print axioms Span.finish

end Scan
end Graviterra.Four.Bits

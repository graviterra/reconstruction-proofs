module
public import TetraStereo.Obstruction

@[expose] public section
/-!
# Graviterra · Parallel evaluation of unsigned integer certificates
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Each natural number stores one bit from many independent inputs. Bit planes
are listed from least to most significant. Omitted high planes are zero.
All numerical identities are proved pointwise, for every bit position.
-/
namespace Graviterra.Four.Bits

abbrev B := List ℕ

def val : B → ℕ → ℕ
  | [], _ => 0
  | x::xs, i => (x.testBit i).toNat + 2 * val xs i

structure V where
  a : B
  b : B
  c : B
  d : B

def point (x : V) (i : ℕ) : Q :=
  ⟨val x.a i, val x.b i, val x.c i, val x.d i⟩

def rm (x y : ℕ) := x ^^^ (x &&& y)

theorem rm_at (x y i : ℕ) : (rm x y).testBit i = (x.testBit i && !y.testBit i) := by
  simp only [rm, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

def nz : B → ℕ
  | [] => 0
  | x::xs => x ||| nz xs

theorem nz_at (x : B) (i : ℕ) : (nz x).testBit i = decide (0 < val x i) := by
  induction x with
  | nil => simp [nz,val]
  | cons a x ih =>
    rw [Bool.eq_iff_iff,decide_eq_true_eq]; simp only [nz, val, Nat.testBit_or, ih,Bool.or_eq_true,decide_eq_true_eq]
    cases a.testBit i <;> simp

def diff : B → B → ℕ
  | [], y => nz y
  | x, [] => nz x
  | x::xs, y::ys => (x ^^^ y) ||| diff xs ys

theorem diff_at (x y : B) (i : ℕ) :
    (diff x y).testBit i = decide (val x i ≠ val y i) := by
  induction x generalizing y with
  | nil => rw [Bool.eq_iff_iff,decide_eq_true_eq]; simp only [diff,nz_at,decide_eq_true_eq,val];omega
  | cons a x ih =>
    cases y with
    | nil =>
      change (nz (a::x)).testBit i = _
      rw [nz_at,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]; change 0 < val (a::x) i ↔ val (a::x) i ≠ 0;omega
    | cons b y =>
      rw [Bool.eq_iff_iff,decide_eq_true_eq]; simp only [diff, Nat.testBit_or, Nat.testBit_xor, ih,val,Bool.or_eq_true,decide_eq_true_eq]
      cases a.testBit i <;> cases b.testBit i <;> simp <;> omega

def gate (m : ℕ) (x : B) := x.map fun a => a &&& m

theorem val_gate (m : ℕ) (x : B) (i : ℕ) :
    val (gate m x) i = if m.testBit i then val x i else 0 := by
  induction x with
  | nil => simp [gate,val]
  | cons a x ih =>
    change val ((a &&& m)::gate m x) i = _
    simp only [val,Nat.testBit_and,ih]
    cases m.testBit i <;> simp

def mux (m : ℕ) : B → B → B
  | [], y => y.map fun b => rm b m
  | x, [] => gate m x
  | x::xs, y::ys => (y ^^^ ((x ^^^ y) &&& m))::mux m xs ys

theorem val_mux (m : ℕ) (x y : B) (i : ℕ) :
    val (mux m x y) i = if m.testBit i then val x i else val y i := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil => simp [mux,val]
    | cons b y ih =>
      change val (rm b m::mux m [] y) i = _
      simp only [val,rm_at,ih]
      cases m.testBit i <;> simp
  | cons a x ih =>
    cases y with
    | nil => exact val_gate m (a::x) i
    | cons b y =>
      simp only [mux,val,Nat.testBit_xor,Nat.testBit_and,ih]
      cases m.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

def inc : B → ℕ → B
  | [], k => [k]
  | a::x, k => (a ^^^ k)::inc x (a &&& k)

theorem val_inc (x : B) (k i : ℕ) :
    val (inc x k) i = val x i + (k.testBit i).toNat := by
  induction x generalizing k with
  | nil => simp [inc,val]
  | cons a x ih =>
    simp only [inc,val,ih,Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases k.testBit i <;> simp <;> omega

def adc : B → B → ℕ → B
  | [], y,k => inc y k
  | x, [],k => inc x k
  | a::x,b::y,k =>
      let t := a ^^^ b
      (t ^^^ k)::adc x y ((a &&& b) ||| (t &&& k))

theorem val_adc (x y : B) (k i : ℕ) :
    val (adc x y k) i = val x i + val y i + (k.testBit i).toNat := by
  induction x generalizing y k with
  | nil => simp [adc,val,val_inc]
  | cons a x ih =>
    cases y with
    | nil => change val (inc (a::x) k) i = _; rw [val_inc];simp [val]
    | cons b y =>
      simp only [adc,val,ih,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor]
      cases a.testBit i <;> cases b.testBit i <;> cases k.testBit i <;> simp <;> omega

def add (x y : B) := adc x y 0

theorem val_add (x y : B) (i : ℕ) : val (add x y) i = val x i + val y i := by
  simp [add,val_adc]

def borrow : B → B → ℕ → ℕ
  | [], y,k => nz y ||| k
  | x, [],k => rm k (nz x)
  | a::x,b::y,k => borrow x y (rm b a ||| rm k (a ^^^ b))

theorem borrow_at (x y : B) (k i : ℕ) :
    (borrow x y k).testBit i = decide (val x i < val y i + (k.testBit i).toNat) := by
  induction x generalizing y k with
  | nil =>
    simp only [borrow,val,Nat.testBit_or,nz_at]
    cases k.testBit i <;> simp
  | cons a x ih =>
    cases y with
    | nil =>
      change (rm k (nz (a::x))).testBit i = _
      rw [Bool.eq_iff_iff,decide_eq_true_eq]; simp only [rm_at,nz_at,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
      cases k.testBit i <;> simp [val]
    | cons b y =>
      rw [Bool.eq_iff_iff,decide_eq_true_eq]; simp only [borrow,ih,val,Nat.testBit_or,rm_at,Nat.testBit_xor,decide_eq_true_eq]
      cases a.testBit i <;> cases b.testBit i <;> cases k.testBit i <;> simp <;> omega

def lt (x y : B) := borrow x y 0

theorem lt_at (x y : B) (i : ℕ) : (lt x y).testBit i = decide (val x i < val y i) := by
  simp [lt,borrow_at]

def mul (a : B) : B → B
  | [] => []
  | b::y => add (gate b a) (0::mul a y)

theorem val_mul (x y : B) (i : ℕ) : val (mul x y) i = val x i * val y i := by
  induction y with
  | nil => simp [mul,val]
  | cons b y ih =>
    simp only [mul,val_add,val_gate,val,ih,Nat.zero_testBit]
    cases b.testBit i <;> simp <;> ring

end Graviterra.Four.Bits


module
public import TetraStereo.Census
@[expose] public section
/-! Graviterra · The fourth shift is an interval even after imposing the price test. -/
namespace Graviterra.Sieve

private theorem first (B x p l : ℕ) (hp : 0 < p) :
    (B + p - x) / p ≤ l ↔ B < x + l*p := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
  omega

private theorem hits (s : Root) (hp : 0 < s.p) (h : wt s.a % s.p ≠ 0)
    (a b c l : ℕ) :
    price s ⟨a,b,c,s.u.d + l*s.p⟩ = true ↔ cutoff s a b c ≤ l := by
  unfold price
  rw [Bool.and_eq_true, bne_iff_ne, and_iff_right h, decide_eq_true_eq]
  unfold cutoff
  dsimp only [wt]
  rw [max_le_iff,first _ _ _ _ hp,first _ _ _ _ (by omega : 0 < 2*s.p)]
  rw [show l*(2*s.p) = 2*(l*s.p) by rw [Nat.mul_left_comm]]
  omega

private theorem tail_length (f : ℕ → V) (r : V → Bool) (cut : ℕ)
    (test : ∀ l, r (f l) = true ↔ cut ≤ l) (lo n : ℕ) :
    (((List.range' lo n).map f).filter r).length = lo+n-max lo cut := by
  induction n generalizing lo with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.filter_cons]
    split
    · rename_i h
      rw [List.length_cons,ih]
      have := (test lo).mp h
      omega
    · rename_i h
      rw [ih]
      have := mt (test lo).mpr h
      omega

def column (s : Root) (i j k : ℕ) : List V :=
  (steps s.a.c s.a.d k (s.n-i-j-k)).map fun l =>
    V.mk (s.u.a+i*s.p) (s.u.b+j*s.p) (s.u.c+k*s.p) (s.u.d+l*s.p)

private theorem column_count (s : Root) (hp : 0 < s.p) (b : Bool) (i j k : ℕ) :
    count s b (column s i j k) = tailCount s b i j k := by
  cases b
  · simp [count,column,steps,tailCount]
  by_cases h : wt s.a % s.p = 0
  · simp [count,price,tailCount,h]
  simp only [count,tailCount,ite_true,beq_eq_false_iff_ne.mpr h, Bool.false_eq_true,ite_false]
  unfold column steps
  rw [tail_length _ _ _ (hits s hp h _ _ _)]
  omega

private theorem append_count (s : Root) (b : Bool) (l r : List V) :
    count s b (l ++ r) = count s b l + count s b r := by
  cases b <;> simp [count]

private theorem flatten (s : Root) (b : Bool) (l : List ℕ)
    (f : ℕ → List V) (g : ℕ → ℕ) (h : ∀ x, count s b (f x) = g x) :
    count s b (l.flatMap f) = collect l g := by
  induction l with
  | nil => simp [count,collect]
  | cons a l ih =>
    rw [List.flatMap_cons,append_count,ih,h a]
    rfl

/-- Evaluating an interval length at each triple agrees with the literal
nested enumeration, for both total and price-rejected counts. -/
theorem interval_count (s : Root) (hp : 0 < s.p) (b : Bool) :
    count s b (rows s) = fast s b := by
  unfold rows fast
  apply flatten
  intro i
  unfold layer
  apply flatten
  intro j
  apply flatten
  exact column_count s hp b i j

#print axioms interval_count
end Graviterra.Sieve

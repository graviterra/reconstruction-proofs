module
public import TetraStereo.Layer
public import TetraStereo.Select
public import TetraStereo.Combo
public import TetraStereo.Swap

/-!
# Graviterra · Simultaneous rejection of infeasible paths
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A lane may contain a nonprimitive point, a forbidden mixed combination,
or a lexicographic improvement by a stabilizing permutation. Membership,
positivity, cost and the selected parity classes are checked in the lane.
-/

@[expose] public section
namespace Graviterra.Four.Bits

def tag (x : V) : B := [x.a.headD 0,x.b.headD 0,x.c.headD 0,x.d.headD 0]

theorem tag_at (x : V) (i : ℕ) : val (tag x) i = code (point x i) := by
  have h (s : B) : ((s.headD 0).testBit i).toNat = val s i % 2 := by
    simpa [val,SwapProof.bit] using SwapProof.digit_at s i
  simp only [tag,val,h,point,code]
  omega

private theorem literal (m t i n : ℕ) (on : m.testBit i = true) (small : t < 2^n) :
    val (lit m n t) i = t := by
  induction n generalizing t with
  | zero =>
    have t0 : t = 0 := by simpa using small
    simp [lit,val,t0]
  | succ n ih =>
    rw [pow_succ] at small
    rw [lit,val,ih _ (by omega)]
    split <;> simp [on] <;> omega

theorem exactLit (m t i : ℕ) (on : m.testBit i = true) (small : t < 16) :
    val (lit m 4 t) i = t := literal m t i 4 on small

def present (mask : ℕ) (x : V) : List V → ℕ
  | [] => 0
  | y::ys => rm mask (distinct x y) ||| present mask x ys

theorem present_at {m i : ℕ} {x : V} {xs : List V}
    (h : (present m x xs).testBit i = true) : point x i ∈ xs.map (fun q => point q i) := by
  induction xs with
  | nil => simp [present] at h
  | cons y ys ih =>
    simp only [present,Nat.testBit_or,Bool.or_eq_true,rm_at,Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rw [List.map_cons,List.mem_cons]
    exact h.imp (fun p => same_at p.2) ih

def member (mask : ℕ) (x : V) (xs : List V) :=
  present mask x xs &&& nz (weight x)

theorem member_at {m i : ℕ} {x : V} {xs : List V}
    (h : (member m x xs).testBit i = true) :
    point x i ∈ xs.map (fun q => point q i) ∧ point x i ≠ zeroQ := by
  simp only [member,Nat.testBit_and,Bool.and_eq_true,nz_at,weight_at,decide_eq_true_eq] at h
  exact ⟨present_at h.1,fun e => (Nat.ne_of_gt h.2) (by rw [e]; rfl)⟩

def price (N a b mask : ℕ) (t : V) :=
  rm mask (lt (lit mask 4 N) (weight t)) |||
    (diff (tag t) (lit mask 4 a) &&& diff (tag t) (lit mask 4 b))

theorem price_at {N a b mask i : ℕ} {t : V} (ha : a < 16) (hb : b < 16)
    (hN : N ≤ 11) (on : mask.testBit i = true)
    (h : (price N a b mask t).testBit i = true) (bound : wt (point t i) ≤ N+1) :
    wt (point t i) ≤ N ∨
    (wt (point t i) = N+1 ∧ code (point t i) ≠ a ∧ code (point t i) ≠ b) := by
  simp only [price,Nat.testBit_or,Nat.testBit_and,rm_at,Bool.and_eq_true,
    Bool.not_eq_true',Bool.or_eq_true,lt_at,weight_at,diff_at,tag_at,
    exactLit _ _ _ on ha,exactLit _ _ _ on hb,exactLit _ N _ on (by omega),
    decide_eq_false_iff_not,decide_eq_true_eq] at h
  omega

def reject (N a b mask : ℕ) (xs : List V) (x y z w t : V) (u v c d k : B) : ℕ :=
  (present mask x xs &&& multiple x t k) |||
  ((member mask x xs &&& member mask y xs &&& member mask z xs &&& member mask w xs) &&&
    (good (N+1) x y z w t u v c d k &&& price N a b mask t)) |||
  symmOK mask a b xs (u.take 6)

theorem reject_at {N a b mask i : ℕ} {xs : List V} {x y z w t : V} {u v c d k : B}
    {f : List Q → ℕ → Q} (ha : a < 16) (hb : b < 16) (hN : N ≤ 11) (on : mask.testBit i = true)
    (valid : ∀ xs, Hit f [] xs → ∃ U, Ready N a b U ∧ ∀ x ∈ xs, x ≠ zeroQ →
      x ∈ U ∧ ∀ k y, 1 < k → x ≠ times k y)
    (order : ∀ xs, Hit f [] xs → ∀ r, ((moved r (digit a) = digit a ∧ moved r (digit b) = digit b) ∨
        (moved r (digit a) = digit b ∧ moved r (digit b) = digit a)) → ∀ x ∈ xs,
        code (moved r x) = code x → (∀ y ∈ xs, y ≠ x → moved r y = y) → ¬ Lex x (moved r x))
    (h : (reject N a b mask xs x y z w t u v c d k).testBit i = true) :
    ¬ Hit f [] (xs.map fun q => point q i) := by
  intro hit
  obtain ⟨U,⟨ok,cap,live⟩,allSeen⟩ := valid _ hit
  have inU {p : V} (hp : (member mask p xs).testBit i = true) : point p i ∈ U :=
    (allSeen _ (member_at hp).1 (member_at hp).2).1
  simp only [reject,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
  rcases h with (⟨hx,mult⟩|⟨⟨⟨⟨hx,hy⟩,hz⟩,hw⟩,mix,cheap⟩)|sym
  · obtain ⟨eq,big,pos⟩ := multiple_at mult
    have nzx : point x i ≠ zeroQ := by
      intro h
      rw [h] at pos
      exact (Nat.lt_irrefl 0) pos
    exact (allSeen _ (present_at hx) nzx).2 _ _ big eq
  · obtain ⟨pu,pv,ne,pos,bound,eq⟩ := good_at mix
    exact no_extra ok cap live (inU hx) (inU hy) (inU hz) (inU hw) ne pu pv pos
      (price_at ha hb hN on cheap bound) eq
  obtain ⟨r,ab,p,hp,e,fix,large⟩ := symmOK_at on ha hb sym
  exact order _ hit r ab p hp e fix large

#print axioms reject_at
end Graviterra.Four.Bits


module
public import TetraStereo.Combo
public import TetraStereo.Perm
public import TetraStereo.Select

@[expose] public section
/-!
# Graviterra · Parallel certificates for coordinate symmetry
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Six masks activate adjacent coordinate swaps at offsets 0,1,2,0,1,0,
applied in that order. At each lane the permutation must preserve the
omissions as a pair, fix the other contacts and improve one contact
without changing its parity. Zero padding is harmless.
-/
namespace Graviterra.Four.Bits

namespace SwapProof

def step (j m : ℕ) (x : V) : V :=
  if j = 0 then ⟨mux m x.b x.a,mux m x.a x.b,x.c,x.d⟩ else
  if j = 1 then ⟨x.a,mux m x.c x.b,mux m x.b x.c,x.d⟩ else
  ⟨x.a,x.b,mux m x.d x.c,mux m x.c x.d⟩

theorem step_at (j m i : ℕ) (x : V) :
    point (step j m x) i = if m.testBit i then flip j (point x i) else point x i := by
  unfold step
  split_ifs <;> simp_all [point,flip,val_mux]

def moves : List ℕ → B → V → V
  | j::js,m::ms,x => moves js ms (step j m x)
  | _,_,x => x

def route (i : ℕ) : List ℕ → B → List ℕ
  | j::js,m::ms => route i js ms ++ (if m.testBit i then [j] else [])
  | _,_ => []

theorem moves_at (s : List ℕ) (ms : B) (x : V) (i : ℕ) :
    point (moves s ms x) i = moved (route i s ms) (point x i) := by
  induction s generalizing ms x with
  | nil => simp [route,moves,moved]
  | cons j s ih =>
    cases ms with
    | nil => simp [route,moves,moved]
    | cons m ms =>
      rw [moves,route,ih,step_at]
      unfold moved
      cases m.testBit i <;> simp

def steps : List ℕ := [0,1,2,0,1,0]

def rank (x y : B) (rest : ℕ) := lt x y ||| rm rest (diff x y)

def lexCase (x y : V) :=
  rank x.a y.a (rank x.b y.b (rank x.c y.c (lt x.d y.d)))

theorem rank_at (x y : B) (rest i : ℕ) :
    (rank x y rest).testBit i = true ↔
    val x i < val y i ∨ val x i = val y i ∧ rest.testBit i = true := by
  simp only [rank,Nat.testBit_or,Bool.or_eq_true,lt_at,rm_at,
    Bool.and_eq_true,Bool.not_eq_true',diff_at,decide_eq_true_eq,
    decide_eq_false_iff_not,not_ne_iff]
  tauto

theorem lexCase_at (x y : V) (i : ℕ) :
    (lexCase x y).testBit i = true ↔ Lex (point x i) (point y i) := by
  simp only [lexCase,rank_at,lt_at,decide_eq_true_eq,Lex,point]

def bit (x : B) := x.headD 0
def parityBits (x : V) : V := ⟨[bit x.a],[bit x.b],[bit x.c],[bit x.d]⟩

theorem digit_at (x : B) (i : ℕ) : val [bit x] i = val x i % 2 := by
  cases x with
  | nil => simp [bit,val]
  | cons a x =>
    simp only [bit,List.headD_cons,val]
    cases a.testBit i <;> simp

theorem parityBits_at (x : V) (i : ℕ) :
    code (point (parityBits x) i) = code (point x i) := by
  simp [parityBits,point,code,digit_at]

def verdict (mask : ℕ) (s : B) : List V → ℕ × ℕ
  | [] => (mask,0)
  | x::xs =>
    let y := moves steps s x
    let d := distinct x y
    let z := verdict mask s xs
    (rm z.1 d, rm z.2 d |||
      (z.1 &&& rm (lexCase x y) (distinct (parityBits x) (parityBits y))))

theorem fixed {mask i : ℕ} {s : B} {xs : List V}
    (h : (verdict mask s xs).1.testBit i = true) :
    ∀ y ∈ xs.map (fun x => point x i), moved (route i steps s) y = y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [verdict, rm_at,Bool.and_eq_true,Bool.not_eq_true'] at h
    intro y hy
    rw [List.map_cons,List.mem_cons] at hy
    rcases hy with rfl|mem
    · rw [← moves_at]
      exact (same_at h.2).symm
    exact ih h.1 _ mem

theorem improved {mask i : ℕ} {s : B} {xs : List V}
    (h : (verdict mask s xs).2.testBit i = true) :
    let row := xs.map (fun x => point x i)
    let r := route i steps s
    ∃ x ∈ row, code (moved r x) = code x ∧
      (∀ y ∈ row, y ≠ x → moved r y = y) ∧ Lex x (moved r x) := by
  induction xs with
  | nil => simp [verdict] at h
  | cons x xs ih =>
    simp only [verdict,Nat.testBit_or,Bool.or_eq_true,rm_at,Bool.and_eq_true,
      Bool.not_eq_true',Nat.testBit_and] at h
    simp only [List.map_cons,List.mem_cons]
    rcases h with ⟨old,e⟩|⟨same,larger,e⟩
    · obtain ⟨z,mem,k,unch,up⟩ := ih old
      refine ⟨z,Or.inr mem,k,?_,up⟩
      intro y hy ne
      rcases hy with rfl | mem
      · rw [← moves_at];exact (same_at e).symm
      exact unch _ mem ne
    refine ⟨point x i,Or.inl rfl,?_,?_,?_⟩
    · rw [←moves_at,←parityBits_at,←same_at e,parityBits_at]
    · intro y hy ne
      exact fixed same _ (hy.resolve_left ne)
    rw [←moves_at]
    exact (lexCase_at _ _ i).mp larger

def indicator (mask x : ℕ) := [if x%2 = 1 then mask else 0]

def rep (mask a : ℕ) : V :=
  ⟨indicator mask a, indicator mask (a/2), indicator mask (a/4), indicator mask (a/8)⟩

theorem indicator_at {m i : ℕ} (on : m.testBit i = true) (a : ℕ) :
    val (indicator m a) i = a % 2 := by
  unfold indicator
  split <;> simp [val,on] <;> omega

theorem rep_at {m i : ℕ} (on : m.testBit i = true) {a : ℕ} (_small : a < 16) :
    point (rep m a) i = digit a := by
  simp only [rep,point,indicator_at on,digit]

def pair (mask : ℕ) (a b c d : V) : ℕ :=
  rm mask (distinct a c ||| distinct b d)

theorem pair_at {mask i : ℕ} {a b c d : V} (h : (pair mask a b c d).testBit i = true) :
    point a i = point c i ∧ point b i = point d i := by
  simp only [pair,rm_at,Bool.and_eq_true,Bool.not_eq_true',
    Nat.testBit_or,Bool.or_eq_false_iff] at h
  exact ⟨same_at h.2.1,same_at h.2.2⟩

end SwapProof
open SwapProof

def symmOK (mask a b : ℕ) (xs : List V) (swaps : B) : ℕ :=
  let u := rep mask a
  let v := rep mask b
  let x := moves steps swaps u
  let y := moves steps swaps v
  (pair mask x y u v ||| pair mask x y v u) &&& (verdict mask swaps xs).2

theorem symmOK_at {mask a b i : ℕ} {xs : List V} {swaps : B}
    (on : mask.testBit i = true) (ha : a < 16) (hb : b < 16)
    (h : (symmOK mask a b xs swaps).testBit i = true) :
    let row := xs.map (fun x => point x i)
    ∃ r, ((moved r (digit a) = digit a ∧ moved r (digit b) = digit b) ∨
          (moved r (digit a) = digit b ∧ moved r (digit b) = digit a)) ∧
      ∃ x ∈ row, code (moved r x) = code x ∧
        (∀ y ∈ row, y ≠ x → moved r y = y) ∧ Lex x (moved r x) := by
  simp only [symmOK,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at h
  refine ⟨route i steps swaps,?_,improved h.2⟩
  rcases h.1 with ok|ok
  · left
    simpa only [moves_at,rep_at on ha,rep_at on hb] using pair_at ok
  right
  simpa only [moves_at,rep_at on ha,rep_at on hb] using pair_at ok

#print axioms symmOK_at
end Graviterra.Four.Bits


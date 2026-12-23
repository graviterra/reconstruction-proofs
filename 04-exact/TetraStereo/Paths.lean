module
public import TetraStereo.Select
public import TetraStereo.Combo

@[expose] public section
/-!
# Graviterra · Exhaustion by consecutive paths
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
namespace Graviterra.Four.Bits


def Target (N : ℕ) (x t : Q) : Prop :=
  code x = code t ∧ wt t ≤ N ∧ (code x = 0 → t = zeroQ)

def First (x : Q) := x.a < 2 ∧ x.b < 2 ∧ x.c < 2 ∧ x.d < 2

def Last (N : ℕ) (x : Q) :=
  code x = 0 ∨ (N < wt x + 2 ∧ x.b < 2 ∧ x.c < 2 ∧ x.d < 2)

def Next (N : ℕ) (x y : Q) :=
  code x = code y ∧
    ((x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ y.d = x.d+2) ∨
     (N < wt x+2 ∧ y.d < 2 ∧
       ((x.a = y.a ∧ x.b = y.b ∧ y.c = x.c+2) ∨
        (x.d < 2 ∧ y.c < 2 ∧
          ((x.a = y.a ∧ y.b = x.b+2) ∨ (x.c < 2 ∧ y.b < 2 ∧ y.a = x.a+2))))))

private theorem par {x t : Q} (h : code x = code t) :
    x.a%2 = t.a%2 ∧ x.b%2 = t.b%2 ∧ x.c%2 = t.c%2 ∧ x.d%2 = t.d%2 := by
  unfold code at h
  omega

private theorem begin_le {N : ℕ} {x t : Q} (h : Target N x t) (small : First x) :
    ¬ Lex t x := by
  obtain ⟨a,b,c,d⟩ := par h.1
  unfold First at small
  unfold Lex
  omega

private theorem end_ge {N : ℕ} {x t : Q} (h : Target N x t) (big : Last N x) :
    ¬ Lex x t := by
  rcases big with z | ⟨n,b,c,d⟩
  · rw [h.2.2 z]
    simp [Lex,zeroQ]
  obtain ⟨a',b',c',d'⟩ := par h.1
  have u := h.2.1
  unfold wt at n u
  unfold Lex
  omega

private theorem step_le {N : ℕ} {x y t : Q} (h : Target N x t) (s : Next N x y)
    (big : Lex x t) : ¬ Lex t y := by
  obtain ⟨a,b,c,d⟩ := par h.1
  have u := h.2.1
  obtain ⟨e,br⟩ := s
  obtain ⟨a',b',c',d'⟩ := par e
  unfold wt at br u
  unfold Lex at big ⊢
  rcases br with ⟨r,s,v,w⟩|⟨n,l,⟨r,s,v⟩|⟨p,q,⟨r,s⟩|⟨v,w,r⟩⟩⟩ <;> omega

private theorem dich {x t : Q} (h : ¬ Lex t x) : x = t ∨ Lex x t := by
  by_cases eq : x = t
  · exact Or.inl eq
  right
  cases x
  cases t
  simp only [Lex,Q.mk.injEq] at *
  omega

def InRange (N a b : ℕ) (x : Q) :=
  wt x ≤ N ∧ code x ≠ a ∧ code x ≠ b

def Respond (N a b : ℕ) (f : List Q → ℕ → Q) :=
  ∀ s x, InRange N a b x → Target N x (f s (code x))

def Ahead (f : List Q → ℕ → Q) (s : List Q) : List Q → Prop
  | [] => False
  | x::xs => Lex x (f s (code x)) ∨
    (x = f s (code x) ∧ Ahead f (x::s) xs)

def Adj (N : ℕ) : List Q → List Q → Prop
  | [], [] => True
  | x::xs, y::ys => (x = y ∧ Adj N xs ys) ∨
    (Next N x y ∧ (∀ z ∈ xs, Last N z) ∧ (∀ z ∈ ys, First z))
  | _, _ => False

variable {N a b : ℕ} {f : List Q → ℕ → Q}
def LegalRow (N a b : ℕ) (xs : List Q) := ∀ x ∈ xs, InRange N a b x

theorem initial (law : Respond N a b f) (s xs)
    (range : LegalRow N a b xs) (lo : ∀ z ∈ xs, First z) :
    Hit f s xs ∨ Ahead f s xs := by
  induction xs generalizing s with
  | nil => exact Or.inl trivial
  | cons x xs ih =>
    have r := range x (by simp)
    have h := law s x r
    rw [Ahead,Hit]
    rcases dich (begin_le h (lo x (by simp))) with eq|gt
    · rcases ih (x::s) (fun z hz => range z (by simp [hz])) (fun z hz => lo z (by simp [hz])) with w|w
      · exact Or.inl ⟨eq.symm,w⟩
      exact Or.inr (Or.inr ⟨eq,w⟩)
    exact Or.inr (Or.inl gt)

theorem terminal (law : Respond N a b f) (s xs)
    (range : LegalRow N a b xs) (last : ∀ z ∈ xs, Last N z) :
    ¬ Ahead f s xs := by
  induction xs generalizing s with
  | nil => exact id
  | cons x xs ih =>
    rw [Ahead]
    rintro (lt|⟨_,gt⟩)
    · exact (end_ge (law s x (range _ (by simp))) (last _ (by simp))) lt
    exact ih (x::s) (fun z hz => range _ (by simp [hz])) (fun z hz => last _ (by simp [hz])) gt

theorem advance (law : Respond N a b f) (s xs ys)
    (rx : LegalRow N a b xs) (ry : LegalRow N a b ys) (pair : Adj N xs ys)
    (gt : Ahead f s xs) : Hit f s ys ∨ Ahead f s ys := by
  induction xs generalizing s ys with
  | nil => exact False.elim gt
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim pair
    | cons y ys =>
      have rx' : LegalRow N a b xs := fun z h => rx z (by simp [h])
      have ry' : LegalRow N a b ys := fun z h => ry z (by simp [h])
      rw [Ahead] at gt
      rw [Hit,Ahead]
      rw [Adj] at pair
      rcases pair with ⟨e,h⟩|⟨n,l,p⟩
      · subst y
        rcases gt with u|⟨e,u⟩
        · exact Or.inr (Or.inl u)
        rcases ih (x::s) ys rx' ry' h u with w|w
        · exact Or.inl ⟨e.symm,w⟩
        exact Or.inr (Or.inr ⟨e,w⟩)
      · have u := gt.resolve_right (fun h => terminal law (x::s) xs rx' l h.2)
        have t := ry y (by simp)
        have step := step_le (law s x (rx x (by simp))) n u
        rw [n.1] at step
        rcases dich step with eq|v
        · rcases initial law (y::s) ys ry' p with w|w
          · exact Or.inl ⟨eq.symm,w⟩
          exact Or.inr (Or.inr ⟨eq,w⟩)
        exact Or.inr (Or.inl v)

end Graviterra.Four.Bits

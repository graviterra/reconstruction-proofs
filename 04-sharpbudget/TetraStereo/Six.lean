module
public import TetraStereo.Sharp
public import TetraStereo.Clique
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Graviterra · Two explicit six-profile lists with optimal ratio two
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Double
open Finset Replication.FiniteBudget Graviterra.Capacity Graviterra.Budgets

abbrev Ix := (Bool × Bool) ⊕ Bool
abbrev Pt := Fin 4 → ℕ
abbrev Row := Fin 4 → ℝ

def sgn (i : Bool) : ℤ := if i then 1 else -1
def side (d : Bool) (x y : ℤ) : ℤ := if d then x-y else x+y
def other (d i : Bool) : ℤ := if d then -sgn i else sgn i

def grow (a b r : ℤ) : Row :=
  ![((a+r : ℤ) : ℝ),((b+r : ℤ) : ℝ),((-a-b+r : ℤ) : ℝ),(r : ℝ)]

def profiles (n : ℕ) (d : Bool) : Ix → Row
  | .inl (i,j) => grow (2*n*sgn i) (2*n*sgn j) (-2)
  | .inr i => grow (sgn i) (other d i) 0

def projX (p : Pt) : ℤ := (p 0 : ℤ) - p 2
def projY (p : Pt) : ℤ := (p 1 : ℤ) - p 2

def height (n : ℕ) (d : Bool) (p : Pt) : ℝ :=
  (↑(max (C n (cost p) (projX p) (projY p)) |side d (projX p) (projY p)|) : ℝ)

lemma sgn_pair (i : Bool) : sgn i = 1 ∨ sgn i = -1 := by cases i <;> decide
lemma other_pair (d i : Bool) : other d i = 1 ∨ other d i = -1 := by cases d <;> cases i <;> decide

lemma sgn_le (i : Bool) (x : ℤ) : sgn i * x ≤ |x| := by
  rcases sgn_pair i with e|e <;> rw [e,abs_eq_max_neg] <;> omega

lemma sgn_hit (x : ℤ) : ∃ i, sgn i * x = |x| := by
  by_cases h : 0 ≤ x
  · exact ⟨true,by simp [sgn,abs_of_nonneg h]⟩
  exact ⟨false,by simp [sgn,abs_of_neg (lt_of_not_ge h)]⟩

lemma sgn_add (d i : Bool) (x y : ℤ) :
    sgn i * x + other d i * y = sgn i * side d x y := by
  cases d <;> simp [other,side,mul_add,sub_eq_add_neg]

lemma grow_value (a b r : ℤ) (p : Pt) :
    eval (grow a b r) p = ((a*projX p + b*projY p + r*(cost p : ℤ) : ℤ) : ℝ) := by
  simp [eval,grow,projX,projY,cost,Fin.sum_univ_succ]
  ring

lemma main_value (n : ℕ) (d i j : Bool) (p : Pt) :
    eval (profiles n d (.inl (i,j))) p =
      ((2*(n:ℤ)*(sgn i*projX p+sgn j*projY p)-2*(cost p : ℤ) : ℤ) : ℝ) := by
  rw [profiles,grow_value]
  push_cast
  ring

lemma plus_value (n : ℕ) (d i : Bool) (p : Pt) :
    eval (profiles n d (.inr i)) p = ((sgn i * side d (projX p) (projY p) : ℤ) : ℝ) := by
  rw [profiles,grow_value,zero_mul,add_zero,sgn_add]

lemma common_le (n : ℕ) (i j : Bool) (b x y : ℤ) :
    2*(n:ℤ)*(sgn i*x+sgn j*y)-2*b ≤ C n b x y :=
  sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add (sgn_le i x) (sgn_le j y)) (by positivity)) le_rfl

theorem maxima (n : ℕ) (d : Bool) (p : Pt) : Records (profiles n d) (height n d) p := by
  unfold Records height
  constructor
  · rintro (⟨i,j⟩|i)
    · rw [main_value,Int.cast_le]
      exact (common_le n i j _ _ _).trans (le_max_left _ _)
    rw [plus_value,Int.cast_le]
    exact (sgn_le _ _).trans (le_max_right _ _)
  rcases le_total |side d (projX p) (projY p)| (C n (cost p) (projX p) (projY p)) with h|h
  · obtain ⟨i,hi⟩ := sgn_hit (projX p)
    obtain ⟨j,hj⟩ := sgn_hit (projY p)
    exact ⟨.inl (i,j),by rw [main_value,hi,hj,max_eq_left h]; rfl⟩
  obtain ⟨i,hi⟩ := sgn_hit (side d (projX p) (projY p))
  exact ⟨.inr i,by rw [plus_value,hi,max_eq_right h]⟩

lemma common_strict (n : ℕ) (d i j : Bool) (hn : 0 < (n:ℤ)) (p : Pt)
    (hi : 0 < sgn i * projX p) (hj : 0 < sgn j * projY p)
    (h : |projX p| + |projY p| < C n (cost p) (projX p) (projY p)) :
    high (profiles n d) (.inl (i,j)) p := by
  obtain ⟨eq,less,e₁,e₂⟩ := sign_winner _ _ _ _ _ _ hn (sgn_pair i) (sgn_pair j) hi hj h
  rintro (⟨r,t⟩|r) ne
  · rw [main_value,main_value,eq,Int.cast_lt]
    apply less _ _ (sgn_pair r) (sgn_pair t)
    have inj : Function.Injective sgn :=
      fun a b h => (by decide : ∀ x y, sgn x = sgn y → x = y) a b h
    exact fun he => ne (by rw [inj (congrArg Prod.fst he),inj (congrArg Prod.snd he)])
  rw [main_value,eq,plus_value,Int.cast_lt]
  exact (sgn_le _ _).trans_lt (by cases d; exact e₁; exact e₂)

lemma extra_strict (n : ℕ) (d i : Bool) (p : Pt)
    (hi : 0 < sgn i * side d (projX p) (projY p))
    (h : C n (cost p) (projX p) (projY p) < sgn i * side d (projX p) (projY p)) :
    high (profiles n d) (.inr i) p := by
  rintro (⟨r,t⟩|r) ne
  · rw [main_value,plus_value,Int.cast_lt]
    exact (common_le n r t _ _ _).trans_lt h
  rw [plus_value,plus_value,Int.cast_lt]
  have er : sgn r = -sgn i := by
    cases r <;> cases i <;> first | rfl | exact (ne rfl).elim
  rw [er,neg_mul]
  omega

lemma extra_match (n : ℕ) (d i : Bool) (p : Pt)
    (hi : 0 ≤ sgn i * side d (projX p) (projY p))
    (h : C n (cost p) (projX p) (projY p) ≤ sgn i * side d (projX p) (projY p)) :
    eval (profiles n d (.inr i)) p = height n d p := by
  have eq : sgn i * side d (projX p) (projY p) = |side d (projX p) (projY p)| := by
    rw [abs_eq_max_neg]
    rcases sgn_pair i with e|e <;> rw [e] at hi ⊢ <;> omega
  rw [plus_value,eq,height,max_eq_right (h.trans_eq eq)]

end Graviterra.Double
end

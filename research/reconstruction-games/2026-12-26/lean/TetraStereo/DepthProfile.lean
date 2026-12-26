module
public import TetraStereo.ClosureMenu
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
/-!
# Graviterra • Simultaneous deletion and exact finite profile bounds

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Capped.Depth
open Finset
open scoped Classical
variable {I J : Type} {P N : J → Set I} {S : Finset I}
variable {p : List ℕ} {l T Y : ℕ}

def Harm (N : J → Set I) (S : Finset I) (e : J) := ∃ a ∈ S, a ∈ N e
def remain (P N : J → Set I) (S : Finset I) :=
  S.filter fun a => ∀ e, a ∈ P e → Harm N S e
def front (P N : J → Set I) (S : Finset I) := S \ remain P N S

theorem sub (P N : J → Set I) (S : Finset I) : remain P N S ⊆ S := filter_subset _ _
theorem witness {a : I} (mem : a ∈ front P N S) :
    ∃ e, a ∈ P e ∧ ¬ Harm N S e := by
  by_contra! h
  exact (mem_sdiff.mp mem).2 (mem_filter.mpr ⟨(mem_sdiff.mp mem).1,h⟩)

inductive Profile (P N : J → Set I) : Finset I → List ℕ → Prop
  | end' : Profile P N ∅ []
  | step {S : Finset I} {p : List ℕ} : (front P N S).Nonempty →
      Profile P N (remain P N S) p → Profile P N S ((front P N S).card :: p)

def PositiveList (p : List ℕ) := ∀ m ∈ p, 0 < m

theorem card (h : Profile P N S p) : p.sum = S.card ∧ PositiveList p := by
  induction h with
  | end' => simp [PositiveList]
  | @step S p ne _ ih =>
    rw [List.sum_cons,ih.1]
    exact ⟨card_sdiff_add_card_eq_card (sub _ _ _),by
      simpa [PositiveList] using And.intro (card_pos.mpr ne) ih.2⟩

/-- Either the simultaneous deletions finish or a nonempty stable set remains. -/
theorem dichotomy (P N : J → Set I) (S : Finset I) :
    (∃ p, Profile P N S p) ∨ ∃ B ⊆ S, B.Nonempty ∧ remain P N B = B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact Or.inl ⟨_,.end'⟩
    by_cases eq : remain P N S = S
    · exact Or.inr ⟨S,Subset.rfl,ne,eq⟩
    have proper : remain P N S ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sub _ _ _,eq⟩
    rcases ih _ proper with ⟨p,h⟩|⟨B,inc,h⟩
    · exact Or.inl ⟨_,.step (sdiff_nonempty.mpr proper.2) h⟩
    · exact Or.inr ⟨B,inc.trans proper.1,h⟩

def cap (l : ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: p => cap l p + m * (1 + l * cap l p)

def product (l : ℕ) (p : List ℕ) := (p.map (fun m => 1 + l*m)).prod

theorem cap_product (l : ℕ) (p : List ℕ) : 1 + l * cap l p = product l p := by
  induction p with
  | nil => simp [product,cap]
  | cons m p ih =>
    rw [cap,show product l (m::p) = (1+l*m)*product l p by simp [product],← ih]
    ring

theorem cap_global (l : ℕ) (p : List ℕ) (pos : 0 < l) :
    cap l p ≤ ∑ j ∈ range p.sum, (l+1)^j := by
  have factor (m : ℕ) : 1 + l*m ≤ (l+1)^m := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact le_trans (by nlinarith [Nat.zero_le (l*l*n)] : 1+l*(n+1) ≤ (1+l*n)*(l+1)) (Nat.mul_le_mul_right _ ih)
  have le : product l p ≤ (l+1)^p.sum := by
    induction p with
    | nil => simp [product]
    | cons m p ih =>
      rw [List.sum_cons,pow_add,show product l (m::p) = (1+l*m)*product l p by simp [product]]
      exact Nat.mul_le_mul (factor _) ih
  rw [← cap_product] at le
  have id (n : ℕ) : 1+l*(∑ j ∈ range n, (l+1)^j) = (l+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      nlinarith
  rw [← id] at le
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left le) pos

/-- l is the loss magnitude, so M = 1+l. T and Y are consecutive
suffix totals. The existential u encodes the ceiling condition. -/
def Allowed (l : ℕ) : List ℕ → ℕ → ℕ → Prop
  | [],_,Y => Y = 0
  | m::p,T,Y => Y ≤ T ∧ ∃ Z u, Allowed l p Y Z ∧ Y ≤ Z + m*u ∧ 1 + (l+1)*u ≤ T

theorem drops (h : Allowed l p T Y) : Y ≤ T := by
  cases p with
  | nil => simp [Allowed] at h;omega
  | cons => exact h.1

theorem contraction (h : Allowed l p T Y) :
    (l+1)*Y ≤ p.sum*T := by
  induction p generalizing T Y with
  | nil => simp [Allowed] at h; simp [h]
  | cons m p ih =>
    obtain ⟨le,Z,u,ok,loss,margin⟩ := h
    rw [List.sum_cons,add_mul m]
    calc
      _ ≤ (l+1)*(Z+m*u) := Nat.mul_le_mul_left _ loss
      _ = m*((l+1)*u) + (l+1)*Z := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
        ((ih ok).trans (Nat.mul_le_mul_left _ le))

theorem power_lower (h : Allowed l p T Y) (ne : p ≠ []) {m : ℕ} (le : p.sum ≤ m) :
    (l+1)^(p.length-1) ≤ m^(p.length-1)*T := by
  induction p generalizing T Y with
  | nil => contradiction
  | cons a p ih =>
    have step := (contraction h).trans (Nat.mul_le_mul_right T le)
    obtain ⟨_,Z,u,ok,_,margin⟩ := h
    rw [List.sum_cons] at le
    cases p with
    | nil => simp;omega
    | cons b q =>
      have prev := ih ok (List.cons_ne_nil _ _) (by omega)
      simp only [List.length_cons,Nat.add_sub_cancel] at prev ⊢
      rw [pow_succ,pow_succ]
      calc
        _ ≤ (m^q.length*Y)*(l+1) := Nat.mul_le_mul_right _ prev
        _ = m^q.length*((l+1)*Y) := by ring
        _ ≤ m^q.length*(m*T) := Nat.mul_le_mul_left _ step
        _ = _ := by ring

theorem power_upper (l : ℕ) (p : List ℕ) (ne : p ≠ []) :
    cap l p ≤ (p.sum+1)^p.length * (l+1)^(p.length-1) := by
  induction p with
  | nil => contradiction
  | cons m p ih =>
    cases p with
    | nil => simp [cap]
    | cons a q =>
      have prev := ih (List.cons_ne_nil _ _)
      let z := (m::a::q).sum+1
      have le : (a::q).sum+1 ≤ z := by simp [z]
      have mz : m+1 ≤ z := by simp [z]
      let w := z^(a::q).length * (l+1)^q.length
      have big : cap l (a::q) ≤ w := prev.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))
      have pw : 1 ≤ w := by unfold w z;exact Nat.succ_le_of_lt (by positivity)
      rw [cap]
      change _ ≤ z^((a::q).length+1) * (l+1)^(q.length+1)
      rw [pow_succ,pow_succ]
      calc
        _ ≤ w + m * (1 + l*w) := by gcongr
        _ ≤ (m+1)*(l+1)*w := by nlinarith
        _ ≤ z*(l+1)*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ mz)
        _ = _ := by unfold w;ring

end Graviterra.Capped.Depth

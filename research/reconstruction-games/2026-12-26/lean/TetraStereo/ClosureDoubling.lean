module
public import TetraStereo.ClosureMenu
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
/-!
# Graviterra • Deterministic two-copy removal of auxiliary labels

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Every signed menu with a gain and a loss in each column embeds into one
satisfying the strong cross-intersection condition. Only two copies of
each column are needed. Unit-margin integer costs are within a factor two
uniformly in the parameter. This preserves the threshold and its order.
-/

noncomputable section
namespace Graviterra.Capped.Double
open Finset
open scoped Classical
variable {D E : Type}

abbrev Row (D E : Type) := D × D × Option E

/-- Swapping one column is enough to separate two different copies. -/
def chosen (c : E × Bool) (j : Option E) : Bool :=
  if j = some c.1 then !c.2 else c.2

def route (a : Row D E) (c : E × Bool) : D :=
  if chosen c a.2.2 then a.1 else a.2.1

def lift (P : E → Set D) (c : E × Bool) : Set (Row D E) :=
  {a | route a c ∈ P c.1}

theorem separate {c d : E × Bool} (ne : c ≠ d) :
    ∃ j, chosen c j ≠ chosen d j := by
  by_cases eq : c.2 = d.2
  · have base : c.1 ≠ d.1 := fun e => ne (Prod.ext e eq)
    exact ⟨some c.1,by simp [chosen,base,eq]⟩
  · exact ⟨none,by simp [chosen,eq]⟩

theorem pair {c d : E × Bool} (ne : c ≠ d) (x y : D) :
    ∃ a : Row D E, route a c = x ∧ route a d = y := by
  obtain ⟨j,h⟩ := separate ne
  cases h₁ : chosen c j <;> cases h₂ : chosen d j
  · exact False.elim (h (h₁.trans h₂.symm))
  · exact ⟨(y,x,j),by simp [route,h₁,h₂]⟩
  · exact ⟨(x,y,j),by simp [route,h₁,h₂]⟩
  · exact False.elim (h (h₁.trans h₂.symm))

variable {P N : E → Set D}

theorem cross (hp : ∀ e, (P e).Nonempty) (hn : ∀ e, (N e).Nonempty)
    {c d : E × Bool} (ne : c ≠ d) : ¬ Disjoint (lift P c) (lift N d) := by
  obtain ⟨x,hx⟩ := hp c.1
  obtain ⟨y,hy⟩ := hn d.1
  obtain ⟨a,hc,hd⟩ := pair ne x y
  exact fun h => Set.disjoint_left.mp h (show a ∈ lift P c by simpa [lift,hc] using hx)
    (by simpa [lift,hd] using hy)

variable [Fintype D] [Fintype E] [Nonempty E]

theorem all_rivals (disj : ∀ e, Disjoint (P e) (N e))
    (hp : ∀ e, (P e).Nonempty) (hn : ∀ e, (N e).Nonempty) :
    ∃ C, Implements C (none : Option (Row D E)) some (lift P) (lift N) := by
  have apart (c : E × Bool) : Disjoint (lift P c) (lift N c) :=
    Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp (disj c.1) ha hb
  apply no_markers _ _ apart
  · intro c d sub
    have eq : c = d := Classical.byContradiction fun ne => cross hp hn ne ((apart d).mono_left sub)
    rw [eq]
  · intro c d dis
    have eq : c = d := Classical.byContradiction fun ne => cross hp hn ne dis
    rw [eq]

omit [Fintype D] [Fintype E] [Nonempty E] in
theorem diagonal (P N : E → Set D) (r : ℝ) (x : D) (c : E × Bool) :
    rowGap (lift P) (lift N) r (x,x,none) c = rowGap P N r x c.1 := by
  simp [rowGap,lift,route]

omit [Fintype D] [Fintype E] [Nonempty E] in
theorem sum_pair (P N : E → Set D) (r : ℝ) (a : Row D E) (e : E) :
    (∑ b : Bool, rowGap (lift P) (lift N) r a (e,b)) =
      rowGap P N r a.1 e + rowGap P N r a.2.1 e := by
  by_cases h : a.2.2 = some e <;> simp [rowGap,lift,route,chosen,h,add_comm]

omit [Fintype D] [Nonempty E] in
theorem contract {r : ℝ} {k : ℕ}
    (h : Feasible Set.univ (rowGap (lift P) (lift N) r) (fun _ => 1) k) :
    Feasible Set.univ (rowGap P N r) (fun _ => 1) k := by
  obtain ⟨x,cost,win⟩ := h
  refine ⟨fun e => ∑ b : Bool, x (e,b),?_,?_⟩
  · rwa [Fintype.sum_prod_type] at cost
  · intro a _
    have ha := win (a,a,none) trivial
    rw [Fintype.sum_prod_type] at ha
    simpa only [diagonal,Nat.cast_sum,sum_mul] using ha

omit [Fintype D] [Nonempty E] in
theorem expand {r : ℝ} {k : ℕ}
    (h : Feasible Set.univ (rowGap P N r) (fun _ => 1) k) :
    Feasible Set.univ (rowGap (lift P) (lift N) r) (fun _ => 1) (k+k) := by
  obtain ⟨x,cost,win⟩ := h
  refine ⟨fun e => x e.1,?_,?_⟩
  · simpa [Fintype.sum_prod_type,two_mul,sum_add_distrib] using Nat.add_le_add cost cost
  · intro a _
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,sum_pair,mul_add,sum_add_distrib]
    linarith [win a.1 trivial,win a.2.1 trivial]

def Fractional (M : D → E → ℝ) (B : ℝ) :=
  ∃ x : E → ℝ, (∀ e, 0 ≤ x e) ∧ (∑ e, x e) ≤ B ∧ ∀ a, 1 ≤ ∑ e, x e * M a e

omit [Fintype D] [Nonempty E] in
theorem fractional (P N : E → Set D) (r B : ℝ) :
    Fractional (rowGap (lift P) (lift N) r) B ↔ Fractional (rowGap P N r) B := by
  constructor
  · rintro ⟨x,nonneg,cost,win⟩
    refine ⟨fun e => ∑ b : Bool, x (e,b),fun e => sum_nonneg fun _ _ => nonneg _,?_,?_⟩
    · rwa [Fintype.sum_prod_type] at cost
    · intro a
      have ha := win (a,a,none)
      rw [Fintype.sum_prod_type] at ha
      simpa only [diagonal,sum_mul] using ha
  · rintro ⟨x,nonneg,cost,win⟩
    refine ⟨fun e => x e.1 / 2,fun e => div_nonneg (nonneg _) (by norm_num),?_,?_⟩
    · simpa [Fintype.sum_prod_type,two_mul] using cost
    · intro a
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum,sum_pair,mul_add,sum_add_distrib]
      simp only [div_mul_eq_mul_div]
      simp only [div_eq_mul_inv,← sum_mul]
      linarith [win a.1,win a.2.1]

def Guarantee (C : Set (Option D) → Set (Option D)) (r : ℝ) (k : ℕ) :=
  ∀ (L : Type) [Fintype L] [Nonempty L] (s : Option D → L → ℝ),
    Admits C none (Set.range some) r s →
      Feasible (Set.range some) (benefit s none) (fun _ => 1) k

/-- Every deterministic sign matrix with a gain and a loss per column has
an all-rival realization preserving every threshold, with overhead at most
two at each parameter. There is no random existence step. -/
theorem simulate (disj : ∀ e, Disjoint (P e) (N e))
    (hp : ∀ e, (P e).Nonempty) (hn : ∀ e, (N e).Nonempty) :
    ∃ C : Set (Option (Row D E)) → Set (Option (Row D E)), Closed C ∧
      ∀ (r : ℝ), 0 ≤ r → ∀ k,
        (Guarantee C r k → Feasible Set.univ (rowGap P N r) (fun _ => 1) k) ∧
        (Feasible Set.univ (rowGap P N r) (fun _ => 1) k → Guarantee C r (k+k)) := by
  obtain ⟨C,cl,imp⟩ := all_rivals disj hp hn
  exact ⟨C,cl,fun r hr k =>
    ⟨fun h => contract ((imp r hr (fun _ => 1) _).mpr h),
      fun h => (imp r hr (fun _ => 1) _).mp (expand h)⟩⟩

end Graviterra.Capped.Double

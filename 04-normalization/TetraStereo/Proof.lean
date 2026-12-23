module
public import TetraStereo.Complete
public import TetraStereo.Reverse

@[expose] public section
/-!
# Graviterra · Exact geometric characterization of the parity ceiling
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Criterion
open Finset
open Replication.FiniteBudget
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {N : ℕ} {w : I → J → ℕ} {q : J → ℕ}
set_option maxHeartbeats 900000

variable [Nontrivial I]

theorem forward (size : Fintype.card I + 2 = 2 ^ Fintype.card J)
    {v : I → J → ℝ} (h : Critical N v) :
    ∃ w : I → J → ℕ, ∃ q, Config N w q ∧ cost q ≤ N + N ∧
      ∀ R, ExitBy R v → cost q ≤ R := by
  have m : Minimal (avg (N:=N) v) := by
    constructor
    · intro x win
      exact h.1 _ x.property.1 x.property.2
        (fun i => (div_pos_iff_of_pos_right (pos_cost x)).mp (win i))
    · intro i
      obtain ⟨x,a,b,c⟩ := h.2 i
      exact ⟨⟨x,a,b⟩,fun j ne => div_pos (c j ne) (by exact_mod_cast a)⟩
  obtain ⟨b,neg,block,ready⟩ := contacts m
  let g := fun i j => v i j - b i
  have strict {M : ℕ} (i) (x : Word J M) : b i < avg v i x ↔ 0 < total (g i) x.val := by
    simp only [g,avg,total_shift,lt_div_iff₀ (pos_cost x),sub_pos]
  have zero {M : ℕ} (i) (x : Word J M) : avg v i x = b i ↔ total (g i) x.val = 0 := by
    simp only [g,avg,total_shift,div_eq_iff (pos_cost x).ne',sub_eq_zero]
  have best (i : I) : ∃ y : Word J N, Contact (avg v) b i y ∧
      ∀ z : Word J N, Contact (avg v) b i z → cost y.val ≤ cost z.val := by
    let S := univ.filter (Contact (avg (N:=N) v) b i)
    obtain ⟨x,hx⟩ := ready i
    obtain ⟨y,h0,miny⟩ := exists_min_image S (fun a => cost a.val)
      ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    exact ⟨y,(mem_filter.mp h0).2,fun z hz => miny z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  choose u hu low using best
  let w := fun i => (u i).val
  have legal : ∀ i, 0 < cost (w i) ∧ cost (w i) ≤ N := fun i => (u i).property
  have vanish : ∀ i, total (g i) (w i) = 0 := fun i => (zero i _).mp (hu i).1
  have cross : ∀ i j, i ≠ j → 0 < total (g i) (w j) :=
    fun i j ne => (strict i _).mp ((hu j).2 i ne)
  have priv : ∀ i x, 0 < cost x → cost x ≤ N → total (g i) x = 0 →
      (∀ j, j ≠ i → 0 < total (g j) x) → cost (w i) ≤ cost x := by
    intro i x p e z t
    exact low i ⟨x,p,e⟩ ⟨(zero i _).mpr z,fun j ne => (strict j _).mpr (t j ne)⟩
  obtain ⟨a,ha⟩ := relaxed_win hu
  obtain ⟨q,pq,bq,win,minq⟩ := cheapest (g:=g) (M:=N+N)
    ⟨a.val,a.property.1,a.property.2,fun i => (strict i a).mp (ha i)⟩
  have top : N < cost q := by
    by_contra! le
    exact block ⟨q,pq,le⟩ (fun i => (strict i _).mpr (win i))
  refine ⟨w,q,⟨legal,top,parity_full size legal top vanish cross win priv minq,
    no_extra legal top vanish cross win priv minq,g,vanish,cross,win⟩,bq,?_⟩
  rintro R ⟨x,p,e,t⟩
  refine (minq x p ?_).trans e
  intro i
  rw [show g i = (fun j => v i j - b i) from rfl,total_shift]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg i) (Nat.cast_nonneg _)).trans_lt (t i))

theorem global_equivalence (N : ℕ) (size : Fintype.card I + 2 = 2 ^ Fintype.card J) :
    (∃ v : I → J → ℝ, Critical N v) ↔ (∃ w : I → J → ℕ, ∃ q, Config N w q) := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨w,q,c,_⟩ := forward size h
    exact ⟨w,q,c⟩
  rintro ⟨w,q,c⟩
  obtain ⟨v,h,_⟩ := reverse c
  exact ⟨v,h⟩

theorem by_cost (N R : ℕ) (size : Fintype.card I + 2 = 2 ^ Fintype.card J) :
    (∃ v : I → J → ℝ, Critical N v ∧ ExitBy R v) ↔
    (∃ w : I → J → ℕ, ∃ q, Config N w q ∧ cost q ≤ R) := by
  constructor
  · rintro ⟨v,h,x⟩
    obtain ⟨w,q,c,_,m⟩ := forward size h
    exact ⟨w,q,c,m R x⟩
  rintro ⟨w,q,c,e⟩
  obtain ⟨v,h,x,p,b,t⟩ := reverse c
  exact ⟨v,h,x,p,b.trans e,t⟩

theorem immediate (N : ℕ) (size : Fintype.card I + 2 = 2 ^ Fintype.card J) :
    (∃ v : I → J → ℝ, Critical N v ∧ ExitBy (N+1) v) ↔
    (∃ w : I → J → ℕ, ∃ q, Config N w q ∧ cost q = N+1) := by
  rw [by_cost N _ size]
  constructor
  · rintro ⟨w,q,c,e⟩
    have := c.2.1
    exact ⟨w,q,c,by omega⟩
  rintro ⟨w,q,c,e⟩
  exact ⟨w,q,c,e.le⟩

#print axioms global_equivalence
#print axioms by_cost
#print axioms immediate
end Graviterra.Criterion


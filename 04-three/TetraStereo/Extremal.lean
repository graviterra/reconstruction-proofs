module
public import TetraStereo.Primal
public import TetraStereo.Uniform

@[expose] public section
/-!
# Graviterra · Extremal values of H and J
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Frontier
open Finset
open Replication.FiniteBudget Graviterra.Uniform Graviterra.Criterion
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
set_option maxHeartbeats 900000

theorem premise_iff (v : I → D → ℝ) : Premise N v ↔ Critical N v := by
  constructor
  · rintro ⟨old,p⟩
    constructor
    · intro x a b win
      obtain ⟨i,le⟩ := old ⟨x,a,b⟩
      exact le.not_gt (win i)
    intro i
    obtain ⟨x,t⟩ := p i
    exact ⟨x.val,x.property.1,x.property.2,t⟩
  rintro ⟨old,p⟩
  constructor
  · intro x
    by_contra! t
    exact old _ x.property.1 x.property.2 t
  intro i
  obtain ⟨x,a,b,t⟩ := p i
  exact ⟨⟨x,a,b⟩,t⟩

theorem strict_exit {v : I → D → ℝ} (h : Critical N v) (ex : ExitBy (N+1) v) :
    ∃ u : I → D → ℝ, Exits N u := by
  obtain ⟨x,p,e,t⟩ := ex
  have ne : cost x = N+1 := by
    have : ¬cost x ≤ N := fun le => h.1 x p le t
    omega
  choose w legal cheap keep using h.2
  let S := insert x (univ.image w)
  choose u restore push using (fun i => strengthen (v i) S)
  refine ⟨u,?_,?_,x,ne,fun i => restore i x (mem_insert_self _ _) (t i)⟩
  · intro z
    obtain ⟨i,le⟩ := ((premise_iff v).mpr h).1 z
    exact ⟨i,(push i _ z.property.1 le).le⟩
  intro i
  have bad : total (v i) (w i) ≤ 0 := by
    by_contra! gt
    apply h.1 _ (legal i) (cheap i)
    intro j
    by_cases a : j = i
    · rwa [a]
    exact keep i j a
  exact ⟨⟨w i,legal i,cheap i⟩,push i _ (legal i) bad,
    fun j ne => restore j _ (mem_insert_of_mem (mem_image_of_mem w (mem_univ i))) (keep i j ne)⟩

theorem critical_bound (dim : 2 ≤ Fintype.card D) {v : I → D → ℝ} (h : Critical N v) :
    Fintype.card I ≤ 2 ^ Fintype.card D - 2 := by
  have big : 4 ≤ 2 ^ Fintype.card D := Nat.pow_le_pow_right (show 0 < 2 by decide) dim
  by_cases hi : 1 < Fintype.card I
  · let := Fintype.one_lt_card_iff_nontrivial.mp hi
    have m : Minimal (avg (N:=N) v) := by
      constructor
      · intro x win
        exact h.1 _ x.property.1 x.property.2
          (fun i => (div_pos_iff_of_pos_right (pos_cost x)).mp (win i))
      intro i
      obtain ⟨x,a,b,c⟩ := h.2 i
      exact ⟨⟨x,a,b⟩,fun j ne => div_pos (c j ne) (by exact_mod_cast a)⟩
    have := strict_parity m
    omega
  omega

theorem upper_limit {d : ℕ} (dim : 2 ≤ d) (N : ℕ) :
    J d N ≤ H d N ∧ H d N ≤ 2^d-2 := by
  refine ⟨(upper _ _).1,?_⟩
  apply csSup_le'
  rintro n ⟨I,D,_,_,v,rfl,rfl,h⟩
  exact critical_bound dim ((premise_iff v).mp h)

def GeometryAt (d N : ℕ) (next : Bool) :=
  ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (w : I → D → ℕ) (q : D → ℕ),
    Fintype.card D = d ∧ Fintype.card I + 2 = 2^d ∧ Geometric N w q ∧
    (next = true → cost q = N+1)

theorem H_iff (d N : ℕ) (dim : 2 ≤ d) : H d N = 2^d-2 ↔ GeometryAt d N false := by
  have big : 4 ≤ 2^d := Nat.pow_le_pow_right (show 0 < 2 by decide) dim
  constructor
  · intro high
    by_contra no
    have b : H d N ≤ 2^d-3 := by
      apply csSup_le'
      rintro n ⟨I,D,_,_,v,rfl,rfl,h⟩
      by_contra! higher
      have c := (premise_iff v).mp h
      have e := critical_bound dim c
      let := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card I by omega)
      have card : Fintype.card I + 2 = 2^Fintype.card D := by omega
      obtain ⟨w,q,geo⟩ := (characterization N card).mp ⟨v,c⟩
      exact no ⟨I,D,inferInstance,inferInstance,w,q,rfl,card,geo,by simp⟩
    omega
  rintro ⟨I,D,_,_,w,q,rfl,card,geo,_⟩
  let := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card I by omega)
  obtain ⟨v,c⟩ := (characterization N card).mpr ⟨w,q,geo⟩
  have := le_H v ((premise_iff v).mpr c)
  exact le_antisymm (upper_limit dim N).2 (by omega)

theorem J_iff (d N : ℕ) (dim : 2 ≤ d) : J d N = 2^d-2 ↔ GeometryAt d N true := by
  have big : 4 ≤ 2^d := Nat.pow_le_pow_right (show 0 < 2 by decide) dim
  constructor
  · intro high
    by_contra no
    have b : J d N ≤ 2^d-3 := by
      apply csSup_le'
      rintro n ⟨I,D,_,_,v,rfl,rfl,h⟩
      by_contra! higher
      have c := (premise_iff v).mp (basic v h)
      have e := critical_bound dim c
      let := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card I by omega)
      have card : Fintype.card I + 2 = 2^Fintype.card D := by omega
      obtain ⟨x,hx,win⟩ := h.2.2
      obtain ⟨w,q,geo,eq⟩ := (next_cost N card).mp ⟨v,c,x,by omega,hx.le,win⟩
      exact no ⟨I,D,inferInstance,inferInstance,w,q,rfl,card,geo,fun _ => eq⟩
    omega
  rintro ⟨I,D,_,_,w,q,rfl,card,geo,t⟩
  let := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card I by omega)
  obtain ⟨v,c,e⟩ := (next_cost N card).mpr ⟨w,q,geo,t rfl⟩
  obtain ⟨u,h⟩ := strict_exit c e
  have := le_J u h
  exact le_antisymm ((upper_limit dim N).1.trans (upper_limit dim N).2) (by omega)

#print axioms H_iff
#print axioms J_iff
end Graviterra.Frontier


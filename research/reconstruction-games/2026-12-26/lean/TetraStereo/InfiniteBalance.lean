module
public import TetraStereo.InfiniteEndpoints
/-! # Graviterra · Global maximization over all profiles of fixed length and size

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace Balance

def even (p : List ℕ) := ∀ a ∈ p, ∀ b ∈ p, a ≤ b+1

variable {q : List ℕ}

theorem cross (ne : p ≠ []) (len : p.length = q.length) (sum : p.sum = q.sum) :
    ∃ a ∈ p, ∃ b ∈ q, a ≤ b := by
  by_contra! h
  have H {u v : List ℕ} (le : u.length = v.length) (h : ∀ a ∈ u, ∀ b ∈ v, b < a) :
      v.sum + v.length ≤ u.sum := by
    induction u generalizing v with
    | nil => cases v <;> simp_all
    | cons a u ih =>
      cases v with
      | nil => simp at le
      | cons b v =>
        have he := ih (v:=v) (by simpa using le) (fun i hi j hj =>
          h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
        have hb := h a (List.mem_cons_self ..) b (List.mem_cons_self ..)
        simp only [List.sum_cons,List.length_cons];omega
  have := H len h
  have h' := List.length_pos_iff.mpr ne
  omega

theorem same {p q : List ℕ} (hp : even p) (hq : even q) (len : p.length = q.length) (hs : p.sum = q.sum) :
    p.Perm q := by
  by_cases ne : p = []
  · subst p
    cases q <;> simp_all
  have ne' : q ≠ [] := by rintro rfl;exact ne (List.length_eq_zero_iff.mp len)
  obtain ⟨a,ha,b,hb,h₁⟩ := cross ne len hs
  obtain ⟨c,hc,d,hd,h₂⟩ := cross ne' len.symm hs.symm
  obtain ⟨m,hm,hm'⟩ : ∃ m ∈ p, m ∈ q := by
    by_cases e : a = b
    · exact ⟨a,ha,e.symm ▸ hb⟩
    by_cases f : c = d
    · exact ⟨d,hd,f ▸ hc⟩
    have eq : a = c := by have := hp d hd a ha;have := hq b hb c hc;omega
    exact ⟨a,ha,eq.symm ▸ hc⟩
  have e := List.perm_cons_erase hm
  have f := List.perm_cons_erase hm'
  have hc₁ := e.length_eq
  have hc₂ := f.length_eq
  simp only [List.length_cons] at hc₁ hc₂
  have ep : even (p.erase m) := fun i hi j hj =>
    hp i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj)
  have eq : even (q.erase m) := fun i hi j hj =>
    hq i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj)
  have hsum := e.sum_eq.symm.trans (hs.trans f.sum_eq)
  simp only [List.sum_cons,Nat.add_right_inj] at hsum
  exact e.trans ((List.Perm.cons m (same ep eq (by omega) hsum)).trans f.symm)
termination_by p.length
decreasing_by
  have ht := (List.perm_cons_erase hm).length_eq
  rw [List.length_cons] at ht
  omega

theorem criterion (hp : PositiveList p) (hl : 0 < l) :
    even p ↔ ∀ q : List ℕ, PositiveList q → p.length = q.length → p.sum = q.sum →
      cap l q ≤ cap l p := by
  have necessary (w : List ℕ) (hw : PositiveList w)
      (max : ∀ q : List ℕ, PositiveList q → w.length = q.length → w.sum = q.sum →
        cap l q ≤ cap l w) : even w := by
    intro a ha b hb
    by_contra! h
    have e := List.perm_cons_erase ha
    have h₁ := List.mem_cons.mp (e.mem_iff.mp hb)
    have f := List.perm_cons_erase (h₁.resolve_left (by omega))
    let s := (w.erase a).erase b
    have perm : w.Perm (a::b::s) := e.trans (List.Perm.cons _ f)
    have good : PositiveList s := fun i hi =>
      hw i (List.mem_of_mem_erase (List.mem_of_mem_erase hi))
    have pos : PositiveList ((a-1)::(b+1)::s) := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · omega
      rcases List.mem_cons.mp hj with rfl|hj
      · omega
      exact good _ hj
    have sum := perm.sum_eq
    have H := max _ pos perm.length_eq (by simp only [List.sum_cons] at sum ⊢;omega)
    have le := Nat.add_le_add_left (Nat.mul_le_mul_left l H) 1
    rw [cap_product,cap_product] at le
    have eq : product l w = product l (a::b::s) := (perm.map _).prod_eq
    rw [eq] at le
    have ht : 0 < product l s := by
      apply List.prod_pos
      intro j hj
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
      omega
    have hh := Nat.mul_lt_mul_of_pos_right (balance_move (show b+2 ≤ a by omega) hl) ht
    simp only [product,List.map_cons,List.prod_cons,←mul_assoc] at le hh
    exact hh.not_ge le
  refine ⟨fun h => ?_,necessary p hp⟩
  let F := fun n => ∃ q : List ℕ, PositiveList q ∧ p.length = q.length ∧
    p.sum = q.sum ∧ cap l q = n
  obtain ⟨w,hw,h₁,h₂,e⟩ := Nat.findGreatest_spec (P:=F) (cap_global l p hl) ⟨p,hp,rfl,rfl,rfl⟩
  have hmax (q : List ℕ) (hq : PositiveList q) (len : p.length = q.length)
      (hs : p.sum = q.sum) : cap l q ≤ cap l w := by
    rw [e]
    apply Nat.le_findGreatest
    · rw [hs];exact cap_global l q hl
    · exact ⟨q,hq,len,hs,rfl⟩
  have hw' := necessary w hw fun q hq len hs => hmax q hq (h₁.trans len) (h₂.trans hs)
  have eq : product l w = product l p := ((same h hw' h₁ h₂).symm.map _).prod_eq
  rw [←cap_product,←cap_product] at eq
  have eh : cap l w = cap l p := Nat.eq_of_mul_eq_mul_left hl (Nat.add_left_cancel eq)
  exact fun q hq len hs => (hmax q hq len hs).trans_eq eh

end Balance
end Graviterra.Capped.Depth

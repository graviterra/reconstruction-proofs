module
public import TetraStereo.Cube
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
/-!
# Graviterra · Counting the signed cube by parity

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A nonzero tail selects the second table of allowed heads. The signs
do not affect parity but do determine the unique lift of each tail.
-/

noncomputable section
namespace Graviterra.Ceiling

variable {J : Type}

def residueDigit (x : ℤ) : Fin 2 := ⟨(x % 2).toNat,by omega⟩

lemma residueDigit_eq (x y : ℤ) : residueDigit x = residueDigit y ↔ x % 2 = y % 2 := by
  rw [Fin.ext_iff]
  unfold residueDigit
  simp only
  omega

lemma residueDigit_cast (a : Fin 2) : residueDigit a.val = a := by
  apply Fin.ext
  change ((a.val : ℤ) % 2).toNat = a.val
  omega

def parityMap (x : Pt J) : (Fin 5 → Fin 2) × (J → Fin 2) :=
  (residueDigit ∘ x.1, residueDigit ∘ x.2)

lemma good_zero {i : Label} {v : J → ℤ} (h : good i v) :
    (residueDigit ∘ v) = 0 ↔ v = 0 := by
  constructor
  · intro e
    funext j
    have a : residueDigit (v j) = residueDigit 0 := congrFun e j
    have b := (residueDigit_eq _ _).mp a
    change v j = 0
    rcases h.2.1 j with r | r
    · exact r
    rcases (unary i).1 with s|s <;> omega
  rintro rfl
  rfl

lemma allowed_zero {i : Label} {v : J → ℤ} (h : good i v) (e : residueDigit ∘ v = 0) :
    allowed i false := by
  change i.val ≤ 30
  by_contra! c
  obtain ⟨j,hj⟩ := h.2.2.2 c
  exact hj (congrFun ((good_zero h).mp e) j)

lemma allowed_nonzero {i : Label} {v : J → ℤ} (h : good i v) (e : residueDigit ∘ v ≠ 0) :
    allowed i true :=
  ⟨h.1,fun f => e ((good_zero h).mpr (funext (h.2.2.1 f)))⟩

lemma nonzero_head : ∀ i : Label, allowed i false → ¬ ∀ k, p i k % 2 = 0 := by
  decide

lemma parityMap_zero {x : Pt J} (hx : x ∈ D J) (e : parityMap x = parityMap 0) :
    x = 0 := by
  rcases hx with hx|⟨i,h,g⟩
  · exact hx
  have t : residueDigit ∘ x.2 = 0 := congrArg Prod.snd e
  apply False.elim
  apply nonzero_head i (allowed_zero g t)
  intro k
  have u : residueDigit (x.1 k) = residueDigit 0 := congrFun (congrArg Prod.fst e) k
  rw [h] at u
  exact (residueDigit_eq _ _).mp u

lemma parityMap_injective : Set.InjOn (parityMap (J := J)) (D J) := by
  intro x hx y hy e
  rcases hx with rfl|⟨i,hi,gi⟩
  · exact (parityMap_zero hy e.symm).symm
  rcases hy with rfl|⟨j,hj,gj⟩
  · exact parityMap_zero (Or.inr ⟨i,hi,gi⟩) e
  have h : ∀ k, p i k % 2 = p j k % 2 := by
    intro k
    rw [← hi,← hj,← residueDigit_eq]
    exact congrFun (congrArg Prod.fst e) k
  have t : residueDigit ∘ x.2 = residueDigit ∘ y.2 := congrArg Prod.snd e
  have u : i = j := by
    by_cases r : residueDigit ∘ y.2 = 0
    · exact unique_parity false _ _ (allowed_zero gi (t.trans r)) (allowed_zero gj r) h
    exact unique_parity true _ _ (allowed_nonzero gi (t ▸ r)) (allowed_nonzero gj r) h
  subst j
  refine Prod.ext (hi.trans hj.symm) ?_
  funext k
  have a := (residueDigit_eq (x.2 k) (y.2 k)).mp (congrFun t k)
  rcases gi.2.1 k with b|b <;> rcases gj.2.1 k with c|c <;>
    rcases (unary i).1 with s|s <;> omega

lemma head_fill (t : Bool) (a : Fin 5 → Fin 2) :
    (t = false ∧ a = 0) ∨ ∃ i, allowed i t ∧ residueDigit ∘ p i = a := by
  let r : Head := ![((a 0).val:ℤ),(a 1).val,(a 2).val,(a 3).val,(a 4).val]
  have e : ∀ k, residueDigit (r k) = a k := by
    intro k
    fin_cases k <;> exact residueDigit_cast _
  rcases parity t (a 0) (a 1) (a 2) (a 3) (a 4) with ⟨ht,h⟩|⟨i,hi,h⟩
  · refine Or.inl ⟨ht,funext fun k => ?_⟩
    rw [← e k, show r k = 0 from h k]
    rfl
  refine Or.inr ⟨i,hi,funext fun k => ?_⟩
  change residueDigit (p i k) = a k
  rw [← e k,show r k = p i k % 2 from h k,residueDigit_eq,Int.emod_emod]

lemma parityMap_surjective (a : Fin 5 → Fin 2) (v : J → Fin 2) :
    ∃ x ∈ D J, parityMap x = (a,v) := by
  by_cases h : v = 0
  · subst v
    rcases head_fill false a with ⟨_,rfl⟩|⟨i,hi,e⟩
    · exact ⟨0,zero_mem,rfl⟩
    change i.val ≤ 30 at hi
    refine ⟨(p i,0),Or.inr ⟨i,rfl,by omega,
      fun _ => Or.inl rfl,fun _ _ => rfl,fun g => by omega⟩,Prod.ext e rfl⟩
  rcases head_fill true a with ⟨f,_⟩|⟨i,hi,e⟩
  · contradiction
  change i.val < 34 ∧ ¬ frozen i at hi
  let w : J → ℤ := fun j => if v j = 0 then 0 else sign i
  have u : residueDigit ∘ w = v := by
    funext j
    change residueDigit (if v j = 0 then 0 else sign i) = v j
    split
    · rename_i hj
      rw [hj]
      rfl
    · rename_i hj
      have r : v j = 1 := by omega
      rw [r]
      rcases (unary i).1 with s|s <;> rw [s] <;> rfl
  refine ⟨(p i,w),Or.inr ⟨i,rfl,hi.1,?_,fun f => (hi.2 f).elim,?_⟩,Prod.ext e u⟩
  · intro j
    change w j = 0 ∨ w j = sign i
    unfold w
    split <;> simp
  intro _
  by_contra! g
  have r : w = 0 := funext g
  apply h
  rw [← u,r]
  rfl

def parityEquiv (J : Type) : D J ≃ ((Fin 5 → Fin 2) × (J → Fin 2)) :=
  Equiv.ofBijective (fun x => parityMap x.val)
    ⟨fun x y e => Subtype.ext (parityMap_injective x.property y.property e),
      by
        rintro ⟨a,v⟩
        obtain ⟨x,hx,e⟩ := parityMap_surjective a v
        exact ⟨⟨x,hx⟩,e⟩⟩

section
variable [Fintype J]

theorem population : (D J).Finite := by
  classical
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (parityEquiv J).symm)

theorem card_contacts : Nat.card (Contact J) = 2^(5+Fintype.card J)-2 := by
  classical
  have h : (D J).ncard = 2^(5+Fintype.card J) := by
    rw [← Nat.card_coe_set_eq,Nat.card_congr (parityEquiv J),Nat.card_eq_fintype_card,
      Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_add]
  have s : ({0,q J} : Set (Pt J)) ⊆ D J := by
    rintro _ (rfl|rfl)
    · exact zero_mem
    exact q_mem
  change ({x : Pt J | x ∈ D J ∧ x ≠ 0 ∧ x ≠ q J} : Set (Pt J)).ncard = _
  have e : {x : Pt J | x ∈ D J ∧ x ≠ 0 ∧ x ≠ q J} = D J \ {0,q J} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  rw [e,Set.ncard_sdiff' s population,h,Set.ncard_pair q_ne.symm]

end

theorem pairs [Fintype J] : ∀ x : Pt J, ∃ p ∈ D J, ∃ y : Pt J, y + y = x + p := by
  intro x
  obtain ⟨v,hv,e⟩ := parityMap_surjective (parityMap x).1 (parityMap x).2
  refine ⟨v,hv,(fun k => (x.1 k + v.1 k)/2,fun k => (x.2 k + v.2 k)/2),?_⟩
  apply Prod.ext
  · funext k
    have a := (residueDigit_eq (v.1 k) (x.1 k)).mp (congrFun (congrArg Prod.fst e) k)
    change (x.1 k + v.1 k)/2 + (x.1 k + v.1 k)/2 = x.1 k + v.1 k
    omega
  funext k
  have a := (residueDigit_eq (v.2 k) (x.2 k)).mp (congrFun (congrArg Prod.snd e) k)
  change (x.2 k + v.2 k)/2 + (x.2 k + v.2 k)/2 = x.2 k + v.2 k
  omega

#print axioms population
#print axioms card_contacts
#print axioms pairs

end Graviterra.Ceiling
end

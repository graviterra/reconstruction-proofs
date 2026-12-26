module
public import TetraStereo.InfiniteActual
/-! # Graviterra · Sharp coefficients of closures measured on their own copoints

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace PolesLift


variable {V : Type} [Fintype V] [Fintype J] {C : Set V → Set V} {z : V} {v : I → V}
variable {W : ℝ → ℕ} {c : ℝ}

theorem price (hc : Implements C z v P N) (hw : Digits.RealPrice P N W) :
    Digits.RealPrice (wins C z (Set.range v)) (losses C z (Set.range v)) W := by
  intro r hr T
  rw [← hw r hr T]
  have eq (a : (Set.range v)) (j : Poles C z) :
      rowGap (wins C z (Set.range v)) (losses C z (Set.range v)) r a j = pencil C z r a.val j := by
    simp only [rowGap,wins,losses,Set.mem_ofPred,pencil,coeff]
    split_ifs <;> simp_all
  have e : Feasible Set.univ (rowGap P N r) (fun _ => 1) T ↔
      Feasible (Set.range v) (pencil C z r) (fun _ => 1) T :=
    (hc.2 _ hr (fun _ => 1) T).trans (robust_iff hc.1 hr z (Set.range v) _ T).symm
  rw [e]
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,fun a ha => ?_⟩
    have hh := h ⟨a,ha⟩ trivial
    simp_rw [eq] at hh
    exact hh
  rintro ⟨x,hx,h⟩
  refine ⟨x,hx,fun a _ => ?_⟩
  simp_rw [eq]
  exact h a.val a.property

def attained (p : List ℕ) (c : ℝ) (allRivals : Bool) :=
  ∃ (V : Type) (_ : Fintype V) (C : Set V → Set V) (z : V) (A : Set V) (W : ℝ → ℕ),
    Closed C ∧ A.Nonempty ∧ z ∉ A ∧ (allRivals → ∀ a, a ≠ z → a ∈ A) ∧
    Profile (wins C z A) (losses C z A) univ p ∧ Digits.RealPrice (wins C z A) (losses C z A) W ∧
    Tendsto (fun r => (W r:ℝ)/r^(p.length-1)) atTop (𝓝 c)

theorem upper (hp : PositiveList p) (he : p ≠ []) : attained p (p.prod:ℝ) true := by
  obtain ⟨D,H,hs⟩ := Tile.upper_sharp hp
  have := Deck.nonempty H he
  have := Mixed.inhabited H he
  obtain ⟨C,hc,h'⟩ := native H D.dis D.anti D.bridge
  obtain ⟨_,_,W,c,_,hw,_,lim,_⟩ := Mixed.leading H D.dis
  rw [← Mixed.dear_endpoint hs he hw lim]
  refine ⟨Option D.rows,inferInstance,C,none,Set.range some,W,hc.1,Set.range_nonempty _,by simp,
    fun _ a ha => ?_,?_,price hc hw,lim⟩
  · cases a <;> simp_all
  convert h' using 1
  ext; simp

theorem lower (hp : PositiveList p) (he : 2 ≤ p.length) :
    attained p (1/(Mixed.denominator p:ℝ)) false := by
  obtain ⟨I,f,G,hd,H,hs⟩ := Cheap.exists_tower hp
  have := Mixed.inhabited H (by rintro rfl;simp at he)
  obtain ⟨C,hc,h'⟩ := auxiliary H hd
  obtain ⟨_,_,W,c,_,hw,_,lim,_⟩ := Mixed.leading H hd
  rw [← Mixed.cheap_endpoint H hd he hs hw lim]
  refine ⟨Option (I ⊕ Option I),inferInstance,C,none,Set.range (some ∘ Sum.inl),W,hc.1,
    Set.range_nonempty _,by simp,by simp,?_,price hc hw,lim⟩
  convert h' using 1
  ext; simp

end PolesLift
end Graviterra.Capped.Depth


module
public import TetraStereo.AsymptoticVariational
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I] {v : J → ℝ} {c : ℝ}

theorem clip_down (nv : ∀ j, 0 ≤ v j) (int : n = 0 → IntegralCounts v)
    (cl : demand P N r S n y v ∈ closure (Down (whole P N r S) n)) :
    demand P N r S n (clip P N S y) (clip P N (rest P N r S) v) ∈
      closure (Down (whole P N r S) n) := by
  rw [down_iff] at cl ⊢
  intro ε e
  obtain ⟨z,hz,w⟩ := cl _ e
  have nn (j) : 0 ≤ own P N r S v j := by unfold own;split;exact nv _;exact le_rfl
  have iz (h : n = 0) : IntegralCounts (own P N r S v) := by
    intro j;unfold own;split;exact int h j;exact ⟨0,by simp⟩
  refine ⟨z+own P N r S v,⟨fun j => add_nonneg (hz.1 j) (nn j),fun h =>
    NaturalPlus (hz.2 h) (iz h)⟩,fun i => ?_⟩
  have add : own P N r S (z+own P N r S v) = own P N r S z + own P N r S v := by
    ext j;by_cases h : untouched P N r S j <;> simp [own,h]
  have f : clip P N (rest P N r S) v = future P N r S v := by
    ext j;unfold clip future untouched hit;split_ifs <;> simp_all
  by_cases hi : i ∈ S \ rest P N r S
  · have l := w i
    have q : score P N r (own P N r S v) i + score P N r (future P N r S v) i =
        score P N r v i := by rw [←score_plus,disjoin]
    rw [demand,ite_eq_left hi,on_whole hi] at l
    rw [demand,ite_eq_left hi,(score_clip (x:=y) (r:=r) hi.1).2,f,on_whole hi,add,score_plus]
    linarith
  rw [demand,ite_eq_right hi]
  have off : evalR (whole P N r S) (z+own P N r S v) i = 0 := by
    unfold evalR;refine sum_eq_zero fun j _ => ?_
    unfold whole;rw [ite_eq_right (fun h => hi h.1),zero_mul]
  rw [off,zero_add];exact e.le

theorem Profile.variational (hr : 0 < r) (ha : IsAlgebraic ℚ r)
    (p : Profile P N r M 0 n S y) : Variational P N r n S (clip P N S y) := by
  induction n generalizing S y with
  | zero =>
    rw [Profile,sub_zero] at p
    have h : IntegralCounts (clip P N S y) := by
      intro j
      obtain ⟨k,_,e⟩ := p.1 j
      unfold clip hit;rw [e];split;exact ⟨k,by simp⟩;exact ⟨0,by simp⟩
    rw [Variational]
    exact ⟨h,⟨positive_of_counts h,fun i hi =>
      by rw [(score_clip (x:=y) (r:=r) hi).1];exact p.2 i hi⟩,support_clip⟩
  | succ n ih =>
    rw [Profile,sub_zero] at p
    obtain ⟨nn,g,v,nv,pv,law⟩ := p
    rw [Variational]
    refine ⟨⟨clip_nn nn,fun i hi =>
      by rw [(score_clip (x:=y) (r:=r) hi).1];exact g i hi⟩,support_clip,_,ih pv,
      clip_down nv ?_ ((whole_iff hr ha).mpr ⟨M,law⟩)⟩
    intro e j
    subst n
    rw [Profile] at pv
    obtain ⟨k,_,a⟩ := pv.1 j
    exact ⟨k,a⟩

/-- Exact minimization in the unbounded Euclidean-closure formulation of
ONE (6), with the terminal vector integral. -/
theorem Leading.variational (hr : 0 < r) (ha : IsAlgebraic ℚ r) (h : Leading P N r n c) :
    IsLeast {a | ∃ y, Variational P N r n Set.univ y ∧ (∑ j, y j) = a} c := by
  have lo (y) (v : Variational P N r n Set.univ y) : c ≤ ∑ j, y j := by
    obtain ⟨m,p⟩ := (v.capped ha).exists
    exact h.2.2.2.1 m _ ⟨y,v.nn,p,le_rfl⟩
  refine ⟨?_,?_⟩
  · obtain ⟨M,y,nn,p,b⟩ := h.2.2.2.2.1.exists
    have v := p.variational hr ha
    exact ⟨_,v,le_antisymm ((mass_le nn).trans b) (lo _ v)⟩
  rintro _ ⟨y,hy,rfl⟩
  exact lo y hy


end Graviterra.Capped.Peel

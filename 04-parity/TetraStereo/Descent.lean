module
public import TetraStereo.Cube
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
/-!
# Graviterra · Signed lattice descent by parity
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A minimal nonempty finite family closed under some allowed midpoint at
every state lies in every supporting half-space of the digit set. In
particular this argument needs no bound on the number of supporting forms.
-/

noncomputable section
namespace Graviterra.Ceiling
open Finset
open scoped Classical
variable {J : Type}

theorem invariantHull (A : Set (Pt J)) (S : Finset (Pt J)) (ne : S.Nonempty)
    (step : ∀ x ∈ S, ∃ p ∈ A, ∃ y ∈ S, y + y = x + p) :
    ∃ x ∈ S, Hull A x := by
  let closed := fun T : Finset (Pt J) =>
    T.Nonempty ∧ ∀ x ∈ T, ∃ p ∈ A, ∃ y ∈ T, y + y = x + p
  let family := S.powerset.filter closed
  have fam : S ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S), ne, step⟩
  obtain ⟨T,hT,minT⟩ := exists_min_image family card ⟨S,fam⟩
  obtain ⟨inc,nT,nextT⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp inc
  obtain ⟨x,hx⟩ := nT
  refine ⟨x,sub hx,?_⟩
  intro f b support
  let U := T.filter (fun z => b ≤ f z)
  have nonempty : U.Nonempty := by
    obtain ⟨z,hz,maxz⟩ := exists_max_image T f ⟨x,hx⟩
    obtain ⟨p,hp,y,hy,e⟩ := nextT z hz
    have eq := congrArg f e
    simp only [map_add] at eq
    have := support p hp
    have := maxz y hy
    exact ⟨z,mem_filter.mpr ⟨hz,by omega⟩⟩
  have su : U ⊆ T := filter_subset _ _
  have member : U ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans su sub), nonempty, ?_⟩
    intro z hz
    obtain ⟨p,hp,y,hy,e⟩ := nextT z (su hz)
    have eq := congrArg f e
    simp only [map_add] at eq
    have := (mem_filter.mp hz).2
    have := support p hp
    exact ⟨p,hp,y,mem_filter.mpr ⟨hy,by omega⟩,e⟩
  have eq := eq_of_subset_of_card_le su (minT U member)
  have : x ∈ U := eq.symm ▸ hx
  exact (mem_filter.mp this).2

private theorem midpointBox (l u x p y : Pt J)
    (hx : l ≤ x ∧ x ≤ u) (hp : l ≤ p ∧ p ≤ u) (e : y + y = x + p) :
    l ≤ y ∧ y ≤ u := by
  have coord (a b c d z : ℤ) (ha : a ≤ c) (hb : c ≤ b) (hc : a ≤ d) (hd : d ≤ b)
      (he : z + z = c + d) : a ≤ z ∧ z ≤ b := by omega
  have fst (i : Fin 5) : l.1 i ≤ y.1 i ∧ y.1 i ≤ u.1 i :=
    coord _ _ _ _ _ (hx.1.1 i) (hx.2.1 i) (hp.1.1 i) (hp.2.1 i)
      (congrArg (fun z => z.1 i) e)
  have snd (i : J) : l.2 i ≤ y.2 i ∧ y.2 i ≤ u.2 i :=
    coord _ _ _ _ _ (hx.1.2 i) (hx.2.2 i) (hp.1.2 i) (hp.2.2 i)
      (congrArg (fun z => z.2 i) e)
  exact ⟨⟨fun i => (fst i).1,fun i => (snd i).1⟩,⟨fun i => (fst i).2,fun i => (snd i).2⟩⟩

theorem parityDescent [Fintype J] (A : Set (Pt J)) (finite : A.Finite)
    (bad : Pt J → Prop) (step : ∀ x, bad x → ∃ p ∈ A, ∃ y, bad y ∧ y + y = x + p)
    (start : ∃ x, bad x) : ∃ y, bad y ∧ Hull A y := by
  obtain ⟨x,hx⟩ := start
  obtain ⟨l,hl⟩ := (finite.insert x).bddBelow
  obtain ⟨u,hu⟩ := (finite.insert x).bddAbove
  let S := (Icc l u).filter bad
  have ne : S.Nonempty := by
    have h : x ∈ insert x A := Set.mem_insert x A
    exact ⟨x,mem_filter.mpr ⟨mem_Icc.mpr ⟨hl h,hu h⟩,hx⟩⟩
  have move : ∀ z ∈ S, ∃ p ∈ A, ∃ y ∈ S, y + y = z + p := by
    intro z hz
    obtain ⟨p,hp,y,hy,e⟩ := step z (mem_filter.mp hz).2
    have h : p ∈ insert x A := Set.mem_insert_of_mem x hp
    have hz' := mem_Icc.mp (mem_filter.mp hz).1
    exact ⟨p,hp,y,mem_filter.mpr ⟨mem_Icc.mpr (midpointBox l u z p y hz' ⟨hl h,hu h⟩ e),hy⟩,e⟩
  obtain ⟨y,hy,h⟩ := invariantHull A S ne move
  exact ⟨y,(mem_filter.mp hy).2,h⟩

theorem signed [Fintype J] (finite : (D J).Finite)
    (pairs : ∀ x : Pt J, ∃ p ∈ D J, ∃ y : Pt J, y + y = x + p)
    (empty : ∀ x, Hull (D J) x → x ∈ D J)
    (separate : ∀ a : Contact J, ∃ f : Pt J →ₗ[ℤ] ℤ,
      f a.val = 0 ∧ ∀ z ∈ D J, z ≠ 0 → z ≠ a.val → 0 < f z)
    (cost : Pt J →ₗ[ℤ] ℤ) (hcost : ∀ c : Contact J, cost c.val < cost (q J))
    (pos : 0 < cost (q J)) :
    ∃ g : Contact J → Pt J →ₗ[ℤ] ℤ, (∀ a, g a a.val = 0) ∧
      (∀ a b : Contact J, a ≠ b → 0 < g a b.val) ∧ (∀ a, 0 < g a (q J)) ∧
      ∀ x, cost x ≤ cost (q J) → (∀ a, 0 < g a x) → x = q J := by
  choose g vanish other using separate
  refine ⟨g,vanish,?_,?_,?_⟩
  · intro a b e
    exact other a b.val b.property.1 b.property.2.1 (fun h => e (Subtype.ext h.symm))
  · intro a
    exact other a (q J) q_mem q_ne (Ne.symm a.property.2.2)
  let bad := fun x => cost x ≤ cost (q J) ∧ (∀ a, 0 < g a x) ∧ x ≠ q J
  have costly : ∀ z ∈ D J, z ≠ q J → cost z < cost (q J) := by
    intro z hz e
    by_cases zero : z = 0
    · rwa [zero,map_zero]
    exact hcost ⟨z,hz,zero,e⟩
  have step : ∀ x, bad x → ∃ p ∈ D J, ∃ y, bad y ∧ y + y = x + p := by
    rintro x ⟨cx,strict,neq⟩
    obtain ⟨p,hp,y,e⟩ := pairs x
    have eq := congrArg cost e
    simp only [map_add] at eq
    have cp : cost p ≤ cost (q J) := by
      by_cases h : p = q J
      · exact le_of_eq (congrArg cost h)
      exact (costly p hp h).le
    refine ⟨p,hp,y,⟨by omega,?_,?_⟩,e⟩
    · intro a
      have nonneg : 0 ≤ g a p := by
        by_cases zero : p = 0
        · simp [zero]
        by_cases same : p = a.val
        · exact (congrArg (g a) same |>.trans (vanish a)).symm.le
        exact (other a p hp zero same).le
      have ey := congrArg (g a) e
      simp only [map_add] at ey
      have := strict a
      omega
    · intro h
      have same : p = q J := by
        by_contra d
        have := costly p hp d
        rw [h] at eq
        omega
      rw [h,same] at e
      exact neq (add_right_cancel e.symm)
  intro x hx strict
  by_contra e
  obtain ⟨z,⟨_,hz,hne⟩,h⟩ :=
    parityDescent (D J) finite bad step ⟨x,hx,strict,e⟩
  have hn : z ≠ 0 := by
    let a : Contact J := ⟨(p 0,0),
      Or.inr ⟨0,rfl,by decide,fun _ => Or.inl rfl,fun _ _ => rfl,fun h => by omega⟩,
      fun eq => (by decide : p 0 0 ≠ 0) (congrArg (fun v => v.1 0) eq),
      fun eq => (by decide : p 0 1 ≠ p 30 1) (congrArg (fun v => v.1 1) eq)⟩
    intro hz0
    have := hz a
    rw [hz0,map_zero] at this
    exact lt_irrefl _ this
  let a : Contact J := ⟨z,empty z h,hn,hne⟩
  exact (hz a).ne' (vanish a)

end Graviterra.Ceiling

module
public import TetraStereo.SpectralPlay
public import TetraStereo.GameExtract

/-! # Graviterra. The sharp binary theorem for limits of discounted saddles. -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset Absorption Absorption.Game
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {a t : ℝ} {n : ℕ}

private theorem all_subtype {p : I → Prop} [Fintype (Subtype p)]
    (h : Fintype.card I ≤ Fintype.card (Subtype p)) : ∀ i, p i := by
  intro i
  by_contra hh
  have ht : ¬Function.Surjective (Subtype.val (p:=p)) := by
    intro he
    obtain ⟨j,rfl⟩ := he i
    exact hh j.property
  exact (Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective ht).not_ge h

theorem limit_equalizers (ha : a ≠ 0) (H : G.Limit a)
    (hi : (minpoly ℚ a).natDegree = Fintype.card I)
    (hj : (minpoly ℚ a).natDegree = Fintype.card J) : G.Equalizers a := by
  obtain ⟨p,q,_,_,h⟩ := extract ha H
  obtain ⟨_,hp,hq⟩ := equalizers_degree _ h
  rw [hi] at hp
  rw [hj] at hq
  have hp' := all_subtype hp
  have hq' := all_subtype hq
  let f : I ≃ Subtype p := ⟨fun i => ⟨i,hp' i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  let g : J ≃ Subtype q := ⟨fun j => ⟨j,hq' j⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨x,y,hx,hy⟩ := h
  refine ⟨x ∘ f,y ∘ g,⟨fun i => hx.1 _,?_,?_⟩,⟨fun j => hy.1 _,?_,?_⟩⟩
  · intro j
    obtain ⟨i,hi⟩ := hx.2.1 (g j)
    exact ⟨i.val,hi⟩
  · intro j
    have he := hx.2.2 (g j)
    rw [←f.sum_comp] at he
    exact he
  · intro i
    obtain ⟨j,hj⟩ := hy.2.1 (f i)
    exact ⟨j.val,hj⟩
  · intro i
    have he := hy.2.2 (f i)
    rw [←g.sum_comp] at he
    exact he

theorem full_play (ha : a ≠ 0) (H : G.Limit a)
    (hi : (minpoly ℚ a).natDegree = Fintype.card I)
    (hj : (minpoly ℚ a).natDegree = Fintype.card J) :
    G.StrongValue a ∧ ∃ (x : Mix I) (y : Mix J),
      (∀ i, 0 < x.p i) ∧ (∀ j, 0 < y.p j) ∧
      MaxSecure G a (fun _ => x) ∧ MinSecure G a (fun _ => y) ∧
      (∀ r, MaxSecure G a r → ∀ h, Live G h → (r h).p = x.p) ∧
      (∀ c, MinSecure G a c → ∀ h, Live G h → (c h).p = y.p) := by
  obtain ⟨_,_,⟨i⟩,⟨j⟩,_⟩ := extract ha H
  have : Nonempty I := ⟨i.val⟩
  have : Nonempty J := ⟨j.val⟩
  have he := limit_equalizers ha H hi hj
  refine ⟨strong he,?_⟩
  obtain ⟨x,y,hx,hy⟩ := he
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := optimal_history hx hy hi hj
  exact ⟨_,_,norm_pos _ _,norm_pos _ _,h1,h2,h3,h4⟩

theorem binary_extremal (g : Endpoint n (n+1) t) (h : Binary G) (H : G.Limit a)
    (hd : (minpoly ℚ a).natDegree = n+1)
    (hi : Fintype.card I = n+1) (hj : Fintype.card J = n+1) :
    t ≤ a ∧ a ≤ 1-t ∧ (a=t → Table G n) ∧ (a=1-t → Table (dual G) n) := by
  have hn := g.size.1
  have ha : a ≠ 0 := by
    intro hzero
    subst a
    simp at hd
    omega
  exact binary_bounds g h (limit_equalizers ha H (hd.trans hi.symm) (hd.trans hj.symm)) hd hi hj

end Graviterra.Spectral

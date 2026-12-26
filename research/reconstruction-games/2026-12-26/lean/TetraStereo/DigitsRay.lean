module
public import TetraStereo.DigitsOptimal
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]


def Rays (s : Set (ℕ × M)) := ∃ p L : ℕ, 0 < p ∧
  ∀ z ∈ s, L ≤ z.1 → ∃ d : ℕ × M, d.1 = p ∧ ∀ k : ℕ, z + k • d ∈ s

theorem linear_rays {s : Set (ℕ × M)} (h : IsLinearSet s) : Rays s := by
  obtain ⟨a,n,f,rfl⟩ := isLinearSet_iff_exists_fin_addMonoidHom.mp h
  by_cases h : ∃ u, 0 < (f u).1
  · obtain ⟨u,hu⟩ := h
    refine ⟨_,0,hu,?_⟩
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩ _
    refine ⟨f u,rfl,fun k => ⟨f (v+k • u),⟨_,rfl⟩,?_⟩⟩
    rw [map_add,map_nsmul]
    simp only [vadd_eq_add,add_assoc]
  push Not at h
  refine ⟨1,a.1+1,by decide,?_⟩
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩ hv
  have H := h v
  change a.1+1 ≤ a.1+(f v).1 at hv
  omega

theorem Rays.union {s r : Set (ℕ × M)} (hs : Rays s) (hr : Rays r) : Rays (s ∪ r) := by
  obtain ⟨p,N,hp,u⟩ := hs
  obtain ⟨q,L,hq,v⟩ := hr
  refine ⟨p*q,max N L,by positivity,?_⟩
  rintro z (h|h) hz
  · obtain ⟨d,hd,g⟩ := u z h (by omega)
    exact ⟨q • d,by simp [hd,mul_comm],fun k => Or.inl (by rw [← mul_smul];exact g _)⟩
  · obtain ⟨d,hd,g⟩ := v z h (by omega)
    exact ⟨p • d,by simp [hd],fun k => Or.inr (by rw [← mul_smul];exact g _)⟩

theorem rays {s : Set (ℕ × M)} (h : IsSemilinearSet s) : Rays s := by
  obtain ⟨F,hF,rfl⟩ := isSemilinearSet_iff.mp h
  clear h
  induction F using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,by simp⟩
  | insert s F _ ih =>
    rw [coe_insert, Set.sUnion_insert]
    exact (linear_rays (hF _ (mem_insert_self _ _))).union
      (ih (fun t ht => hF _ (mem_insert_of_mem ht)))

end Graviterra.Capped.Digits

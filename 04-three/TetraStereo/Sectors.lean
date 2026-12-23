module
public import TetraStereo.SectorCases

/-!
# Graviterra · No placement of three further exposed contacts
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Frontier
open SectorRow
variable {I D : Type} {w : I → D → ℕ} {X Y Z R S T : I}

private theorem Placed.second (r : Placed w R X Y Z) : Placed w R Y X Z := by
  rcases r with a|a|a <;> obtain ⟨a⟩ := a
  · exact .inr (.inl ⟨a⟩)
  · exact .inl ⟨a⟩
  · exact .inr (.inr ⟨a.swap⟩)

private theorem Placed.third (r : Placed w R X Y Z) : Placed w R Z X Y := by
  rcases r with a|a|a <;> obtain ⟨a⟩ := a
  · exact .inr (.inl ⟨a.swap⟩)
  · exact .inr (.inr ⟨a.swap⟩)
  · exact .inl ⟨a⟩

private theorem sectorsFirst (law : SectorLaw w) (dis : [X,Y,Z,R,S,T].Nodup)
    (r : SectorRow w R X Y Z) (s : Placed w S X Y Z) (t : Placed w T X Y Z) : False := by
  rcases s with s|s|s <;> obtain ⟨s⟩ := s <;> rcases t with t|t|t <;> obtain ⟨t⟩ := t
  · exact together law dis r s t
  · exact mixed law dis r s t
  · exact mixed law (by simp at dis ⊢; grind) r.swap s.swap t
  · exact mixed law (by simp at dis ⊢; grind) r t s
  · exact mixed law (by simp at dis ⊢; grind) s t r
  · exact separate law dis r s t
  · exact mixed law (by simp at dis ⊢; grind) r.swap t.swap s
  · exact separate law (by simp at dis ⊢; grind) r t s
  · exact mixed law (by simp at dis ⊢; grind) s t r.swap

/-- A triple of contacts with the stated determinant coordinate bounds cannot
admit three further contacts under the four-contact circuit law. -/
theorem sectors (law : SectorLaw w) (X Y Z R S T : I) (dis : [X,Y,Z,R,S,T].Nodup)
    (r : Placed w R X Y Z) (s : Placed w S X Y Z) (t : Placed w T X Y Z) : False := by
  rcases r with r|r|r <;> obtain ⟨r⟩ := r
  · exact sectorsFirst law dis r s t
  · exact sectorsFirst law (by simp at dis ⊢; grind) r s.second t.second
  · exact sectorsFirst law (by simp at dis ⊢; grind) r s.third t.third

#print axioms sectors
end Graviterra.Frontier
end

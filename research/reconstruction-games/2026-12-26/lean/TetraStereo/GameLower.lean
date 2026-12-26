module
public import TetraStereo.GameOptimal

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

namespace Game
variable {G : Game I J} {α : ℝ}
def live (G : Game I J) := {i : I // ∃ j, G.loop i j}
instance (G : Game I J) : Fintype G.live := inferInstanceAs (Fintype {i : I // ∃ j, G.loop i j})

theorem live_bound [Nonempty I] (H : G.Equalizers α) :
    (minpoly ℚ α).natDegree ≤ Fintype.card G.live + 1 := by
  obtain ⟨x,y,hx,hy⟩ := H
  have hr (i : I) : linQ G.A y i = α * linQ G.Q y i := by
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hy.2.2 i]
    exact sum_congr rfl fun j _ => by rw [gap_lin]; ring
  have hl (j : J) : linQ (fun j i => G.A i j) x j = α * linQ (fun j i => G.Q i j) x j := by
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hx.2.2 j]
    exact sum_congr rfl fun i _ => by rw [gap_lin]; ring
  have he : 0 < ∑ i, x i * linQ G.Q y i := by
    refine sum_pos (fun i _ => mul_pos (hx.1 i) ?_) univ_nonempty
    obtain ⟨j,hj⟩ := hy.2.1 i
    refine sum_pos' (fun j _ => ?_) ⟨j,mem_univ _,?_⟩
    · simp only [Q]; split <;> simp [(hy.1 _).le]
    · simp [Q,hj,hy.1]
  have hd := pencil_degree α G.A G.Q x y hr hl he.ne'
  let f : Option G.live → ℝ
    | none => ∑ j, y j
    | some i => linQ G.Q y i.val
  let := Module.Finite.span_of_finite ℚ (Set.finite_range f)
  have hU : ∀ i, linQ G.Q y i ∈ Submodule.span ℚ (Set.range f) := by
    intro i
    apply Submodule.subset_span
    by_cases hi : ∃ j, G.loop i j
    · exact ⟨some ⟨i,hi⟩,rfl⟩
    · push Not at hi
      exact ⟨none,by simp [f,linQ,Q,hi]⟩
  exact (hd _ hU).2.trans (by simpa using span_count f)

def flip (G : Game I J) : Game J I where
  loop j i := G.loop i j
  reward j i := G.reward i j

theorem swap (H : G.Equalizers α) : G.flip.Equalizers α := by
  obtain ⟨x,y,hx,hy⟩ := H
  exact ⟨y,x,hy,hx⟩

theorem two_obstruction [Nonempty I] (ha : Irrational α) (H : G.Equalizers α) :
    3 ≤ Fintype.card I := by
  have H' := H
  obtain ⟨hα,_⟩ := equalizers_degree G H
  have hd := (minpoly.two_le_natDegree_iff hα.isIntegral).mpr ha
  have hb := live_bound H'
  have hpos : Nonempty G.live := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨i,j,hj⟩⟩ := hpos
  obtain ⟨x,_,hx,_⟩ := H
  obtain ⟨k,hk⟩ := hx.2.1 j
  have e : i ≠ k := fun he => hk (he ▸ hj)
  by_contra ht
  have eq := hx.2.2 j
  rw [sum_eq_single k] at eq
  · have hn := (mul_eq_zero.mp eq).resolve_left (hx.1 k).ne'
    simp only [gap,ite_eq_right hk,sub_eq_zero] at hn
    exact ha ⟨G.reward k j,hn⟩
  · intro l _ hl
    by_cases h : l = i
    · simp [gap,h,hj]
    · have he : ({l,i,k} : Finset I).card ≤ Fintype.card I := card_le_univ _
      simp [h,hl,e] at he
      omega
  · simp

theorem lower [Nonempty I] [Nonempty J] (ha : Irrational α) (H : G.Equalizers α) :
    max 3 (minpoly ℚ α).natDegree ≤ min (Fintype.card I) (Fintype.card J) := by
  obtain ⟨_,hi,hj⟩ := equalizers_degree G H
  exact le_min (max_le (two_obstruction ha H) hi) (max_le (two_obstruction ha (swap H)) hj)

end Game
end Graviterra.Absorption


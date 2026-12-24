module
public import TetraStereo.Height
public import TetraStereo.CountSlice
public import TetraStereo.Transform
public import TetraStereo.IntegralAttainment

@[expose] public section
/-!
# Graviterra · Removing exactly the excess rays
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Sweep
open Finset Filter Module Graviterra.Capacity Graviterra.Facets
open scoped Classical
variable {D : Finset ℕ} {n d : ℕ} {b : ℕ → ↥D → ℤ} {j : ↥D}
set_option maxHeartbeats 1400000


theorem trim {k : ℕ} (hk : 0 < k) (hn : d+1 ≤ n)
    (a : ℕ → Fin (d+1) → ℤ)
    (gp : ∀ U ⊆ range n, U.card = d+1 → ∀ x, (∀ i ∈ U, value a x i = 0) → x = 0)
    (V : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ V ↔ S ⊆ range n ∧ S.card = d ∧ valid a n S)
    (excess : k < V.card) (sub : D ⊆ range n) (card : D.card = d+1)
    (room : V.card - k ≤ (V.filter (· ⊆ D)).card) :
    ∃ (j : ↥D) (A : Finset (Rest j → ℝ)) (H : (Rest j → ℕ) → ℝ) (E : Finset (Rest j → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧ (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ i, 0 < w i) ∧
      CompletePanel H E ∧ E.card ≤ n ∧ (∀ a ∈ A, ∀ t, ∃ q : ℚ, a t = q) := by
  obtain ⟨b,diag,off,_,gp',valid'⟩ := transform a gp D sub card
  obtain ⟨T,Tsub,Tcard⟩ := exists_subset_card_eq room
  have inc : T ⊆ V := Tsub.trans (filter_subset _ _)
  have good (S) (hs : S ∈ T) : S ⊆ D ∧ validD b n S :=
    ⟨(mem_filter.mp (Tsub hs)).2,(valid' S).mp ((spec S).mp (inc hs)).2.2⟩
  obtain ⟨U,hU⟩ := card_pos.mp (show 0 < T.card by omega)
  have sz := ((spec U).mp (inc hU)).2.1
  obtain ⟨j,rfl⟩ := absentIndex (good U hU).1 (by omega) (by omega)
  obtain ⟨w,low,ok,high⟩ := slopes sub diag off (fun S h => (good S h).2) hU
  have keep (S : Finset ℕ) :
      S ∈ V \ T ↔ S ⊆ range n ∧ S.card = d ∧ ∃ s, elev j w s = 1 ∧
        (∀ i ∈ S, valD b s i = 0) ∧ ∀ i ∈ range n, i ∉ S → 0 < valD b s i := by
    simp only [Finset.mem_sdiff,spec,valid']
    constructor
    · rintro ⟨⟨hs,cs,s,hz,hp⟩,kept⟩
      let c := (elev j w s)⁻¹
      have pos := (height_iff sub card diag off good hU low high hs cs hz hp).mpr kept
      have scale (i) : valD b (c • s) i = c * valD b s i := by
        simp only [valD,Pi.smul_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      refine ⟨hs,cs,c • s,?_,fun i hi => by rw [scale,hz i hi,mul_zero],?_⟩
      · rw [elev_scale,inv_mul_cancel₀ pos.ne']
      intro i hi out
      rw [scale]
      exact mul_pos (inv_pos.mpr pos) (hp _ hi out)
    rintro ⟨hs,cs,s,h,hz,hp⟩
    exact ⟨⟨hs,cs,s,hz,hp⟩,(height_iff sub card diag off good hU low high hs cs hz hp).mp
      (by rw [h];exact zero_lt_one)⟩
  obtain ⟨A,szA,vert⟩ := count_slice card hn gp' ok (V \ T) keep
  rw [card_sdiff_of_subset inc] at szA
  have ne : A.Nonempty := card_pos.mp (by omega)
  let r := chartRow b j w
  let E := (range n).image r
  have axes (t : Rest j) : coord t ∈ E :=
    mem_image.mpr ⟨t.val.val,sub t.val.property,rest_row diag off w t⟩
  obtain ⟨G,e⟩ := region_words n r (rhs b j)
  have rat : ∀ a ∈ A, ∀ t, ∃ q : ℚ, a t = q := by
    intro x hx
    have vx : x ∈ (region n r (rhs b j)).extremePoints ℝ := by rw [← vert];exact hx
    exact rational_profile (fun i _ => ⟨-(b i j : ℚ),by simp [rhs]⟩) vx
  rw [e] at vert
  obtain ⟨H,data,strict,full⟩ := attainment G E A ne axes vert
  exact ⟨j,A,H,E,by omega,data,strict,full,card_image_le.trans (by rw [card_range]),rat⟩

#print axioms trim

end Graviterra.Sweep
end


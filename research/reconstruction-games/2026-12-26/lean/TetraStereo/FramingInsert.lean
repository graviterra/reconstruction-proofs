module
public import TetraStereo.FramingPriority
/-! # Graviterra · Extending a prescribed strict order with extra labels

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable {A J : Type*} [Fintype J] {M R : ℤ}

theorem insert (r : A → ℤ) (e : J → A) (y : J → ℤ) (hr : ∀ a, |r a| ≤ R)
    (hy : ∀ j, |y j| ≤ M) (hm : 0 < M) (hR : 0 < R)
    (hg : Function.Injective (fun j => r (e j)))
    (ho : ∀ i j, r (e i) < r (e j) → y i < y j) :
    ∃ Y : A → ℤ, (∀ a b, r a < r b → Y a < Y b) ∧
      (∀ i, Y (e i) = (2*R+1)*y i) ∧ ∀ a, |Y a| ≤ (4*R+1)*M := by
  let S := fun a => univ.filter fun j => r (e j) ≤ r a
  let z := fun j => (2*R+1)*y j-r (e j)
  let L := (2*R+1)*M
  let t := fun a => Insert.insert (-L-R) ((S a).image z)
  have ht (a) : (t a).Nonempty := ⟨_,mem_insert_self ..⟩
  have lo (a) : -L-R ≤ (t a).max' (ht a) :=
    le_max' _ _ (mem_insert_self ..)
  have bounds (j) : -L-R ≤ z j ∧ z j ≤ L+R := by
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hy j)).1 (by omega : 0 ≤ 2*R+1)
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hy j)).2 (by omega : 0 ≤ 2*R+1)
    unfold z L
    constructor <;> linarith [abs_le.mp (hr (e j))]
  refine ⟨fun a => r a+(t a).max' (ht a),fun a b h => ?_,fun i => ?_,fun a => ?_⟩
  · apply add_lt_add_of_lt_of_le h
    apply le_max'
    have eS : S a ⊆ S b := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hi).2 h.le⟩
    have E : t a ⊆ t b := insert_subset_insert _ (image_mono z eS)
    exact E (max'_mem _ _)
  · have e₁ : (t (e i)).max' (ht (e i)) = z i := by
      apply le_antisymm
      · apply max'_le
        intro b hb
        rcases mem_insert.mp hb with rfl|hb
        · exact (bounds i).1
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
        rcases (mem_filter.mp hj).2.lt_or_eq with h|h
        · have H := mul_le_mul_of_nonneg_left (show y j+1 ≤ y i from ho j i h)
            (by omega : 0 ≤ 2*R+1)
          unfold z
          linarith [abs_le.mp (hr (e j)),abs_le.mp (hr (e i))]
        · rw [hg h]
      · apply le_max'
        exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩,rfl⟩)
    simp only [e₁];unfold z;ring
  · have up : (t a).max' (ht a) ≤ L+R := by
      apply max'_le
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · unfold L;nlinarith
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact (bounds j).2
    have h := lo a
    unfold L at h up
    rw [abs_le];constructor <;> nlinarith [abs_le.mp (hr a),show 1 ≤ M from hm]

end Graviterra.Isolation.Framing

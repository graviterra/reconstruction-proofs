module
public import TetraStereo.SpareMoment

/-!
# Graviterra · Clearing denominators in the spare-capacity construction
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

All profiles can be multiplied by one positive integer. Dividing the
dual by the same factor preserves every active word and extremality.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Facets
open Finset Capacity Cyclic
open scoped Classical
variable {D : Type} [Fintype D] {d k : ℕ}

namespace Spare

omit [Fintype D] in
lemma rational (e : D ≃ Fin d) (t : ℕ) (j : D) :
    ∃ q : ℚ, (q:ℝ) = profile e t j := by
  let B := (range d).erase (e j).val
  refine ⟨2 - (∏ i ∈ B, (((e j).val:ℚ) - i))⁻¹ * (∏ i ∈ B, ((t:ℚ)-i)) /
    (∏ i ∈ range d, ((t:ℚ)-i)),?_⟩
  simp [profile,ell,omitAt,g,B,Polynomial.eval_prod]

lemma integral (e : D ≃ Fin d) (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ family e k, ∀ j, ∃ n : ℕ, r * x j = n := by
  let I := ↥(family e k) × D
  have get (p : I) : ∃ q : ℚ, (q:ℝ) = p.1.val p.2 := by
    obtain ⟨⟨x,hx⟩,i⟩ := p
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact rational _ _ _
  choose q hq using get
  let c : I → ℕ := fun i => (q i).den
  have pos : 0 < ∏ i, c i := prod_pos (fun _ _ => Rat.den_pos _)
  refine ⟨↑(∏ i, c i),Nat.cast_pos.mpr pos,?_⟩
  intro x hx j
  let i : I := (⟨x,hx⟩,j)
  have den : c i ∣ ∏ i, c i := dvd_prod_of_mem c (mem_univ i)
  obtain ⟨m,eq⟩ := den
  have plus : 0 < x j := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    exact sub_pos.mpr ((ell_bound (e j) (Nat.le_add_right _ l)).trans_lt (by norm_num))
  have same : (q i : ℝ) = x j := hq i
  have a : ((q i).num : ℝ) = (c i:ℝ) * x j := by
    rw [Rat.cast_def,div_eq_iff (by exact_mod_cast (q i).den_pos.ne')] at same
    exact same.trans (mul_comm _ _)
  refine ⟨m * (q i).num.natAbs,?_⟩
  rw [eq,Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast (R:=ℝ) (q i).num.natAbs,
    Int.natCast_natAbs,Int.cast_abs,a,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) plus.le)]
  ring

lemma scale_dual (A : Finset (D → ℝ)) {c : ℝ} (pos : 0 < c) (x : D → ℝ) :
    x ∈ Polar.dual (A.image (fun a => c • a)) 0 ↔ c • x ∈ Polar.dual A 0 := by
  have eq (a : D → ℝ) : Polar.pair (c • a - 0) x = Polar.pair (a - 0) (c • x) := by
    rw [sub_zero,sub_zero]
    apply sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · intro h
    refine ⟨fun i => mul_nonneg pos.le (h.1 i),fun a ha => ?_⟩
    rw [← eq]
    exact h.2 _ (mem_image_of_mem _ ha)
  intro h
  refine ⟨fun i => nonneg_of_mul_nonneg_right (h.1 i) pos,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  rw [eq]
  exact h.2 b hb

lemma scale_vertex (A : Finset (D → ℝ)) {c : ℝ} (pos : 0 < c) (x : D → ℝ)
    (hx : x ∈ (Polar.dual A 0).extremePoints ℝ) :
    c⁻¹ • x ∈ (Polar.dual (A.image (fun a => c • a)) 0).extremePoints ℝ := by
  refine ⟨(scale_dual A pos _).mpr (by rw [smul_inv_smul₀ pos.ne']; exact hx.1),?_⟩
  rintro y hy z hz ⟨a,b,pa,pb,ab,e⟩
  have same : c • y = x := by
    apply hx.2 ((scale_dual A pos _).mp hy) ((scale_dual A pos _).mp hz)
    refine ⟨a,b,pa,pb,ab,?_⟩
    rw [smul_comm a c,smul_comm b c,← smul_add,e,smul_inv_smul₀ pos.ne']
  rw [← same,inv_smul_smul₀ pos.ne']

end Spare

open Spare Cyclic Capacity

theorem attain_integral (D : Type) [Fintype D] [Nontrivial D] (k : ℕ) (hk : 0 < k) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (V : Finset (D → ℝ)),
      A.card ≤ k ∧ (∀ a ∈ A, ∀ j, 0 < a j) ∧ covers H Set.univ A ∧
      V.card = F (Fintype.card D) (k+Fintype.card D) ∧
      (V : Set _) ⊆ (Polar.dual A 0).extremePoints ℝ ∧
      (∀ v ∈ V, v ≠ 0 → ∃ p : D → ℕ, p ≠ 0 ∧ v = Polar.scaled H 0 p) ∧
      ∀ a ∈ A, ∀ j, ∃ n : ℕ, a j = n := by
  let d := Fintype.card D
  have hd : 2 ≤ d := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  let e := Fintype.equivFin D
  let A := family e k
  have ne : A.Nonempty := (show (range k).Nonempty from ⟨0,mem_range.mpr hk⟩).image _
  choose a mem top using fun w : D → ℕ => exists_max_image A (fun x => eval x w) ne
  let H := fun w => eval (a w) w
  have data : covers H Set.univ A := ⟨fun x hx w _ => top w x hx,fun w _ => ⟨_,mem w,rfl⟩⟩
  have large : 1 ≤ F d (k+d) := le_trans (by omega) (count_lower hd (by omega))
  let I := Fin (F d (k+d) - 1)
  obtain ⟨R,inj,size,sub,omitFirst,par⟩ :=
    patterns (I := I) d (k+d) hd (by omega) (by rw [Fintype.card_fin];omega)
  choose x vertex roots nz words using fun i =>
    Spare.realize e (size i) (sub i) (omitFirst i) (par i) data
  have distinct : Function.Injective x := by
    intro i j eq
    apply inj
    ext t
    rw [← roots i,eq,roots j]
  have out : (0 : D → ℝ) ∉ univ.image x := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact nz i hi
  obtain ⟨c,pos,int⟩ := integral e k
  let B := A.image fun a => c • a
  let G := fun w => c * H w
  let U := insert 0 (univ.image x)
  let V := U.image fun v => c⁻¹ • v
  have sizeU : U.card = F d (k+d) := by
    unfold U
    rw [card_insert_of_notMem out,card_image_of_injective _ distinct,card_univ,Fintype.card_fin]
    exact Nat.sub_add_cancel large
  have sizeA : A.card ≤ k := card_image_le.trans (card_range _).le
  have injective : Function.Injective (fun v : D → ℝ => c⁻¹ • v) := by
    intro u v h
    simpa only [smul_inv_smul₀ pos.ne'] using congrArg (fun w : D → ℝ => c • w) h
  have ev (u : D → ℝ) (w : D → ℕ) : eval (c • u) w = c * eval u w := by
    simp only [eval,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  refine ⟨B,G,V,card_image_le.trans sizeA,?_,?_,?_,?_,?_,?_⟩
  · intro z hz j
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mul_pos pos (sub_pos.mpr ((ell_bound (e j) (Nat.le_add_right _ i)).trans_lt (by norm_num)))
  · constructor
    · intro u hu w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      rw [ev]
      exact mul_le_mul_of_nonneg_left (data.1 _ hv _ hw) pos.le
    intro w hw
    obtain ⟨v,hv,h⟩ := data.2 w hw
    exact ⟨c • v,mem_image_of_mem (fun v : D → ℝ => c • v) hv,by rw [ev,h]⟩
  · exact (card_image_of_injective _ injective).trans sizeU
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    apply scale_vertex A pos
    rcases mem_insert.mp hv with rfl|h
    · exact Polar.origin _ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact vertex i
  · intro z hz ne
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have nv : v ≠ 0 := fun he => ne (by rw [he,smul_zero])
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_insert.mp hv).resolve_left nv)
    obtain ⟨w,hw,equal⟩ := words i
    refine ⟨w,hw,?_⟩
    rw [equal]
    ext j
    simp [Polar.scaled,G,eval,div_eq_mul_inv]
    ring
  intro z hz j
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact int v hv j

end Graviterra.Facets
end

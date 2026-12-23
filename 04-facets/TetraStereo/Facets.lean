module
public import TetraStereo.Faces

@[expose] public section
/-!
# Graviterra · Counting the indispensable facets
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Facets
open Finset
open Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 900000

def Essential (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  CompletePanel H E ∧ ∀ p ∈ E, ¬CompletePanel H (E.erase p)

theorem reduce (rep : CompletePanel H E) :
    ∃ B : Finset (D → ℕ), B ⊆ E ∧ Essential H B := by
  let s := E.powerset.filter (CompletePanel H)
  obtain ⟨B,hB,minimal⟩ := exists_min_image s card
    ⟨E,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl E),rep⟩⟩
  have sub := mem_powerset.mp (mem_filter.mp hB).1
  refine ⟨B,sub,(mem_filter.mp hB).2,?_⟩
  intro p hp h
  exact (card_erase_lt_of_mem hp).not_ge (minimal _
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),h⟩))

lemma witness (data : covers H Set.univ A) (rep : Essential H E)
    {p : D → ℕ} (hp : p ∈ E) :
    p ≠ 0 ∧ ∃ y ∈ Cut H p, ∀ w ∈ E, w ≠ p → w ≠ 0 → eval y w < H w := by
  have fail := rep.2 _ hp
  unfold CompletePanel at fail
  push Not at fail
  obtain ⟨x,other,v,bad⟩ := fail
  have viol : H p < eval x p := by
    by_contra! le
    apply bad.not_ge
    apply rep.1 x
    intro w hw
    by_cases h : w = p
    · rwa [h]
    exact other w (mem_erase.mpr ⟨h,hw⟩)
  have pn : p ≠ 0 := by
    rintro rfl
    obtain ⟨a,_,e⟩ := data.2 0 trivial
    rw [←e] at viol
    simp [eval] at viol
  obtain ⟨z,zp,zl⟩ := inner data
  have lt := zl p pn
  let t := (H p - eval z p)/(eval x p - eval z p)
  have pos : 0 < eval x p - eval z p := sub_pos.mpr (lt.trans viol)
  have tp : 0 < t := div_pos (sub_pos.mpr lt) pos
  have tl : t < 1 := (div_lt_one pos).mpr (by linarith)
  have eq : eval (along x z t) p = H p := by
    have tc : t * (eval x p - eval z p) = H p - eval z p := div_mul_cancel₀ _ pos.ne'
    rw [linear]
    linarith
  have lo (w) (hw : w ∈ E) (ne : w ≠ p) (nz : w ≠ 0) : eval (along x z t) w < H w := by
    rw [linear]
    linarith only [mul_le_mul_of_nonneg_left (other w (mem_erase.mpr ⟨ne,hw⟩)) tp.le,
      mul_lt_mul_of_pos_left (zl w nz) (sub_pos.mpr tl)]
  refine ⟨pn,_,⟨rep.1 _ ?_,eq⟩,lo⟩
  intro w hw
  by_cases e : w = p
  · subst w; exact eq.le
  by_cases h : w = 0
  · subst w
    have := zp 0
    simpa [eval] using this
  exact (lo w hw e h).le

theorem indexed (data : covers H Set.univ A) (rep : Essential H E)
    {S : Set (D → ℝ)} :
    Facet H S ↔ ∃ p ∈ E, S = Cut H p := by
  constructor
  · intro h
    obtain ⟨p,hp,sub⟩ := covered rep.1 h.1
    exact ⟨p,hp,h.2 _ (cut_proper data (witness data rep hp).1) sub⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨nz,y,hy,lo⟩ := witness data rep hp
  refine ⟨cut_proper data nz,?_⟩
  intro T ht sub
  obtain ⟨v,hv,inc⟩ := covered rep.1 ht
  have vp : v = p := by
    by_contra ne
    exact (lo v hv ne (witness data rep hv).1).ne (inc (sub hy)).2
  subst v
  exact Set.Subset.antisymm sub inc

theorem finite_facets (data : covers H Set.univ A) (rep : Essential H E) :
    {S | Facet H S}.Finite ∧ {S | Facet H S}.ncard = E.card := by
  have inj : Set.InjOn (Cut H) (↑E : Set (D → ℕ)) := by
    intro p hp v hv eq
    obtain ⟨_,y,hy,lo⟩ := witness data rep hp
    by_contra ne
    rw [eq] at hy
    exact (lo v hv (Ne.symm ne) (witness data rep hv).1).ne hy.2
  have ex : {S | Facet H S} = Cut H '' (↑E : Set (D → ℕ)) := by
    ext S
    exact (indexed data rep).trans (by simp [Set.mem_image,eq_comm])
  rw [ex]
  exact ⟨E.finite_toSet.image _, by rw [inj.ncard_image, Set.ncard_coe_finset]⟩

theorem facet_cost [Nontrivial D] [DecidableEq D] {m : ℕ}
    (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (rep : ∃ B : Finset (D → ℕ), CompletePanel H B) (n : ℕ) :
    (∃ E : Finset (D → ℕ), E.card ≤ n ∧ Determines H m E) ↔
      {S | Facet H S}.ncard + A.card ≤ n := by
  rw [sharp room data ha]
  constructor
  · rintro ⟨F,b,can⟩
    obtain ⟨B,sub,minimal⟩ := reduce can
    rw [(finite_facets data minimal).2]
    exact (Nat.add_le_add_right (card_le_card sub) _).trans b
  obtain ⟨F,can⟩ := rep
  obtain ⟨B,_,minimal⟩ := reduce can
  rw [(finite_facets data minimal).2]
  exact fun h => ⟨B,h,minimal.1⟩

theorem all_facets (data : covers H Set.univ A) (rep : ∃ B, CompletePanel H B) :
    CompletePanel H E ↔ ∀ S, Facet H S → ∃ p ∈ E, S = Cut H p := by
  constructor
  · intro full S h
    obtain ⟨B,sub,minimal⟩ := reduce full
    obtain ⟨p,hp,e⟩ := (indexed data minimal).mp h
    exact ⟨p,sub hp,e⟩
  intro all x hx v
  by_contra! bad
  obtain ⟨B,hb⟩ := rep
  obtain ⟨F,_,hf⟩ := reduce hb
  obtain ⟨z,zP,innerZ⟩ := inner data
  have gap (p) (hp : p ∈ F) : 0 < H p - eval z p :=
    sub_pos.mpr (innerZ p (witness data hf hp).1)
  obtain ⟨w,hw,viol⟩ : ∃ w ∈ F, H w < eval x w := by
    by_contra! h
    exact bad.not_ge (hf.1 _ h v)
  let r := fun p => (eval x p - eval z p)/(H p - eval z p)
  obtain ⟨p,hp,best⟩ := exists_max_image F r ⟨w,hw⟩
  have big : 1 < r p := lt_of_lt_of_le ((one_lt_div (gap w hw)).mpr (by linarith)) (best w hw)
  have rp := zero_lt_one.trans big
  let y := along x z (r p)⁻¹
  have form (k) : eval y k = (eval x k - eval z k) / r p + eval z k := by
    unfold y
    rw [linear,div_eq_mul_inv]
    ring
  have inP : y ∈ P H := by
    apply hf.1
    intro k hk
    rw [form,←le_sub_iff_add_le,div_le_iff₀ rp,mul_comm]
    exact (div_le_iff₀ (gap k hk)).mp (best k hk)
  have eq : eval y p = H p := by
    rw [form,←eq_sub_iff_add_eq,div_eq_iff rp.ne',mul_comm]
    exact ((div_eq_iff (gap p hp).ne').mp (rfl : r p = r p))
  have facet := (indexed data hf (S:=Cut H p)).mpr ⟨p,hp,rfl⟩
  obtain ⟨u,hu,e⟩ := all _ facet
  have nz : u ≠ 0 := by
    rintro rfl
    have := (show z ∈ Cut H p from by
      rw [e]
      obtain ⟨a,ha,a0⟩ := data.2 0 trivial
      exact ⟨zP,by rw [←a0];simp [eval]⟩)
    exact (innerZ _ (witness data hf hp).1).ne this.2
  have active : y ∈ Cut H p := ⟨inP,eq⟩
  rw [e] at active
  have lo := innerZ u nz
  have tight := active.2
  rw [form,←eq_sub_iff_add_eq,div_eq_iff rp.ne'] at tight
  have h := mul_lt_mul_of_pos_left big (sub_pos.mpr lo)
  linarith [hx u hu]

#print axioms all_facets
#print axioms facet_cost
end Graviterra.Facets


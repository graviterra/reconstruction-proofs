module
public import TetraStereo.SpectralDensity

/-! # Graviterra. The directed path and the exceptional loop -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : I → Finset I} {z : ℂ} {v : I → ℂ} {n : ℕ} {t : ℝ}

def Shape (E : I → Finset I) (n l : ℕ) : Prop :=
  ∃ p : I ≃ Fin (n+1), ∀ i j, j ∈ E i ↔
    ((p i).val < l ∧ (p j).val+1 = (p i).val) ∨ (l ≤ (p i).val ∧ j=i)

def delta (z : ℂ) (v : I → ℂ) (i : I) := (z+1)*v i - ∑ j, v j

omit [DecidableEq I] in
theorem eigen_step (h : Eigen E z v) (hr : ∀ i, (E i).card ≤ 1) (i : I) :
    (E i = ∅ ∧ (-z)*delta z v i = -∑ j, v j) ∨
      ∃ j, E i = {j} ∧ (-z)*delta z v i = delta z v j := by
  have hi := h.eq i
  by_cases he : E i = ∅
  · rw [he,sum_empty,sub_zero] at hi
    left
    refine ⟨he,?_⟩
    unfold delta
    linear_combination -(z+1)*hi
  · have he' : (E i).card = 1 := by
      have hc := hr i
      have hn := card_pos.mpr (ne_empty_iff_nonempty.mp he)
      omega
    obtain ⟨j,hj⟩ := card_eq_one.mp he'
    rw [hj,sum_singleton] at hi
    right
    refine ⟨j,hj,?_⟩
    unfold delta
    linear_combination -(z+1)*hi

omit [DecidableEq I] in
theorem delta_codes (h : Eigen E z v) (hr : ∀ i, (E i).card ≤ 1) (hz : 1 < ‖z‖) :
    ∀ i, delta z v i ≠ 0 → ∃ k : ℕ, 0 < k ∧ (-z)^k * delta z v i = -∑ j, v j := by
  classical
  let good := fun i => ∃ k : ℕ, 0 < k ∧ (-z)^k * delta z v i = -∑ j, v j
  let bad := univ.filter fun i => delta z v i ≠ 0 ∧ ¬good i
  intro i hi
  by_contra hh
  have hb : bad.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hh⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image bad (fun j => ‖delta z v j‖) hb
  obtain ⟨hk',hn⟩ := (mem_filter.mp hk).2
  rcases eigen_step h hr k with ⟨_,he⟩|⟨j,_,he⟩
  · exact hn ⟨1,by decide,by rwa [pow_one]⟩
  have hlt : ‖delta z v k‖ < ‖delta z v j‖ := by
    rw [←he,norm_mul,norm_neg]
    exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hk') hz
  apply hlt.not_ge (hmax j _)
  refine mem_filter.mpr ⟨mem_univ _,norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt),?_⟩
  rintro ⟨m,_,hm⟩
  exact hn ⟨m+1,by omega,by rw [pow_succ,mul_assoc,he,hm]⟩

omit [DecidableEq I] in
theorem code_unique (hz : 1 < ‖z‖) {d : ℂ} (hd : d ≠ 0) {k l : ℕ}
    (h : (-z)^k*d = (-z)^l*d) : k=l := by
  have hh := congrArg norm (mul_right_cancel₀ hd h)
  simp only [norm_pow,norm_neg] at hh
  exact (pow_right_strictMono₀ hz).injective hh

structure Code (E : I → Finset I) (u : I → ℕ) : Prop where
  inj : Function.Injective u
  row (i j : I) : j ∈ E i ↔ (u i = 0 ∧ j = i) ∨ (u i ≥ 2 ∧ u j + 1 = u i)
  pred (i : I) : 2 ≤ u i → ∃ j, u j + 1 = u i

theorem code_exists (h : Eigen E z v) (hr : ∀ i, (E i).card ≤ 1)
    (hz : 1 < ‖z‖) (hd : (minpoly ℚ z).natDegree = Fintype.card I) : ∃ u, Code E u := by
  have hn := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1).trans hz)
  have ho : z+1 ≠ 0 := by
    intro hh
    rw [eq_neg_of_add_eq_zero_left hh,norm_neg,norm_one] at hz
    exact lt_irrefl _ hz
  have hi : Function.Injective (delta z v) := by
    intro i j he
    exact (h.li hn hd).injective (mul_left_cancel₀ ho (sub_left_inj.mp he))
  have hcodes (i : I) : ∃ k : ℕ, (k = 0 ↔ delta z v i = 0) ∧
      (0 < k → (-z)^k * delta z v i = -∑ j, v j) := by
    by_cases he : delta z v i = 0
    · exact ⟨0,by simp [he],by simp⟩
    obtain ⟨k,hk,hv⟩ := delta_codes h hr hz i he
    exact ⟨k,by simp [he,hk.ne'],fun _ => hv⟩
  choose u hu hv using hcodes
  have hu' (i : I) : 0 < u i ↔ delta z v i ≠ 0 := by exact Nat.pos_iff_ne_zero.trans (not_congr (hu i))
  have hinj : Function.Injective u := by
    intro i j he
    apply hi
    by_cases hn' : u i = 0
    · exact ((hu i).mp hn').trans ((hu j).mp (he ▸ hn')).symm
    · have hp : 0 < u i := Nat.pos_of_ne_zero hn'
      have hvj := hv j (he ▸ hp)
      rw [← he] at hvj
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr hn)) ((hv i hp).trans hvj.symm)
  have hstep (i : I) :
      (E i = ∅ ∧ u i = 1) ∨ (E i = {i} ∧ u i = 0) ∨
      ∃ j, E i = {j} ∧ 2 ≤ u i ∧ u j+1=u i := by
    rcases eigen_step h hr i with ⟨he,hd'⟩ | ⟨j,he,hd'⟩
    · have hdi : delta z v i ≠ 0 := by
        have e := h.eq i
        rw [he,sum_empty,sub_zero] at e
        rw [delta,←e,add_mul,one_mul,add_sub_cancel_left]
        exact (h.li hn hd).ne_zero i
      left
      exact ⟨he,code_unique hz hdi ((hv i ((hu' i).mpr hdi)).trans (by rw [pow_one,hd']))⟩
    by_cases hdi : delta z v i = 0
    · rw [hdi,mul_zero] at hd'
      have eq := hi (hdi.trans hd')
      exact Or.inr (Or.inl ⟨by rw [he,eq], (hu i).mpr hdi⟩)
    have hj := (hu' j).mpr (by rw [←hd']; exact mul_ne_zero (neg_ne_zero.mpr hn) hdi)
    have eg : u j + 1 = u i := by
      apply code_unique hz hdi
      rw [pow_succ,mul_assoc,hd',hv j hj,hv i ((hu' i).mpr hdi)]
    exact Or.inr (Or.inr ⟨j,he,by omega,eg⟩)
  refine ⟨u,hinj,?_,?_⟩
  · intro i j
    rcases hstep i with ⟨he,hu⟩|⟨he,hu⟩|⟨k,he,hk,hu⟩
    · simp [he,hu]
    · simp [he,hu]
    · rw [he,mem_singleton]
      constructor
      · rintro rfl; exact Or.inr ⟨hk,hu⟩
      · rintro (⟨_,_⟩|⟨_,_⟩)
        · omega
        apply hinj; omega
  · intro i h2
    rcases hstep i with ⟨_,hu⟩|⟨_,hu⟩|⟨j,_,_,hu⟩
    · omega
    · omega
    · exact ⟨j,hu⟩


omit [DecidableEq I] in
theorem code_shape (hc : Fintype.card I = n+1) (hn : 2 ≤ n) {u : I → ℕ} (h : Code E u) :
    ∃ l, Size n l ∧ Shape E n l := by
  have hi : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ,hc]; omega)
  obtain ⟨a,_,hm⟩ := exists_max_image univ u hi
  let l := u a
  have hmax (i : I) : u i ≤ l := hm i (mem_univ i)
  have he (k : ℕ) (hk : 1 ≤ k) (hkl : k ≤ l) : ∃ i, u i = k := by
    induction hkl using Nat.decreasingInduction with
    | self => exact ⟨a,rfl⟩
    | of_succ k _ ih =>
      obtain ⟨i,hi⟩ := ih (by omega)
      obtain ⟨j,hj⟩ := h.pred i (by omega)
      exact ⟨j,by omega⟩
  let f (i : I) := if u i = 0 then l else u i - 1
  have hf (i : I) : f i ≤ l := by have := hmax i; unfold f; split <;> omega
  have hfi : Function.Injective f := by
    intro i j heq
    apply h.inj
    have := hmax i
    have := hmax j
    unfold f at heq
    split_ifs at heq <;> omega
  have hco : (univ.image f).card = n+1 := by rw [card_image_of_injective _ hfi,card_univ,hc]
  have hlb : n ≤ l := by
    have hh : univ.image f ⊆ range (l+1) := by
      intro k hk
      obtain ⟨i, _,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (hf i))
    have := card_le_card hh
    rw [hco,card_range] at this
    omega
  have hr : range l ⊆ univ.image f := by
    intro k hk
    obtain ⟨i,hi⟩ := he (k+1) (by omega) (mem_range.mp hk)
    exact mem_image.mpr ⟨i,mem_univ _,by simp [f,hi]⟩
  have hub : l ≤ n+1 := by simpa [hco] using card_le_card hr
  have hb (i : I) : f i < n+1 := by
    by_contra! h'
    have hh : range (l+1) ⊆ univ.image f := by
      rw [range_add_one]
      exact insert_subset (mem_image.mpr ⟨i,mem_univ _,by have := hf i; omega⟩) hr
    have hh' := card_le_card hh
    rw [hco,card_range] at hh'
    have := hf i
    omega
  let p : I → Fin (n+1) := fun i => ⟨f i,hb i⟩
  have hp : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr
      ⟨fun i j heq => hfi (congrArg Fin.val heq),by simp [hc]⟩
  refine ⟨l,⟨hn,by omega⟩,Equiv.ofBijective p hp,?_⟩
  intro i j
  change j ∈ E i ↔ (f i < l ∧ f j+1 = f i) ∨ (l ≤ f i ∧ j=i)
  rw [h.row,←h.inj.eq_iff]
  have := hmax i
  have := hmax j
  unfold f
  split_ifs <;> omega

theorem rigid (g : Endpoint n (n+1) t) (hc : Fintype.card I = n+1)
    (h : Eigen E z v) (hz : 1 ≤ t*‖z‖) (hd : (minpoly ℚ z).natDegree = n+1) :
    ∃ l, Size n l ∧ Shape E n l := by
  have ht := g.pos
  have hz' : 1 < ‖z‖ := by nlinarith [g.small]
  have hn := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1).trans hz')
  rw [←hc] at hd
  obtain ⟨y,hy⟩ := h.sub ht hz
  have ha := h.active_card hn hd
  have hr := h.row_card hn hd
  have hh := (sub_edges g hy hc (by omega) (by omega)).2
  obtain ⟨u,hu⟩ := code_exists h (fun i => by have := row_bound i E; omega) hz' hd
  exact code_shape hc g.size.1 hu

end Graviterra.Spectral

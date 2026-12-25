module
public import TetraStereo.Proof
@[expose] public section

/-!
# Graviterra · Erasures and exact forcing for two probes
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Supplement to the positive panel convention. The two probes are indexed by Bool.
Tight observations can be shared by arbitrarily many profiles.
-/
noncomputable section
namespace Graviterra.Panel
open Finset Capacity
open scoped Classical

variable {I : Type} {A : I → Bool → ℝ} {H : (Bool → ℕ) → ℝ}
    {E : Finset (Bool → ℕ)}

/-- The proportion of copies of the second probe. Used only for nonzero words. -/
def ray (w : Bool → ℕ) : ℝ := w true / ((w false : ℝ) + w true)

/-- Every remaining subpanel after deleting at most t words still forces every profile. -/
def Resilient (A : I → Bool → ℝ) (H : (Bool → ℕ) → ℝ)
    (E : Finset (Bool → ℕ)) (t : ℕ) : Prop :=
  ∀ F ⊆ E, E.card ≤ F.card + t → Ties.Forces A H F

/-- Tight observations outside two (possibly equal) directions. -/
def outside (x : Bool → ℝ) (H : (Bool → ℕ) → ℝ)
    (E : Finset (Bool → ℕ)) (r s : ℝ) : Finset (Bool → ℕ) :=
  E.filter (fun w => eval x w = H w ∧ ray w ≠ r ∧ ray w ≠ s)

private def mass (w : Bool → ℕ) : ℝ := (w false : ℝ) + w true

private def line (x : Bool → ℝ) (r : ℝ) : ℝ :=
  x false + r * (x true - x false)

private theorem mass_pos {w : Bool → ℕ} (h : w ≠ 0) : 0 < mass w := by
  unfold mass
  have : 0 < w false + w true := by
    by_contra! hz
    apply h
    funext b
    cases b <;> simp only [Pi.zero_apply] <;> omega
  exact_mod_cast this

private theorem normalize {w : Bool → ℕ} (h : w ≠ 0) (x : Bool → ℝ) :
    eval x w = mass w * line x (ray w) := by
  have hw : mass w * ray w = w true := mul_div_cancel₀ _ (mass_pos h).ne'
  rw [eval, Fintype.sum_bool, line, mul_add, ← mul_assoc, hw]
  unfold mass
  ring

/-- A supporting line for the sampled data touching at an interior tight direction
is uniquely determined by that contact and the two bracketing inequalities. -/
private theorem squeeze_line {x y : Bool → ℝ} {l m r : ℝ}
    (hl : l < m) (hr : m < r)
    (leL : line y l ≤ line x l) (eqM : line y m = line x m)
    (leR : line y r ≤ line x r) : y = x := by
  unfold line at *
  have hs : y true - y false = x true - x false := by
    rcases lt_trichotomy (y true - y false) (x true - x false) with h|h|h
    · nlinarith only [leL, eqM, mul_pos (sub_pos.mpr hl) (sub_pos.mpr h)]
    · exact h
    · nlinarith only [leR, eqM, mul_pos (sub_pos.mpr hr) (sub_pos.mpr h)]
  rw [hs] at eqM
  funext b
  cases b <;> linarith

/-- Finite inactive constraints allow a common positive perturbation. -/
private theorem room {α : Type} (f g h : α → ℝ) (E : Finset α)
    (low : ∀ w ∈ E, f w ≤ h w) (face : ∀ w ∈ E, f w = h w → g w ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ w ∈ E, f w + ε * g w ≤ h w := by
  induction E using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert w S _ ih =>
    obtain ⟨δ,hδ,ok⟩ := ih (fun u hu => low u (mem_insert_of_mem hu))
      (fun u hu => face u (mem_insert_of_mem hu))
    have hw := low w (mem_insert_self ..)
    by_cases hp : 0 < g w
    · have lt := hw.lt_of_ne fun e => hp.not_ge (face w (mem_insert_self ..) e)
      refine ⟨min δ ((h w - f w) / g w), lt_min hδ (div_pos (sub_pos.mpr lt) hp), ?_⟩
      intro ε he hb u hu
      obtain ⟨h1,h2⟩ := le_min_iff.mp hb
      rcases mem_insert.mp hu with rfl|h
      · linarith only [(le_div_iff₀ hp).mp h2]
      · exact ok ε he h1 u h
    refine ⟨δ,hδ,?_⟩
    intro ε he hb u hu
    rcases mem_insert.mp hu with rfl|h
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos he (not_lt.mp hp))).trans hw
    · exact ok ε he hb u h

private theorem endpoint {r s u : ℝ} (hu : u = r ∨ u = s) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ v : ℝ, v = r ∨ v = s → σ * (v - u) ≤ 0 := by
  rcases le_total r s with hrs | hsr <;> rcases hu with rfl|rfl
  · exact ⟨-1, by simp, fun v hv => by rcases hv with rfl|rfl <;> linarith⟩
  · exact ⟨1, by simp, fun v hv => by rcases hv with rfl|rfl <;> linarith⟩
  · exact ⟨1, by simp, fun v hv => by rcases hv with rfl|rfl <;> linarith⟩
  · exact ⟨-1, by simp, fun v hv => by rcases hv with rfl|rfl <;> linarith⟩

private def tilt (x : Bool → ℝ) (m u : ℝ) (b : Bool) : ℝ :=
  x b + m * ((if b then 1 else 0) - u)

/-- Each tight word can be matched without the profile by rotating its score
line about that word. Small rotations preserve the strict inequalities. -/
private theorem rotate {x : Bool → ℝ} {r s : ℝ}
    (pos : 0 ∉ E) (low : ∀ w ∈ E, eval x w ≤ H w)
    (two : ∀ w ∈ E, eval x w = H w → ray w = r ∨ ray w = s)
    (w : Bool → ℕ) (hw : w ∈ E) (eq : eval x w = H w) :
    ∃ y : Bool → ℝ, y ≠ x ∧ eval y w = H w ∧ ∀ v ∈ E, eval y v ≤ H v := by
  obtain ⟨σ,hσ,down⟩ := endpoint (two w hw eq)
  let g := fun v => mass v * (σ * (ray v - ray w))
  have dir : ∀ v ∈ E, eval x v = H v → g v ≤ 0 := by
    intro v hv ev
    exact mul_nonpos_of_nonneg_of_nonpos (mass_pos (ne_of_mem_of_not_mem hv pos)).le
      (down _ (two v hv ev))
  obtain ⟨δ,hδ,ok⟩ := room (eval x) g H E low dir
  let y := tilt x (δ * σ) (ray w)
  have val : ∀ v ∈ E, eval y v = eval x v + δ * g v := by
    intro v hv
    have nz := ne_of_mem_of_not_mem hv pos
    rw [normalize nz, normalize nz]
    simp only [y, tilt, line, g, Bool.false_eq_true, ↓reduceIte]
    ring
  refine ⟨y, ?_, ?_, fun v hv => (val v hv).le.trans (ok δ hδ.le le_rfl v hv)⟩
  · intro he
    have ht := congrFun he true
    have hf := congrFun he false
    simp only [y, tilt, Bool.false_eq_true, ↓reduceIte] at ht hf
    apply mul_ne_zero hδ.ne' hσ
    linarith
  · simp [val w hw, g, eq]

/-- If a profile has at most two tight directions, there is a finite competitor
that agrees everywhere on the panel and entirely omits that profile. -/
theorem avoiding_family (data : ∀ w ∈ E, Ties.same A H w) (pos : 0 ∉ E) (i : I)
    (r s : ℝ) (two : ∀ w ∈ E, eval (A i) w = H w → ray w = r ∨ ray w = s) :
    ∃ B : ↥E → Bool → ℝ, (∀ w ∈ E, Ties.same B H w) ∧ ∀ j, B j ≠ A i := by
  have witness : ∀ w : ↥E, ∃ y : Bool → ℝ,
      y ≠ A i ∧ eval y w = H w ∧ ∀ v ∈ E, eval y v ≤ H v := by
    intro w
    by_cases ht : eval (A i) w = H w
    · exact rotate pos (fun v hv => (data v hv).1 i) two w w.property ht
    obtain ⟨j,hj⟩ := (data w w.property).2
    exact ⟨A j, fun h => ht (h ▸ hj), hj, fun v hv => (data v hv).1 j⟩
  choose B hB using witness
  exact ⟨B, fun w hw => ⟨fun j => (hB j).2.2 w hw, ⟨w,hw⟩, (hB ⟨w,hw⟩).2.1⟩,
    fun j => (hB j).1⟩

/-- Three distinct tight directions per profile are necessary and sufficient.
The witness must avoid both prescribed rays, even when those rays coincide. -/
theorem forces_iff (data : ∀ w ∈ E, Ties.same A H w) (pos : 0 ∉ E) :
    Ties.Forces A H E ↔ ∀ i : I, ∀ r s : ℝ, (outside (A i) H E r s).Nonempty := by
  constructor
  · intro h i r s
    by_contra hzero
    have two : ∀ w ∈ E, eval (A i) w = H w → ray w = r ∨ ray w = s := by
      intro w hw eq
      by_cases hr : ray w = r
      · exact Or.inl hr
      by_cases hs : ray w = s
      · exact Or.inr hs
      exact (hzero ⟨w, mem_filter.mpr ⟨hw,eq,hr,hs⟩⟩).elim
    obtain ⟨B,agree,absent⟩ := avoiding_family data pos i r s two
    obtain ⟨j,hj⟩ := h _ B agree i
    exact absent j hj
  intro h J _ B same i
  let C := E.filter (fun w => eval (A i) w = H w)
  obtain ⟨w,hw⟩ := h i 0 0
  obtain ⟨he,hx,_⟩ := mem_filter.mp hw
  have ne : C.Nonempty := ⟨w, mem_filter.mpr ⟨he,hx⟩⟩
  obtain ⟨l,hl,lo⟩ := C.exists_min_image ray ne
  obtain ⟨r,hr,hi⟩ := C.exists_max_image ray ne
  obtain ⟨m,hm⟩ := h i (ray l) (ray r)
  obtain ⟨hem,eqm,nl,nr⟩ := mem_filter.mp hm
  have hcm : m ∈ C := mem_filter.mpr ⟨hem,eqm⟩
  obtain ⟨j,hj⟩ := (same m hem).2
  have bound : ∀ v ∈ C, line (B j) (ray v) ≤ line (A i) (ray v) := by
    intro v hv
    obtain ⟨hev,eqv⟩ := mem_filter.mp hv
    have nz := ne_of_mem_of_not_mem hev pos
    apply (mul_le_mul_iff_right₀ (mass_pos nz)).mp
    rw [← normalize nz, ← normalize nz, eqv]
    exact (same v hev).1 j
  refine ⟨j, squeeze_line ((lo m hcm).lt_of_ne nl.symm) ((hi m hcm).lt_of_ne nr)
    (bound l hl) ?_ (bound r hr)⟩
  have nz := ne_of_mem_of_not_mem hem pos
  apply mul_left_cancel₀ (mass_pos nz).ne'
  rw [← normalize nz, ← normalize nz, eqm, hj]

/-- Exact erasure criterion. Opposing profiles are unrestricted in number.
The count uses all tight words, so a tie may contribute to multiple profiles. -/
theorem resilient_iff (data : ∀ w ∈ E, Ties.same A H w) (pos : 0 ∉ E) (t : ℕ) :
    Resilient A H E t ↔ ∀ i : I, ∀ r s : ℝ, t < (outside (A i) H E r s).card := by
  constructor
  · intro h i r s
    by_contra! small
    let C := outside (A i) H E r s
    have hc : C ⊆ E := filter_subset _ _
    have sub : E \ C ⊆ E := sdiff_subset
    have size : E.card ≤ (E \ C).card + t := by
      rw [← card_sdiff_add_card_eq_card hc]
      exact Nat.add_le_add_left small _
    have force := h (E \ C) sub size
    have hsub := forces_iff (fun w hw => data w (sub hw)) (fun h0 => pos (sub h0))
    obtain ⟨w,hw⟩ := hsub.mp force i r s
    obtain ⟨hmem,good⟩ := mem_filter.mp hw
    obtain ⟨he,hn⟩ := mem_sdiff.mp hmem
    exact hn (mem_filter.mpr ⟨he,good⟩)
  intro bound F sub size
  apply (forces_iff (fun w hw => data w (sub hw)) (fun h0 => pos (sub h0))).mpr
  intro i r s
  by_contra missing
  have hsub : outside (A i) H E r s ⊆ E \ F := by
    intro w hw
    obtain ⟨he,good⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨he, fun hf => missing ⟨w,mem_filter.mpr ⟨hf,good⟩⟩⟩
  have hc := (bound i r s).trans_le (card_le_card hsub)
  rw [card_sdiff_of_subset sub] at hc
  omega

def Strict (A : I → Bool → ℝ) (i : I) (w : Bool → ℕ) : Prop :=
  ∀ j, j ≠ i → eval (A j) w < eval (A i) w

def Exposed (A : I → Bool → ℝ) : Prop :=
  ∀ i, ∃ w ≠ (0 : Bool → ℕ), Strict A i w

private theorem strict_unique {i j : I} {w : Bool → ℕ} (h : Strict A i w)
    (same : Ties.same A H w) (win : eval (A j) w = H w) : j = i := by
  by_contra ne
  exact (h j ne).not_ge ((same.1 i).trans_eq win.symm)

private theorem strict_tight {i : I} {w : Bool → ℕ} (h : Strict A i w)
    (same : Ties.same A H w) : eval (A i) w = H w := by
  obtain ⟨j,hj⟩ := same.2
  rwa [← strict_unique h same hj]

/-- Interior tight directions are strict for any list of distinct profiles. -/
private theorem strict_inside (data : ∀ w ∈ E, Ties.same A H w) (pos : 0 ∉ E)
    (ex : Exposed A) (i : I) (ne : (E.filter (fun w => eval (A i) w = H w)).Nonempty) :
    ∃ r s : ℝ, ∀ w ∈ outside (A i) H E r s, Strict A i w := by
  let C := E.filter (fun w => eval (A i) w = H w)
  obtain ⟨l,hl,lo⟩ := C.exists_min_image ray ne
  obtain ⟨r,hr,hi⟩ := C.exists_max_image ray ne
  refine ⟨ray l,ray r,?_⟩
  intro m hm j hj
  obtain ⟨hem,eqm,nl,nr⟩ := mem_filter.mp hm
  have hcm : m ∈ C := mem_filter.mpr ⟨hem,eqm⟩
  rw [eqm]
  apply ((data m hem).1 j).lt_of_ne
  intro heq
  have bound : ∀ v ∈ C, line (A j) (ray v) ≤ line (A i) (ray v) := by
    intro v hv
    obtain ⟨hev,eqv⟩ := mem_filter.mp hv
    have nz := ne_of_mem_of_not_mem hev pos
    apply (mul_le_mul_iff_right₀ (mass_pos nz)).mp
    rw [← normalize nz, ← normalize nz, eqv]
    exact (data v hev).1 j
  have eq : A j = A i := by
    refine squeeze_line ((lo m hcm).lt_of_ne nl.symm) ((hi m hcm).lt_of_ne nr)
      (bound l hl) ?_ (bound r hr)
    have nz := ne_of_mem_of_not_mem hem pos
    apply mul_left_cancel₀ (mass_pos nz).ne'
    rw [← normalize nz, ← normalize nz, eqm, heq]
  obtain ⟨u,_,hu⟩ := ex i
  exact (hu j hj).ne (by rw [eq])

variable [Fintype I]

private theorem private_card {S : I → Finset (Bool → ℕ)} {t : ℕ}
    (win : ∀ i, ∀ w ∈ S i, Strict A i w) (size : ∀ i, (S i).card = t) :
    (univ.biUnion S).card = Fintype.card I * t := by
  rw [card_biUnion, sum_const_nat (fun i _ => size i), card_univ]
  intro i _ j _ ne
  refine disjoint_left.mpr ?_
  intro w hi hj
  exact (win i w hi j ne.symm).not_ge (win j w hj i ne).le

/-- Each profile has at least t+1 private words. We can remove t per profile
simultaneously, so an erasure-resistant panel contains a smaller forcing one. -/
theorem trim (data : ∀ w ∈ E, Ties.same A H w) (pos : 0 ∉ E)
    (ex : Exposed A) (t : ℕ) (h : Resilient A H E t) :
    ∃ F ⊆ E, Ties.Forces A H F ∧ F.card + Fintype.card I * t = E.card := by
  have margin := (resilient_iff data pos t).mp h
  have sel : ∀ i, ∃ S ⊆ E, S.card = t ∧ ∀ w ∈ S, Strict A i w := by
    intro i
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.zero_le t |>.trans_lt (margin i 0 0))
    obtain ⟨hev,heq,_⟩ := mem_filter.mp hv
    obtain ⟨r,s,hstrict⟩ := strict_inside data pos ex i ⟨v,mem_filter.mpr ⟨hev,heq⟩⟩
    obtain ⟨S,sub,size⟩ := exists_subset_card_eq (margin i r s).le
    exact ⟨S,fun _ hw => (mem_filter.mp (sub hw)).1,size,fun w hw => hstrict w (sub hw)⟩
  choose S sub size win using sel
  let U := univ.biUnion S
  have subU : U ⊆ E := by
    intro w hw
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
    exact sub i hi
  have subF : E \ U ⊆ E := sdiff_subset
  refine ⟨E \ U, subF, ?_, by rw [← private_card win size, card_sdiff_add_card_eq_card subU]⟩
  apply (forces_iff (fun w hw => data w (subF hw)) (fun h0 => pos (subF h0))).mpr
  intro i r s
  by_contra no
  have loss : outside (A i) H E r s ⊆ S i := by
    intro w hw
    obtain ⟨he,good⟩ := mem_filter.mp hw
    have hu : w ∈ U := by
      by_contra hn
      exact no ⟨w,mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hn⟩,good⟩⟩
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    rwa [strict_unique (win j w hj) (data w he) good.1]
  exact (margin i r s).not_ge ((card_le_card loss).trans_eq (size i))

private def bend (w : Bool → ℕ) (b : Bool) (n : ℕ) (c : Bool) :=
  n * w c + if b = c then 1 else 0

private theorem bend_nonzero (w : Bool → ℕ) (b : Bool) (n : ℕ) : bend w b n ≠ 0 := by
  intro he
  have := congrFun he b
  simp [bend] at this

private theorem bend_eval (x : Bool → ℝ) (w : Bool → ℕ) (b : Bool) (n : ℕ) :
    eval x (bend w b n) = (n : ℝ) * eval x w + x b := by
  cases b <;> simp [eval, bend] <;> ring

private theorem bend_inj {w : Bool → ℕ} {b : Bool} (hw : w (!b) ≠ 0) :
    Function.Injective (fun n => ray (bend w b n)) := by
  intro n m he
  have eq := (div_eq_div_iff (mass_pos (bend_nonzero w b n)).ne'
    (mass_pos (bend_nonzero w b m)).ne').mp he
  have nz : (w (!b) : ℝ) ≠ 0 := by exact_mod_cast hw
  have : (n : ℝ) = (m : ℝ) := by
    apply mul_right_cancel₀ nz
    cases b <;> simp only [mass, bend, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_zero, Bool.not_false,
      Bool.not_true] at eq ⊢ <;> linarith only [eq]
  exact_mod_cast this

open Filter in
private theorem fresh (ex : Exposed A) (i : I) (E : Finset (Bool → ℕ)) :
    ∃ w ≠ (0 : Bool → ℕ), Strict A i w ∧ ray w ∉ E.image ray := by
  obtain ⟨w,nz,hs⟩ := ex i
  have cho : ∃ b : Bool, w (!b) ≠ 0 := by
    by_cases h : w true = 0
    · refine ⟨true, fun e => nz ?_⟩
      funext c
      cases c
      · exact e
      · exact h
    exact ⟨false,h⟩
  obtain ⟨b,hb⟩ := cho
  have hg : ∀ᶠ n : ℕ in atTop, Strict A i (bend w b n) := by
    unfold Strict
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · exact Eventually.of_forall (fun _ hne => (hne h).elim)
    have gap := sub_pos.mpr (hs j h)
    obtain ⟨N,hN⟩ := exists_nat_gt ((A j b - A i b) / (eval (A i) w - eval (A j) w))
    apply (eventually_ge_atTop N).mono
    intro n hn _
    rw [bend_eval, bend_eval]
    have lt := hN.trans_le (by exact_mod_cast hn : (N : ℝ) ≤ n)
    linarith only [(div_lt_iff₀ gap).mp lt]
  have far : ∀ᶠ n : ℕ in atTop, ∀ r ∈ E.image ray, ray (bend w b n) ≠ r := by
    apply (eventually_all_finset _).mpr
    intro r _
    by_cases hit : ∃ m, ray (bend w b m) = r
    · obtain ⟨m,rfl⟩ := hit
      apply (eventually_ge_atTop (m+1)).mono
      intro n hn eq
      exact (Nat.ne_of_gt hn) (bend_inj hb eq)
    exact Eventually.of_forall (fun m eq => hit ⟨m,eq⟩)
  obtain ⟨n,hn,he⟩ := (hg.and far).exists
  exact ⟨_,bend_nonzero w b n,hn,fun h => he _ h rfl⟩

private theorem boost {x : Bool → ℝ} {t : ℕ} {F : Finset (Bool → ℕ)}
    (h : ∀ r s : ℝ, t < (outside x H E r s).card)
    (sub : E ⊆ F) {w : Bool → ℕ} (mem : w ∈ F)
    (eq : eval x w = H w) (new : ray w ∉ E.image ray) (r s : ℝ) :
    t + 1 < (outside x H F r s).card := by
  have diff : ∀ v ∈ E, ray v ≠ ray w :=
    fun v hv e => new (mem_image.mpr ⟨v,hv,e⟩)
  have aux : ∀ (q : ℝ), t + 1 < (outside x H F (ray w) q).card := by
    intro q
    obtain ⟨v,hv⟩ := card_pos.mp ((Nat.zero_le t).trans_lt (h (ray w) q))
    obtain ⟨he,hg⟩ := mem_filter.mp hv
    have small : outside x H E (ray v) q ⊂ outside x H F (ray w) q := by
      constructor
      · intro u hu
        obtain ⟨hu,hx,_,hq⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨sub hu,hx,diff u hu,hq⟩
      · intro inc
        have ht := inc (mem_filter.mpr ⟨sub he,hg⟩)
        exact (mem_filter.mp ht).2.2.1 rfl
    exact (Nat.succ_le_of_lt (h _ _)).trans_lt (card_lt_card small)
  by_cases hr : r = ray w
  · exact hr.symm ▸ aux s
  by_cases hs : s = ray w
  · subst s
    have flip : outside x H F r (ray w) = outside x H F (ray w) r := by
      ext
      simp [outside,and_comm]
    rw [flip]
    exact aux r
  have small : outside x H E r s ⊂ outside x H F r s := by
    constructor
    · intro u hu
      obtain ⟨he,hg⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨sub he,hg⟩
    · intro inc
      have ht := inc (mem_filter.mpr ⟨mem,eq,Ne.symm hr,Ne.symm hs⟩)
      exact diff w (mem_filter.mp ht).1 rfl
  exact (Nat.succ_le_of_lt (h _ _)).trans_lt (card_lt_card small)

/-- Add one fresh strict direction per profile to increase erasure tolerance by one. -/
theorem extend_once (data : ∀ w, Ties.same A H w) (pos : 0 ∉ E) (ex : Exposed A)
    (t : ℕ) (h : Resilient A H E t) :
    ∃ F, E ⊆ F ∧ 0 ∉ F ∧ Resilient A H F (t+1) ∧ F.card = E.card + Fintype.card I := by
  choose w nz win new using fun i => fresh ex i E
  have inj : Function.Injective w := by
    intro i j e
    exact strict_unique (win j) (data _) (by rw [← e]; exact strict_tight (win i) (data _))
  let U := univ.image w
  have dis : Disjoint E U := by
    refine disjoint_left.mpr ?_
    intro v hv hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact new i (mem_image_of_mem ray hv)
  have no : 0 ∉ E ∪ U := by
    intro hz
    rcases mem_union.mp hz with he|hu
    · exact pos he
    obtain ⟨i,_,hi⟩ := mem_image.mp hu
    exact nz i hi
  have sub : E ⊆ E ∪ U := subset_union_left
  refine ⟨E ∪ U,sub,no,?_,?_⟩
  · apply (resilient_iff (fun w _ => data w) no (t+1)).mpr
    have margin := (resilient_iff (fun w _ => data w) pos t).mp h
    intro i
    exact boost (margin i) sub (mem_union_right _ (mem_image_of_mem w (mem_univ i)))
      (strict_tight (win i) (data _)) (new i)
  rw [card_union_of_disjoint dis, show U = univ.image w from rfl,
    card_image_of_injective _ inj, card_univ]

/-- The full spectrum of positive panel sizes with erasures is a translate of
the ordinary forcing spectrum, even when the latter allows the empty word. -/
theorem spectrum (data : ∀ w, Ties.same A H w) (ex : Exposed A) (n t : ℕ) :
    (∃ E, 0 ∉ E ∧ Resilient A H E t ∧ E.card = n) ↔
    (∃ F, Ties.Forces A H F ∧ F.card + Fintype.card I * t = n) := by
  constructor
  · rintro ⟨E,pos,h,rfl⟩
    obtain ⟨F,_,force,size⟩ := trim (fun w _ => data w) pos ex t h
    exact ⟨F,force,size⟩
  rintro ⟨F,force,rfl⟩
  induction t with
  | zero =>
    obtain ⟨E,pos,h,c⟩ := (forcing_panels A data F.card).mp ⟨F,force,rfl⟩
    have res := (resilient_iff (fun w _ => data w) pos 0).mpr
      (fun i r s => card_pos.mpr ((forces_iff (fun w _ => data w) pos).mp h i r s))
    exact ⟨E,pos,res,by simpa using c⟩
  | succ t ih =>
    obtain ⟨E,pos,h,c⟩ := ih
    obtain ⟨G,_,no,res,size⟩ := extend_once data pos ex t h
    exact ⟨G,no,res,by rw [size,c,Nat.mul_succ,add_assoc]⟩

/-- Thus an attained minimum m becomes m + kt, where k is the number of profiles. -/
theorem minimum (data : ∀ w, Ties.same A H w) (ex : Exposed A) (m t : ℕ)
    (base : IsLeast {n : ℕ | ∃ E, Ties.Forces A H E ∧ E.card = n} m) :
    IsLeast {n : ℕ | ∃ E, 0 ∉ E ∧ Resilient A H E t ∧ E.card = n}
      (m + Fintype.card I * t) := by
  constructor
  · obtain ⟨E,force,size⟩ := base.1
    exact (spectrum data ex _ _).mpr ⟨E,force,by rw [size]⟩
  intro n hn
  obtain ⟨F,force,rfl⟩ := (spectrum data ex n t).mp hn
  exact Nat.add_le_add_right (base.2 (show F.card ∈ _ from ⟨F,force,rfl⟩)) _

omit [Fintype I] in
/-- Any forcing panel for a nonempty list includes at least three observations. -/
private theorem need_three (data : ∀ w, Ties.same A H w) (i : I)
    (force : Ties.Forces A H E) : 3 ≤ E.card := by
  obtain ⟨F,pos,h,c⟩ := (forcing_panels A data E.card).mp ⟨E,force,rfl⟩
  have ok := (forces_iff (fun w _ => data w) pos).mp h i
  obtain ⟨u,hu⟩ := ok 0 0
  obtain ⟨v,hv⟩ := ok (ray u) (ray u)
  obtain ⟨w,hw⟩ := ok (ray v) (ray u)
  have vu : v ≠ u := fun e => (mem_filter.mp hv).2.2.1 (congrArg ray e)
  have wv : w ≠ v := fun e => (mem_filter.mp hw).2.2.1 (congrArg ray e)
  have wu : w ≠ u := fun e => (mem_filter.mp hw).2.2.2 (congrArg ray e)
  have sub : ({w,v,u} : Finset _) ⊆ F := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact (mem_filter.mp hw).1
    · exact (mem_filter.mp hv).1
    · exact (mem_filter.mp hu).1
  rw [← c]
  exact (show 3 ≤ ({w,v,u} : Finset _).card by simp [wv,wu,vu]).trans (card_le_card sub)

/-- The exact threshold for a single profile needs no assumed base minimum. -/
theorem singleton_minimum (x : Bool → ℝ) (t : ℕ) :
    IsLeast {n : ℕ | ∃ E, 0 ∉ E ∧ Resilient (fun _ : Unit => x) (eval x) E t ∧ E.card = n}
      (t + 3) := by
  let a : Bool → ℕ := fun b => if b then 0 else 1
  let b : Bool → ℕ := fun b => if b then 1 else 0
  let c : Bool → ℕ := fun _ => 1
  have an : a ≠ 0 := fun e => by have := congrFun e false; simp [a] at this
  have bn : b ≠ 0 := fun e => by have := congrFun e true; simp [b] at this
  have cn : c ≠ 0 := fun e => by have := congrFun e false; simp [c] at this
  have ab : a ≠ b := fun e => by have := congrFun e false; simp [a,b] at this
  have ac : a ≠ c := fun e => by have := congrFun e true; simp [a,c] at this
  have bc : b ≠ c := fun e => by have := congrFun e false; simp [b,c] at this
  let B := fun _ : Unit => x
  have dat : ∀ w, Ties.same B (eval x) w := fun _ => ⟨fun _ => le_rfl,(),rfl⟩
  have ex : Exposed B := fun i => ⟨a,an,fun j h => (h (Subsingleton.elim j i)).elim⟩
  have base : IsLeast {n : ℕ | ∃ E, Ties.Forces B (eval x) E ∧ E.card = n} 3 := by
    constructor
    · let F := ({a,b,c} : Finset _)
      have pos : 0 ∉ F := by simp [F,Ne.symm an,Ne.symm bn,Ne.symm cn]
      refine ⟨F,?_,by simp [F,ab,ac,bc]⟩
      apply (forces_iff (fun w _ => dat w) pos).mpr
      intro i r s
      have ra : ray a = 0 := by simp [ray,a]
      have rb : ray b = 1 := by simp [ray,b]
      have rc : ray c = 1 / 2 := by norm_num [ray,c]
      by_cases ha : 0 ≠ r ∧ 0 ≠ s
      · exact ⟨a,mem_filter.mpr ⟨by simp [F],rfl,by rw [ra]; exact ha⟩⟩
      by_cases hb : 1 ≠ r ∧ 1 ≠ s
      · exact ⟨b,mem_filter.mpr ⟨by simp [F],rfl,by rw [rb]; exact hb⟩⟩
      refine ⟨c,mem_filter.mpr ⟨by simp [F],rfl,?_⟩⟩
      rw [rc]
      simp only [not_and_or,not_not] at ha hb
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> constructor <;> intro h <;> linarith
    rintro _ ⟨E,h,rfl⟩
    exact need_three dat () h
  simpa [B,add_comm] using minimum dat ex 3 t base

/-- Three fresh winning rays per profile give a concrete baseline, without
assuming any rationality of the profile entries or availability of ties. -/
theorem attainable (data : ∀ w, Ties.same A H w) (ex : Exposed A) (t : ℕ) :
    ∃ E, 0 ∉ E ∧ Resilient A H E t ∧ E.card = Fintype.card I * (t + 3) := by
  have triples : ∀ i, ∃ S : Finset (Bool → ℕ), S.card = 3 ∧ 0 ∉ S ∧
      (∀ w ∈ S, Strict A i w) ∧
      (∀ r s : ℝ, ∃ w ∈ S, ray w ≠ r ∧ ray w ≠ s) := by
    intro i
    obtain ⟨a,an,ha⟩ := ex i
    obtain ⟨b,bn,hb,nb⟩ := fresh ex i {a}
    obtain ⟨c,cn,hc,nc⟩ := fresh ex i {a,b}
    have ba : ray b ≠ ray a :=
      fun e => nb (mem_image.mpr ⟨a,by simp,e.symm⟩)
    have ca : ray c ≠ ray a :=
      fun e => nc (mem_image.mpr ⟨a,by simp,e.symm⟩)
    have cb : ray c ≠ ray b :=
      fun e => nc (mem_image.mpr ⟨b,by simp,e.symm⟩)
    have eb : b ≠ a := fun e => ba (congrArg ray e)
    have ec : c ≠ a := fun e => ca (congrArg ray e)
    have ed : c ≠ b := fun e => cb (congrArg ray e)
    refine ⟨{c,b,a},by simp [ec,ed,eb],by simp [Ne.symm an,Ne.symm bn,Ne.symm cn],?_,?_⟩
    · intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact hc
      · exact hb
      · exact ha
    intro r s
    by_cases qa : ray a ≠ r ∧ ray a ≠ s
    · exact ⟨a,by simp,qa⟩
    by_cases qb : ray b ≠ r ∧ ray b ≠ s
    · exact ⟨b,by simp,qb⟩
    refine ⟨c,by simp,?_⟩
    simp only [not_and_or,not_not] at qa qb
    rcases qa with qa|qa <;> rcases qb with qb|qb <;> constructor <;> intro h <;> grind
  choose S size pos win rays using triples
  let F := univ.biUnion S
  have no : 0 ∉ F := by
    intro hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact pos i hi
  apply (spectrum data ex _ _).mpr
  refine ⟨F,?_,?_⟩
  · apply (forces_iff (fun w _ => data w) no).mpr
    intro i r s
    obtain ⟨w,hw,ok⟩ := rays i r s
    exact ⟨w,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ i,hw⟩,
      strict_tight (win i w hw) (data w),ok⟩⟩
  unfold F
  rw [private_card win size,mul_add,add_comm]

/-- The least size exists and every erasure level is determined by the same
zero-erasure minimum. This statement includes the existence of an extremizer. -/
theorem exact_cost (data : ∀ w, Ties.same A H w) (ex : Exposed A) :
    ∃ m ≤ Fintype.card I * 3,
      IsLeast {n : ℕ | ∃ E, Ties.Forces A H E ∧ E.card = n} m ∧
      ∀ t : ℕ, IsLeast {n : ℕ | ∃ E, 0 ∉ E ∧ Resilient A H E t ∧ E.card = n}
        (m + Fintype.card I * t) := by
  let P := fun n : ℕ => ∃ E, Ties.Forces A H E ∧ E.card = n
  have top : P (Fintype.card I * 3) := by
    obtain ⟨E,_,h,c⟩ := attainable data ex 0
    exact ⟨E,h E (Subset.refl E) (by simp),by simpa using c⟩
  have someP : ∃ m, P m := ⟨_,top⟩
  have base : IsLeast {n : ℕ | ∃ E, Ties.Forces A H E ∧ E.card = n} (Nat.find someP) :=
    ⟨Nat.find_spec someP,fun _ h => Nat.find_min' someP h⟩
  exact ⟨_,Nat.find_min' someP top,base,fun t => minimum data ex _ t base⟩

#print axioms avoiding_family
#print axioms forces_iff
#print axioms resilient_iff
#print axioms trim
#print axioms extend_once
#print axioms spectrum
#print axioms minimum
#print axioms singleton_minimum
#print axioms attainable
#print axioms exact_cost

end Graviterra.Panel
end

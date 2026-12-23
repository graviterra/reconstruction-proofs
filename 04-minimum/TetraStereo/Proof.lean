module
public import TetraStereo.Capacity

@[expose] public section
/-!
# Graviterra · The price of one spare slot
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Facets
open Finset
open Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 900000

def CompletePanel (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ x, (∀ w ∈ E, eval x w ≤ H w) → ∀ v, eval x v ≤ H v

def Determines (H : (D → ℕ) → ℝ) (m : ℕ) (E : Finset (D → ℕ)) :=
  ∀ B : Finset (D → ℝ), B.card ≤ m → covers H E B → covers H Set.univ B

omit [DecidableEq D] in
lemma top (data : covers H Set.univ A) {a : D → ℝ} (ha : a ∈ A)
    {p : D → ℕ} (h : strictAt A a p) : eval a p = H p := by
  obtain ⟨x,hx,e⟩ := data.2 p trivial
  by_cases he : x = a
  · exact he ▸ e
  exact ((h x hx he).not_ge ((data.1 a ha p trivial).trans_eq e.symm)).elim

omit [DecidableEq D] in
lemma mix (x y : D → ℝ) (t : ℝ) (p : D → ℕ) :
    eval (fun j => t * x j + (1-t) * y j) p = t * eval x p + (1-t)*eval y p := by
  simp only [eval,mul_add,sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

/-- At least two positive coordinates allow adjustment of one while
keeping a deficient coordinate fixed. Such a strict row is redundant
for determining the halfspace intersection. -/
theorem remove_strict (data : covers H Set.univ A) (all : CompletePanel H E)
    {a : D → ℝ} (ha : a ∈ A) {p : D → ℕ} (wins : strictAt A a p)
    {j k : D} (ne : j ≠ k) (jp : 0 < p j) (kp : 0 < p k) :
    CompletePanel H (E.erase p) := by
  intro x hx
  have e := top data ha wins
  by_cases ok : eval x p ≤ H p
  · apply all x
    intro w hw
    by_cases h : w = p
    · rwa [h]
    exact hx _ (mem_erase.mpr ⟨h,hw⟩)
  exfalso
  obtain ⟨l,hl⟩ : ∃ l, a l < x l := by
    by_contra! h
    exact ok ((ev_mono h p).trans_eq e)
  obtain ⟨i,diff,ip⟩ : ∃ i, l ≠ i ∧ 0 < p i := by
    by_cases s : l = j
    · subst l; exact ⟨k,ne,kp⟩
    exact ⟨j,s,jp⟩
  let y := fun d => if d = i then a d - 1 else a d
  have le (d) : y d ≤ a d := by unfold y; split <;> linarith
  have low : eval y p < H p := (ev_strict le (j:=i) (by simp [y]) ip).trans_eq e
  have hi := lt_of_not_ge ok
  have pos : 0 < eval x p - eval y p := sub_pos.mpr (low.trans hi)
  let t := (H p - eval y p)/(eval x p - eval y p)
  have tp : 0 < t := div_pos (sub_pos.mpr low) pos
  have tl : t ≤ 1 := (div_le_one pos).mpr (by linarith)
  let z := fun d => t*x d + (1-t)*y d
  have eq : eval z p = H p := by
    unfold z
    rw [mix]
    have tc : t * (eval x p - eval y p) = H p - eval y p := div_mul_cancel₀ _ pos.ne'
    linarith
  have sat : ∀ w ∈ E, eval z w ≤ H w := by
    intro w hw
    by_cases same : w = p
    · subst w; exact eq.le
    have xy := mul_le_mul_of_nonneg_left (hx w (mem_erase.mpr ⟨same,hw⟩)) tp.le
    have yy := mul_le_mul_of_nonneg_left ((ev_mono le w).trans (data.1 a ha w trivial))
      (sub_nonneg.mpr tl)
    unfold z
    rw [mix]
    linarith
  have bad := dominated data (all _ sat) wins (eq.trans e.symm) l
  have yl : y l = a l := by simp [y,diff]
  unfold z at bad
  rw [yl] at bad
  linarith only [bad,mul_pos tp (sub_pos.mpr hl)]

omit [DecidableEq D] in
theorem upper {m : ℕ} (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (all : CompletePanel H E) :
    ∃ F : Finset (D → ℕ), F.card ≤ E.card + A.card ∧ Determines H m F := by
  choose w hw hp using (fun a h => ha a h)
  let B := A.attach.image (fun a => w a.val a.property)
  have le : B.card ≤ A.card := card_image_le.trans (by simp)
  refine ⟨E ∪ B,(card_union_le _ _).trans (Nat.add_le_add_left le _),?_⟩
  apply (spare_iff A H _ m room data ha).mpr
  refine ⟨fun x hx => all x (fun p h => hx _ (mem_union_left _ h)),?_⟩
  intro a h T _
  exact ⟨w a h,mem_union_right _ (mem_image.mpr ⟨⟨a,h⟩,mem_attach _ _,rfl⟩),hw a h,
    fun j _ => hp a h j⟩

theorem lower [Nontrivial D] {m : ℕ} (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (det : Determines H m E) :
    ∃ F : Finset (D → ℕ), F ⊆ E ∧ CompletePanel H F ∧ F.card + A.card ≤ E.card := by
  obtain ⟨full,strict⟩ := (spare_iff A H E m room data ha).mp det
  obtain ⟨j,k,ne⟩ := exists_pair_ne D
  have two : ({j,k} : Finset D).card + A.card ≤ m+1 := by rw [card_pair ne]; omega
  choose w hw win pos using (fun a : ↥A => strict a.val a.property {j,k} two)
  have inj : Function.Injective w := by
    intro a b e
    by_contra h
    have ne : a.val ≠ b.val := fun q => h (Subtype.ext q)
    have ab := win a b.val b.property ne.symm
    rw [e] at ab
    exact (win b a.val a.property ne).not_ge ab.le
  let B := A.attach.image w
  have sub : B ⊆ E := by
    rintro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact hw a
  have n : B.card = A.card := by unfold B; rw [card_image_of_injective _ inj,card_attach]
  have erase (S : Finset (D → ℕ)) (hs : S ⊆ B) : CompletePanel H (E \ S) := by
    induction S using Finset.induction_on with
    | empty => simpa [CompletePanel] using full
    | @insert p S _ ih =>
      obtain ⟨a,_,rfl⟩ := mem_image.mp (hs (mem_insert_self p S))
      rw [show E \ insert (w a) S = (E \ S).erase (w a) by ext; simp; tauto]
      exact remove_strict data (ih (fun _ h => hs (mem_insert_of_mem h))) a.property (win a) ne
        (pos a j (by simp)) (pos a k (by simp))
  refine ⟨E \ B,sdiff_subset,erase B (Subset.refl _),?_⟩
  rw [card_sdiff_of_subset sub,n]
  have := card_le_card sub
  omega

theorem sharp [Nontrivial D] {m : ℕ} (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (n : ℕ) :
    (∃ E : Finset (D → ℕ), E.card ≤ n ∧ Determines H m E) ↔
    (∃ F : Finset (D → ℕ), F.card + A.card ≤ n ∧ CompletePanel H F) := by
  constructor
  · rintro ⟨E,e,d⟩
    obtain ⟨F,_,c,b⟩ := lower room data ha d
    exact ⟨F,b.trans e,c⟩
  rintro ⟨F,b,c⟩
  obtain ⟨E,e,d⟩ := upper room data ha c
  exact ⟨E,e.trans b,d⟩

#print axioms sharp
end Graviterra.Facets

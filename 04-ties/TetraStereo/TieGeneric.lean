module
public import TetraStereo.TieRational

/-!
# Graviterra · Simultaneous rank completion in an integral cone

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Each proper test subspace forbids at most one integer along a suitable
line. Repeating this avoidance step builds a finite list whose prefixes
saturate the possible gain in rank against every auxiliary subspace.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Filter
variable {D : Type} [Fintype D]

abbrev Space (D : Type) := Submodule ℝ (D → ℝ)
def hull (U : Set (D → ℕ)) : Space D := Submodule.span ℝ (vector '' U)
def cols (S : Finset (D → ℕ)) := hull (S : Set (D → ℕ))
def rk (S : Space D) := finrank ℝ S

omit [Fintype D] in
lemma hull_mono {V W : Set (D → ℕ)} (s : V ⊆ W) : hull V ≤ hull W :=
  Submodule.span_mono (Set.image_mono s)

omit [Fintype D] in
lemma hull_union (V W : Set (D → ℕ)) : hull (V ∪ W) = hull V ⊔ hull W := by
  simp only [hull,Set.image_union,Submodule.span_union]

omit [Fintype D] in
lemma away (B : Space D) (x y : D → ℕ) (h : vector x ∉ B ∨ vector y ∉ B) :
    ∀ᶠ n : ℕ in atTop, vector (n • x + y) ∉ B := by
  have line (n : ℕ) : vector (n • x + y) = (n:ℝ) • vector x + vector y := by
    funext j
    simp [vector,nsmul_eq_mul]
  by_cases e : ∃ n : ℕ, vector (n • x + y) ∈ B
  · obtain ⟨m,hm⟩ := e
    filter_upwards [eventually_gt_atTop m] with n hn g
    rw [line] at hm g
    have a := B.sub_mem g hm
    rw [add_sub_add_right_eq_sub,← sub_smul] at a
    have ne : (n:ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.ne')
    have u := (B.smul_mem_iff ne).mp a
    have v := B.sub_mem hm (B.smul_mem (m:ℝ) u)
    rw [add_sub_cancel_left] at v
    exact h.elim (fun k => k u) (fun k => k v)
  exact Eventually.of_forall fun n hn => e ⟨n,hn⟩

omit [Fintype D] in
lemma fresh (R : Set (D → ℕ)) (ne : R.Nonempty)
    (closed : ∀ x ∈ R, ∀ y ∈ R, ∀ n : ℕ, n • x + y ∈ R)
    (L : Finset (Space D)) : ∃ w ∈ R, ∀ B ∈ L, ¬ hull R ≤ B → vector w ∉ B := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨ne.choose,ne.choose_spec,by simp⟩
  | @insert B L _ ih =>
    obtain ⟨y,hy,g⟩ := ih
    by_cases s : hull R ≤ B
    · refine ⟨y,hy,?_⟩
      intro C h b
      rcases mem_insert.mp h with rfl|f
      · exact (b s).elim
      exact g C f b
    obtain ⟨x,hx,a⟩ : ∃ x ∈ R, vector x ∉ B := by
      by_contra! bad
      apply s
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact bad x hx
    have t : ∀ᶠ n : ℕ in atTop, ∀ C ∈ L, ¬ hull R ≤ C → vector (n • x + y) ∉ C := by
      apply L.eventually_all.mpr
      intro C h
      by_cases z : hull R ≤ C
      · exact Eventually.of_forall fun _ f => (f z).elim
      exact (away C x y (.inr (g C h z))).mono fun _ b _ => b
    obtain ⟨n,hn,f⟩ := ((away B x y (.inl a)).and t).exists
    refine ⟨_,closed x hx y hy n,?_⟩
    intro C h c
    rcases mem_insert.mp h with rfl|h
    · exact hn
    exact f C h c

lemma generic (R : Set (D → ℕ)) (ne : R.Nonempty)
    (closed : ∀ x ∈ R, ∀ y ∈ R, ∀ n : ℕ, n • x + y ∈ R)
    (L : Finset (Space D)) (n : ℕ) :
    ∃ P : Finset (D → ℕ), (P : Set (D → ℕ)) ⊆ R ∧ P.card ≤ n ∧
      ∀ s ≤ n, ∃ S ⊆ P, S.card ≤ s ∧ ∀ B ∈ L,
        min (rk (B ⊔ hull R)) (rk B + s) ≤ rk (B ⊔ cols S) := by
  classical
  induction n generalizing L with
  | zero =>
    refine ⟨∅,by simp,le_rfl,?_⟩
    intro s h
    refine ⟨∅,Subset.rfl,by simp,fun B _ => ?_⟩
    exact (min_le_right _ _).trans (by
      rw [Nat.eq_zero_of_le_zero h,add_zero]
      exact Submodule.finrank_mono le_sup_left)
  | succ n ih =>
    obtain ⟨w,hw,new⟩ := fresh R ne closed L
    let W := Submodule.span ℝ {vector w}
    let extend : Space D → Space D := fun B => B ⊔ W
    obtain ⟨P,inside,c,all⟩ := ih (L.image extend)
    refine ⟨insert w P,by rw [coe_insert];exact Set.insert_subset hw inside,
      (card_insert_le _ _).trans (Nat.succ_le_succ c),?_⟩
    rintro (_|s) hs
    · exact ⟨∅,empty_subset _,by simp,fun B _ => (min_le_right _ _).trans
        (by rw [add_zero];exact Submodule.finrank_mono le_sup_left)⟩
    obtain ⟨S,sub,count,g⟩ := all s (Nat.le_of_succ_le_succ hs)
    refine ⟨insert w S,insert_subset_insert w sub,
      (card_insert_le _ _).trans (Nat.succ_le_succ count),?_⟩
    intro B hB
    by_cases e : hull R ≤ B
    · rw [sup_eq_left.mpr e]
      exact (min_le_left _ _).trans (Submodule.finrank_mono le_sup_left)
    have h := g (extend B) (mem_image_of_mem _ hB)
    have a : extend B ⊔ hull R = B ⊔ hull R := by
      have sub : W ≤ hull R := Submodule.span_mono
        (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem vector hw))
      rw [show extend B = B ⊔ W from rfl,sup_assoc,sup_eq_right.mpr sub]
    have b : rk (extend B) = rk B + 1 :=
      Submodule.finrank_sup_span_singleton (new B hB e)
    have t : B ⊔ cols (insert w S) = extend B ⊔ cols S := by
      simp only [cols,hull,coe_insert,Set.image_insert_eq,Submodule.span_insert,extend,W,sup_assoc]
    rw [a,b,add_right_comm,add_assoc] at h
    rw [t]
    exact h

lemma representative (R : Set (D → ℕ))
    (closed : ∀ x ∈ R, ∀ y ∈ R, ∀ n : ℕ, n • x + y ∈ R) (L : Finset (Space D)) :
    ∃ P : Finset (D → ℕ), (P : Set (D → ℕ)) ⊆ R ∧ P.card ≤ dim R ∧
      ∀ s : ℕ, ∃ S ⊆ P, S.card ≤ s ∧ ∀ B ∈ L,
        min (rk (B ⊔ hull R)) (rk B + s) ≤ rk (B ⊔ cols S) := by
  rcases R.eq_empty_or_nonempty with rfl|h
  · refine ⟨∅,by simp,by simp,fun s => ⟨∅,Subset.rfl,by simp,fun B _ => ?_⟩⟩
    simpa only [cols,coe_empty] using min_le_left (rk (B ⊔ hull ∅)) (rk B + s)
  obtain ⟨P,p,c,w⟩ := generic R h closed L (dim R)
  refine ⟨P,p,c,fun s => ?_⟩
  obtain ⟨S,sub,a,b⟩ := w (min (dim R) s) (min_le_left ..)
  refine ⟨S,sub,a.trans (min_le_right ..),?_⟩
  intro B hB
  have l : rk (B ⊔ hull R) ≤ rk B + dim R := Submodule.finrank_add_le_finrank_add_finrank _ _
  have k := b B hB
  omega

#print axioms representative
end Graviterra.Ties
end

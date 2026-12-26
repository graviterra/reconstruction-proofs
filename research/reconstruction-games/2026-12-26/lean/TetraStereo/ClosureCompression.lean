module
public import TetraStereo.ClosureCover

@[expose] public section
/-!
# Graviterra • Compressed common-rival spectra

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The incidence cycles are unchanged. Rival rows can be compressed when
only a finite horizon is requested. Each test checks one bit per incidence.
-/

noncomputable section
namespace Graviterra.Cycles.Compress
open Graviterra.Capped Finset
open scoped Classical

variable {P J D : Type} [Fintype P] {K : Set (Set P)} {T : ℕ}

def small (B : J → Set (Inc K)) (M : Inc K → ℕ) : P ⊕ J → Inc K → ℝ
  | .inl i, v => base K (.inl i) v + if High i v then (M v : ℝ) - 2 else 0
  | .inr j, v => if v ∈ B j then M v else 0

def questions (P J : Type) : Set (P ⊕ J) := Set.range Sum.inr

def visible (B : J → Set (Inc K)) := summary (small B (fun _ => 2))

variable {B : J → Set (Inc K)} {M : Inc K → ℕ}

theorem target (i : P) (v : Inc K) :
    small B M (.inl i) v = scores M id (fun _ => 1) (.inl i) v := by
  simp [small,base,table,scores]
  split_ifs <;> ring

theorem coarse (m : ∀ v, 2 ≤ M v) : Models (visible B) (small B M) := by
  let two : Inc K → ℕ := fun _ => 2
  have lift (a : P ⊕ J) (v : Inc K) :
      small B M a v = rescale (M v) 1 (small B two a v) := by
    cases a with
    | inl i =>
      rw [target,transform]
      simp [two,small,base,table]
    | inr j =>
      simp [small,two]
      split_ifs <;> norm_num [rescale]
  have lv (a : P ⊕ J) (v : Inc K) :
      small B two a v = 0 ∨ small B two a v = 1 ∨ small B two a v = 2 := by
    cases a with
    | inl i => simpa [small,two] using level (Sum.inl i) v
    | inr j => by_cases hj : v ∈ B j <;> simp [small,two,hj]
  have cmp (a b : P ⊕ J) (v : Inc K) :
      small B two a v ≤ small B two b v ↔ small B M a v ≤ small B M b v := by
    have high := m v
    rw [lift,lift]
    rcases lv a v with e|e|e <;> rcases lv b v with k|k|k <;>
      rw [e,k] <;> norm_num [rescale] <;> omega
  intro X a
  change (∀ d, ∃ b ∈ X, small B two a d ≤ small B two b d) ↔ _
  simp only [cmp]

variable (en : Enough step B T)

include en in
theorem win_lift {i : P} {n : ℕ} (bound : n ≤ T)
    (win : Win (small B M) (.inl i) (questions P J) n) :
    Win (scores M id (fun _ => 1)) (.inl i) (rivals K) n := by
  obtain ⟨x,size,beat⟩ := win
  refine ⟨x,size,?_⟩
  rintro _ ⟨I,rfl⟩
  let X := univ.filter fun v => x v ≠ 0 ∧ v ∈ I.val
  have cost : X.card ≤ T := by
    have each : ∑ _ ∈ X, (1 : ℕ) ≤ ∑ v ∈ X, x v :=
      sum_le_sum fun v hv => Nat.pos_of_ne_zero (mem_filter.mp hv).2.1
    simpa using each.trans ((sum_le_sum_of_subset (subset_univ X)).trans (size.trans bound))
  have ok : ∀ v ∈ X, step v ∉ X := by
    intro v hv hw
    exact apart v (mem_filter.mp hv).2.2 (mem_filter.mp hw).2.2
  have pick : ∃ j, (X : Set (Inc K)) ⊆ B j := by
    by_cases ne : X.Nonempty
    · exact en.cover X ne cost ok
    obtain ⟨v,_⟩ := includes (K := K) i
    obtain ⟨j,_⟩ := en.sep (step v) v (fun e => step_diff v (congrArg own e))
    exact ⟨j,by simp [not_nonempty_iff_eq_empty.mp ne]⟩
  obtain ⟨j,hj⟩ := pick
  apply lt_of_lt_of_le (beat _ ⟨j,rfl⟩)
  apply sum_le_sum
  intro v _
  by_cases zero : x v = 0
  · simp [zero]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [target]
  apply sub_le_sub_left
  by_cases mem : v ∈ I.val
  · have high := hj (show v ∈ X from mem_filter.mpr ⟨mem_univ _,zero,mem⟩)
    simp [small,scores,mem,high]
  · simp [small,scores,mem]
    split <;> simp

include en in
theorem win_small {i : P} {t : P → ℕ} (h : allowed K t) {n : ℕ} (le : t i + 2 ≤ n) :
    Win (small B (height 2 h)) (.inl i) (questions P J) n := by
  obtain ⟨v,hv⟩ := includes (K := K) i
  refine word v (step v) (k := t i + 1) (by omega) ?_
  rintro _ ⟨j,rfl⟩
  have positive : (0 : ℝ) ≤ (↑(t i + 1 : ℕ) : ℝ) * height 2 h (step v) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [target,target]
  by_cases mem : v ∈ B j
  · have ent : (height 2 h v : ℝ) <
        1 + (↑(t i + 1 : ℕ) : ℝ) * height 2 h (step v) := by
      exact_mod_cast (window (by decide : 0 < 2) h hv).2
    simp only [scores,small,id_eq,disjoint hv,ite_false,hv,ite_true,next_high hv,mem,
      en.apart j v mem,sub_zero]
    linarith
  · simp only [scores,small,id_eq,disjoint hv,ite_false,hv,ite_true,next_high hv,mem,sub_zero]
    split_ifs <;> linarith

def behind (B : J → Set (Inc K)) (v : Inc K) : Set (P ⊕ J) :=
  Sum.inr '' {j | v ∉ B j}

theorem owner {v : Inc K} {i : P} (hv : own v = some i) :
    (.inl i) ∉ visible B (behind B v) := by
  intro h
  obtain ⟨_,⟨j,hj,rfl⟩,le⟩ := h v
  change v ∉ B j at hj
  norm_num [small,base,table,hj,hv,disjoint hv] at le

include en in
theorem can_cover {v : Inc K} {i : P} (hv : own v = some i) (a : P ⊕ J) :
    a ∈ visible B (insert (.inl i) (behind B (step v))) := by
  intro w
  have le : small B (fun _ => 2) a w ≤ 2 := by
    cases a with
    | inl k => simpa [small] using base_bound (Sum.inl k) w
    | inr j => by_cases h : w ∈ B j <;> simp [small,h]
  by_cases eq : w = step v
  · subst w
    exact ⟨_,Set.mem_insert _ _,by simpa [small,base,table,next_high hv] using le⟩
  · obtain ⟨j,high,out⟩ := en.sep w _ eq
    exact ⟨.inr j,Or.inr ⟨j,out,rfl⟩,by simpa [small,high] using le⟩

variable [Fintype D] [Fintype J] {s : P ⊕ J → D → ℝ}

include en in
theorem no_cycle (cx : Complex K) (model : Models (visible B) s)
    (X : Set P) (late : ∀ i ∈ X, ¬ Win s (.inl i) (questions P J) 2) : X ∈ K := by
  by_contra no
  obtain ⟨g,hg⟩ := nonface cx no
  let U := {v : Inc K // grp v = g}
  have who (v : U) : ∃ i ∈ X, own v.val = some i := by
    have hv := (congrArg (fun u : Group K => own v.val ∈ u.val) v.property).mp v.val.property
    obtain ⟨i,hi,eq⟩ := hg hv
    exact ⟨i,hi,eq.symm⟩
  choose i hi ho using who
  have ne : (univ : Finset U).Nonempty := by
    obtain ⟨a,ha,_⟩ := g.property.1
    exact ⟨⟨⟨(g,a),ha⟩,rfl⟩,mem_univ _⟩
  choose p hp using fun v => probe model (owner (B := B) (ho v))
  have peak (v : U) : ∃ a, ∀ x, s x (p v) ≤ s a (p v) := by
    obtain ⟨a,_,h⟩ := univ.exists_max_image (fun a => s a (p v)) ⟨.inl (i v),mem_univ _⟩
    exact ⟨a,fun x => h _ (mem_univ _)⟩
  choose a ha using peak
  let gap (v : U) := s (a v) (p v) - s (.inl (i v)) (p v)
  obtain ⟨v,_,smallest⟩ := univ.exists_min_image gap ne
  let w : U := ⟨step v.val,v.property⟩
  have compare := smallest w (mem_univ _)
  unfold gap at compare
  have cover (b : P ⊕ J) := (model _ _).mp (can_cover en (ho v) b) (p w)
  have high : s (.inl (i w)) (p w) ≤ s (.inl (i v)) (p w) := by
    obtain ⟨x,h,le⟩ := cover (.inl (i w))
    rcases h with rfl|h
    · exact le
    · exact False.elim ((hp w x h).not_ge le)
  have top (b : P ⊕ J) : s b (p w) ≤ s (.inl (i v)) (p w) := by
    obtain ⟨x,h,le⟩ := cover b
    rcases h with rfl|h
    · exact le
    · exact le.trans ((hp w x h).le.trans high)
  apply late _ (hi v)
  refine word (p v) (p w) (k := 1) (by decide) ?_
  rintro _ ⟨j,rfl⟩
  push_cast
  by_cases mem : v.val ∈ B j
  · have gain := hp w _ (show Sum.inr j ∈ behind B w.val from ⟨j,en.apart _ _ mem,rfl⟩)
    linarith [ha v (.inr j),top (a w)]
  · have gain := hp v _ (show Sum.inr j ∈ behind B v.val from ⟨j,mem,rfl⟩)
    linarith [top (.inr j)]

def Truncated (C : Set (P ⊕ J) → Set (P ⊕ J)) (T : ℕ) (t : P → ℕ) :=
  ∃ (D : Type) (_ : Fintype D) (s : P ⊕ J → D → ℝ), Models C s ∧
    ∀ i n, n ≤ T → (Win s (.inl i) (questions P J) n ↔ t i + 2 ≤ n)

include en in
theorem truncated (cx : Complex K) (ht : 2 ≤ T) (t : P → ℕ) :
    Truncated (visible B) T t ↔ allowed K t := by
  constructor
  · rintro ⟨D,_,u,model,h⟩
    apply no_cycle en cx model
    intro i hi win
    change 0 < t i at hi
    have le := (h i _ ht).mp win
    omega
  · intro h
    refine ⟨Inc K,inferInstance,small B (height 2 h),coarse (lower _ _),?_⟩
    intro i n hn
    exact ⟨fun win => length_bound (fun _ => Or.inr rfl) (by decide : 0 < 2) h
      (win_lift en hn win),win_small en h⟩

/-- THREE Theorem 3. A uniform explicit bound in place of the big-O.
Each t denotes a vector of excess times above two. -/
theorem compressed [Nonempty P] (cx : Complex K) (ht : 2 ≤ T) :
    ∃ C : Set (P ⊕ Fin (count T (Fintype.card (Inc K)))) →
        Set (P ⊕ Fin (count T (Fintype.card (Inc K)))),
      Closed C ∧ ∀ t, Truncated C T t ↔ allowed K t := by
  obtain ⟨v,_⟩ := includes (K := K) (Classical.arbitrary P)
  let _ : Nonempty (Inc K) := ⟨v⟩
  obtain ⟨B,hB⟩ := enough (step (K := K)) (fun u h => step_diff u (congrArg own h))
    (by omega : 0 < T)
  exact ⟨visible B,normalized _,truncated hB cx ht⟩

end Graviterra.Cycles.Compress

module
public import TetraStereo.ClosureIntrinsic

@[expose] public section
/-!
# Graviterra • Recovering the permanent closure by lexicographic priorities

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Capped
open Finset
open scoped Classical
variable {V D : Type} {C : Set V → Set V} {A B : Set V} {i : V} {s : V → D → ℝ}

def Lex (s : V → D → ℝ) (i a : V) : List D → Prop
  | [] => False
  | d :: ds => s a d < s i d ∨ (s a d = s i d ∧ Lex s i a ds)

theorem priority (model : Models C s) (out : i ∉ permanent C A)
    (pool : Finset D) (R : Set V) (sub : R ⊆ A)
    (used : ∀ d ∉ pool, ∀ a ∈ R, s a d = s i d) :
    ∃ ds : List D, ds.Nodup ∧ (∀ d, d ∈ ds ↔ d ∈ pool) ∧ ∀ a ∈ R, Lex s i a ds := by
  induction pool using Finset.strongInductionOn generalizing R with
  | _ pool ih =>
    by_cases hR : R.Nonempty
    · have choice : ∃ F, C F = F ∧ i ∉ F ∧ R ⊆ C (insert i F) ∧ ∃ a ∈ R, a ∈ F := by
        by_contra! none
        exact out ⟨R,sub,hR,none⟩
      obtain ⟨F,fix,miss,inside,a,ha,inF⟩ := choice
      obtain ⟨d,hd⟩ := probe model (show i ∉ C F by rwa [fix])
      have mem : d ∈ pool := by
        by_contra no
        exact (hd a inF).ne (used d no a ha)
      let T := {b ∈ R | s b d = s i d}
      have used' : ∀ e ∉ pool.erase d, ∀ b ∈ T, s b e = s i e := by
        intro e he b hb
        by_cases eq : e = d
        · rw [eq]
          exact hb.2
        · exact used e (fun h => he (mem_erase.mpr ⟨eq,h⟩)) b hb.1
      obtain ⟨xs,nd,all,wins⟩ := ih _ (erase_ssubset mem) T (fun _ h => sub h.1) used'
      refine ⟨d::xs,List.nodup_cons.mpr ⟨fun h => notMem_erase _ _ ((all d).mp h),nd⟩,?_,?_⟩
      · intro e
        rw [List.mem_cons,all,mem_erase]
        by_cases eq : e = d
        · simp [eq,mem]
        · simp [eq]
      · intro b hb
        rcases (through model hd (inside hb)).lt_or_eq with lt|eq
        · exact Or.inl lt
        · exact Or.inr ⟨eq,wins b ⟨hb,eq⟩⟩
    · exact ⟨pool.toList,nodup_toList _,by simp,fun a h => False.elim (hR ⟨a,h⟩)⟩

variable [Fintype V] {L : D → Set (Set V)}

theorem lex_obstruct (cl : Closed C) (sat : ∀ d, Saturated C (L d))
    (obs : i ∈ permanent C A) (xs : List D) : ¬ ∀ a ∈ A, Lex (liftScores L) i a xs := by
  obtain ⟨B,sub,⟨x,hx⟩,block⟩ := obs
  suffices ¬ ∀ a ∈ B, Lex (liftScores L) i a xs from fun all => this fun a ha => all a (sub ha)
  induction xs with
  | nil => exact fun h => h x hx
  | cons d ds ih =>
    intro beat
    have le (a : V) (h : a ∈ B) : liftScores L a d ≤ liftScores L i d :=
      (beat a h).elim le_of_lt fun e => e.1.le
    have no : ¬ ∃ a ∈ B, liftScores L a d < liftScores L i d := by
      rintro ⟨a,ha,lt⟩
      exact (dominates cl (sat d) block).not_gt (sum_pos'
        (fun b hb => sub_nonneg.mpr (le b (Set.mem_toFinset.mp hb)))
        ⟨a,Set.mem_toFinset.mpr ha,sub_pos.mpr lt⟩)
    exact ih fun a ha => ((beat a ha).resolve_left (fun h => no ⟨a,ha,h⟩)).2

theorem lexicographic [Fintype D] (cl : Closed C) (model : Models C s)
    (sat : ∀ d, Saturated C (L d)) (inc : ∀ d, initial s d ⊆ L d) :
    i ∉ permanent C A ↔ ∃ ds : List D, ds.Nodup ∧ (∀ d, d ∈ ds) ∧
      ∀ a ∈ A, Lex (liftScores L) i a ds := by
  constructor
  · intro out
    obtain ⟨xs,hnd,all,win⟩ := priority (refined cl model L sat inc) out univ A Set.Subset.rfl
      (fun d h => False.elim (h (mem_univ d)))
    exact ⟨xs,hnd,fun d => (all d).mpr (mem_univ _),win⟩
  · rintro ⟨ds,_,_,win⟩ h
    exact lex_obstruct cl sat h ds win

/-- A three-label example. The permanent operation can reverse an inclusion
at a single query even when the input closures agree on all singletons. -/
theorem not_monotone :
    ∃ C D : Set (Fin 3) → Set (Fin 3), Closed C ∧ Closed D ∧
      (∀ A, C A ⊆ D A) ∧ 2 ∈ permanent C {0,1} ∧ 2 ∉ permanent D {0,1} := by
  let A : Set (Fin 3) := {0,1}
  let C (X : Set (Fin 3)) := if A ⊆ X then Set.univ else X
  let D (X : Set (Fin 3)) := if X.Nontrivial then Set.univ else X
  have cl {P : Set (Fin 3) → Prop} (no : ¬ P ∅)
      (mono : ∀ X Y, X ⊆ Y → P X → P Y) [DecidablePred P] :
      Closed (fun X => if P X then Set.univ else X) := by
    refine ⟨by simp [no],?_,?_,?_⟩
    · intro X
      split <;> simp
    · intro X Y sub
      by_cases h : P X
      · simp [h,mono X Y sub h]
      · split_ifs <;> simp_all
    · intro X
      by_cases h : P X <;> simp [h]
  have sm : A.Nontrivial := ⟨0,by simp [A],1,by simp [A],by decide⟩
  refine ⟨C,D,cl (P := fun X => A ⊆ X) (by simp [A]) (fun _ _ h k => k.trans h),
    cl (P := Set.Nontrivial) (by simp) (fun _ _ h k => k.mono h),?_,?_,?_⟩
  · intro X
    by_cases h : A ⊆ X
    · simp [D,sm.mono h]
    · unfold D
      split <;> simp [C,h]
  · refine ⟨A,Set.Subset.rfl,sm.nonempty,?_⟩
    intro F fix out inc
    have forbid : ¬ A ⊆ F := by
      intro sub
      have mem : 2 ∈ C F := by simp [C,sub]
      exact out (fix ▸ mem)
    have drop : A ⊆ insert 2 F → A ⊆ F := by
      intro h x hx
      exact (h hx).resolve_left (fun eq => by subst x;simp [A] at hx)
    rw [show C (insert 2 F) = insert 2 F from ite_eq_right (mt drop forbid)] at inc
    exact False.elim (forbid (drop inc))
  · rintro ⟨B,sub,⟨a,ha⟩,obs⟩
    have diff : 2 ≠ a := by
      intro eq
      have h := sub ha
      rw [← eq] at h
      simp at h
    have two : (insert 2 {a} : Set (Fin 3)).Nontrivial :=
      ⟨2,by simp,a,by simp,diff⟩
    exact obs {a} (by simp [D]) diff (by simp [D,two]) _ ha rfl

end Graviterra.Capped

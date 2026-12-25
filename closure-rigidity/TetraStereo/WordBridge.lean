module
public import TetraStereo.Sections
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
/-!
# Graviterra · Additive words and compatible covers

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A word can be viewed either as a count vector or as an indexed list of letters.
The conversion preserves the score of every label simultaneously.
-/
noncomputable section
namespace Graviterra.Rigidity
open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Resolution
open scoped Classical

variable {V D : Type} [Fintype D] {s : V → D → ℕ} {i : V} {A : Set V} {n : ℕ}

/-- List the copies of each probe by indexing the disjoint union of its occurrences. -/
private theorem expand_word (x : Word D n) :
    ∃ w : Fin (cost x.val) → D, ∀ v : D → ℕ,
      (∑ j, v (w j)) = score v x.val := by
  let E := Σ d : D, Fin (x.val d)
  have size : Fintype.card E = cost x.val := by simp [E,cost]
  let e : Fin (cost x.val) ≃ E := (Fintype.equivFinOfCardEq size).symm
  refine ⟨fun j => (e j).1, fun v => ?_⟩
  calc
    _ = ∑ u : E, v u.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = score v x.val := by simp [E,Fintype.sum_sigma,score]

/-- Count letters without first choosing an order on the probes. -/
private theorem compress_word {k : ℕ} (w : Fin k → D) :
    ∃ x : D → ℕ, cost x = k ∧ ∀ v : D → ℕ, score v x = ∑ j, v (w j) := by
  let x (d : D) := ∑ j, if w j = d then 1 else 0
  refine ⟨x,?_,fun v => ?_⟩
  · unfold cost x
    rw [sum_comm]
    simp
  · unfold score x
    simp only [sum_mul]
    rw [sum_comm]
    simp

theorem win_iff_list : i ∉ closedBy s n A ↔
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ w : Fin k → D,
      ∀ a ∈ A, (∑ j, s a (w j)) < ∑ j, s i (w j) := by
  constructor
  · intro h
    simp only [closedBy,Set.mem_ofPred_eq,not_forall,not_exists,not_and,not_le] at h
    obtain ⟨x,hx⟩ := h
    obtain ⟨w,hw⟩ := expand_word x
    exact ⟨cost x.val,x.property.1,x.property.2,w,fun a ha => by
      rw [hw,hw]; exact hx a ha⟩
  · rintro ⟨k,hk,kn,w,hw⟩ h
    obtain ⟨x,hx,eq⟩ := compress_word w
    obtain ⟨a,ha,le⟩ := h ⟨x,by omega,by omega⟩
    change score (s i) x ≤ score (s a) x at le
    rw [eq,eq] at le
    exact (hw a ha).not_ge le

#print axioms win_iff_list

variable {C : Set V → Set V} {k : ℕ}

private theorem pad_indices (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ f : Fin n → Fin k, Function.Surjective f := by
  let f (p : Fin n) : Fin k := if h : p.val < k then ⟨p.val,h⟩ else ⟨0,hk⟩
  refine ⟨f,fun j => ⟨⟨j.val,j.isLt.trans_le hkn⟩,?_⟩⟩
  simp [f,j.isLt]

/-- A nonempty cover can be extended to any larger size by repeating a section. -/
theorem pad_cover (hk : 1 ≤ k) (hkn : k ≤ n) (h : Covers C i A k) : Covers C i A n := by
  obtain ⟨f,surj⟩ := pad_indices hk hkn
  obtain ⟨X,avoid,cover⟩ := h
  refine ⟨fun l => X (f l),fun l => avoid _,?_⟩
  intro a ha
  obtain ⟨p,hp⟩ := cover a ha
  obtain ⟨q,rfl⟩ := surj p
  exact ⟨q,hp⟩

/-- Repeating a section preserves its compatibility with all rivals. -/
theorem pad_compatible (hk : 1 ≤ k) (hkn : k ≤ n) (h : Compatible C i A k) :
    Compatible C i A n := by
  obtain ⟨f,surj⟩ := pad_indices hk hkn
  obtain ⟨X,avoid,cover,compat⟩ := h
  refine ⟨fun l => X (f l),fun l => avoid _,?_,fun l => compat _⟩
  intro a ha
  obtain ⟨p,hp⟩ := cover a ha
  obtain ⟨q,rfl⟩ := surj p
  exact ⟨q,hp⟩

/-- Each rival must lose strictly at some letter of a winning word. -/
theorem covers_of_win (_hn : 1 ≤ n) (h : i ∉ closedBy s n A) :
    Covers (closedBy s 1) i A n := by
  obtain ⟨m,hm,mn,w,hw⟩ := win_iff_list.mp h
  apply pad_cover hm mn
  refine ⟨fun p => {a | s a (w p) < s i (w p)},?_,?_⟩
  · intro p hit
    obtain ⟨a,ha,le⟩ := coordinate_of_forced hit (w p)
    exact (not_lt_of_ge le) ha
  · intro a ha
    change ∃ p, s a (w p) < s i (w p)
    by_contra! no
    exact (hw a ha).not_ge (sum_le_sum (fun p _ => no p))

/-- Compatible sections supply a word with no losses against any rival and
at least one strict win against each. No multiplicity bound is required. -/
theorem win_of_compatible (hn : 1 ≤ n) (h : Compatible (closedBy s 1) i A n) :
    i ∉ closedBy s n A := by
  obtain ⟨X,miss,cover,compat⟩ := h
  have letter (p : Fin n) : ∃ d : D, ∀ x ∈ X p, s x d < s i d := by
    by_contra! all
    apply miss p
    intro w
    obtain ⟨d,ev⟩ := sole_probe (s := s) w
    obtain ⟨a,ha,le⟩ := all d
    exact ⟨a,ha,by rw [ev,ev]; exact le⟩
  choose w hw using letter
  apply win_iff_list.mpr
  refine ⟨n,hn,le_rfl,w,?_⟩
  intro a ha
  obtain ⟨p,hp⟩ := cover a ha
  apply Finset.sum_lt_sum _ ⟨p,mem_univ p,hw p a hp⟩
  intro j _
  obtain ⟨b,hb,le⟩ := coordinate_of_forced (compat j ha) (w j)
  rcases hb with rfl | hb
  · exact le
  · exact le.trans (hw j b hb).le

#print axioms pad_cover
#print axioms pad_compatible
#print axioms covers_of_win
#print axioms win_of_compatible

end Graviterra.Rigidity
end

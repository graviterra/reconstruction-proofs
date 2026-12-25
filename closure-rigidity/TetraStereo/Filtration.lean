module
public import Mathlib.Data.Set.Basic

@[expose] public section

/-!
# Graviterra · Coloring decreasing families of closures

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A representation takes the pointwise union of a fixed family of decreasing
convex geometries. No second closure step is taken. The coloring obstruction
uses only anti-exchange and decreasingness of the constituents. The converse
uses least premises for individual roots, with no common premise required
between different stages.
-/

namespace Graviterra.Filtration

variable {V : Type*} {C : ℕ → Set V → Set V} {T r : ℕ}

/-- The other labels together force this label. -/
def Active (F : Set V → Set V) (i : V) : Prop :=
  i ∈ F {x | x ≠ i}

/-- The labels become mutually necessary at some common stage. -/
def Adj (C : ℕ → Set V → Set V) (T : ℕ) (i j : V) : Prop :=
  i ≠ j ∧ ∃ n, 1 ≤ n ∧ n ≤ T ∧ Active (C n) i ∧ Active (C n) j ∧
    i ∉ C n {x | x ≠ i ∧ x ≠ j} ∧ j ∉ C n {x | x ≠ i ∧ x ≠ j}

def Coloring (C : ℕ → Set V → Set V) (T r : ℕ) : Prop :=
  ∃ c : V → Fin r, ∀ i j, Adj C T i j → c i ≠ c j

def Decreasing (C : ℕ → Set V → Set V) (T : ℕ) : Prop :=
  ∀ m n, 1 ≤ m → m ≤ n → n ≤ T → ∀ A, C n A ⊆ C m A

def Anti (F : Set V → Set V) : Prop :=
  ∀ A i j, i ∉ F A → j ∉ F A → i ∈ F (insert j A) → j ∈ F (insert i A) → i = j

def LeastPremises (F : Set V → Set V) : Prop :=
  ∀ i, Active F i → ∃ S, i ∉ S ∧ i ∈ F S ∧ ∀ A, i ∉ A → i ∈ F A → S ⊆ A

/-- Empty-set preserving, extensive, monotone and idempotent. -/
def Closed (F : Set V → Set V) : Prop :=
  F ∅ = ∅ ∧ (∀ A, A ⊆ F A) ∧ (∀ A B, A ⊆ B → F A ⊆ F B) ∧
    (∀ A, F (F A) = F A)

def UnionAt (C : ℕ → Set V → Set V) (T : ℕ)
    (D : Fin r → ℕ → Set V → Set V) : Prop :=
  ∀ n, 1 ≤ n → n ≤ T → ∀ A i, i ∈ C n A ↔ ∃ k, i ∈ D k n A

def Representable (C : ℕ → Set V → Set V) (T r : ℕ) : Prop :=
  ∃ D : Fin r → ℕ → Set V → Set V, UnionAt C T D ∧
    (∀ k, Decreasing (D k) T) ∧
    (∀ k n, 1 ≤ n → n ≤ T → Closed (D k n) ∧ Anti (D k n))

/-- A single constituent suffices at all stages at which the item is active.
Choose at the last active stage, skipping inactive terminal stages. -/
private theorem persistent (hr : 0 < r) (P : ℕ → Fin r → Prop)
    (down : ∀ k m n, 1 ≤ m → m ≤ n → n ≤ T → P n k → P m k) :
    ∃ k, ∀ n, 1 ≤ n → n ≤ T → (∃ j, P n j) → P n k := by
  induction T with
  | zero =>
    refine ⟨⟨0, hr⟩, ?_⟩
    intro n hn h0
    omega
  | succ t ih =>
    by_cases last : ∃ j, P (t + 1) j
    · obtain ⟨k, hk⟩ := last
      exact ⟨k, fun n hn hnt _ => down k n (t + 1) hn hnt le_rfl hk⟩
    obtain ⟨k, hk⟩ := ih (fun j m n hm hmn hnt =>
      down j m n hm hmn (Nat.le_succ_of_le hnt))
    refine ⟨k, ?_⟩
    intro n hn hnt h
    have ne : n ≠ t + 1 := fun e => last (e ▸ h)
    exact hk n hn (by omega) h

private theorem one_more {i j : V} (ne : i ≠ j) :
    insert j {x | x ≠ i ∧ x ≠ j} = {x | x ≠ i} := by
  ext x
  change (x = j ∨ x ≠ i ∧ x ≠ j) ↔ x ≠ i
  constructor
  · rintro (rfl | h)
    · exact ne.symm
    · exact h.1
  · intro h
    by_cases hj : x = j
    · exact Or.inl hj
    · exact Or.inr ⟨h, hj⟩

/-- No hypotheses on the observed maps and no closure axioms on the
constituents are needed for the lower bound beyond anti-exchange. -/
theorem coloring_of_union (hr : 0 < r) (D : Fin r → ℕ → Set V → Set V)
    (un : UnionAt C T D) (down : ∀ k, Decreasing (D k) T)
    (anti : ∀ k n, 1 ≤ n → n ≤ T → Anti (D k n)) :
    Coloring C T r := by
  have pick (i : V) : ∃ k, ∀ n, 1 ≤ n → n ≤ T → Active (C n) i → Active (D k n) i := by
    obtain ⟨k, hk⟩ := persistent (T := T) hr (fun n k => Active (D k n) i)
      (fun k m n hm hmn hnt h => down k m n hm hmn hnt {x | x ≠ i} h)
    exact ⟨k, fun n hn hnt h => hk n hn hnt ((un n hn hnt _ i).mp h)⟩
  let c := fun i => Classical.choose (pick i)
  have use_color (i : V) := Classical.choose_spec (pick i)
  refine ⟨c, ?_⟩
  rintro i j ⟨ne, n, hn, hnt, ai, aj, ni, nj⟩ eq
  let A : Set V := {x | x ≠ i ∧ x ≠ j}
  have hi : i ∉ D (c i) n A := fun h => ni ((un n hn hnt A i).mpr ⟨c i, h⟩)
  have hj : j ∉ D (c i) n A := fun h => nj ((un n hn hnt A j).mpr ⟨c i, h⟩)
  apply ne
  apply anti (c i) n hn hnt A i j hi hj
  · rw [show insert j A = {x | x ≠ i} from one_more ne]
    exact use_color i n hn hnt ai
  · have swap : A = {x | x ≠ j ∧ x ≠ i} := by
      ext x
      exact and_comm
    rw [eq, swap, one_more ne.symm]
    exact use_color j n hn hnt aj


/-- Obstructions over arbitrary base sets, not just complements of pairs. -/
def Exchange (C : ℕ → Set V → Set V) (T : ℕ) (i j : V) : Prop :=
  i ≠ j ∧ ∃ n, 1 ≤ n ∧ n ≤ T ∧ ∃ A, i ∉ C n A ∧ j ∉ C n A ∧
    i ∈ C n (insert j A) ∧ j ∈ C n (insert i A)

/-- Keep only conclusions of one color in a given stage. -/
def restrictRoots (c : V → Fin r) (k : Fin r) (F : Set V → Set V)
    (A : Set V) : Set V := {i | i ∈ A ∨ i ∈ F A ∧ c i = k}

private theorem restrict_closed (c : V → Fin r) (k : Fin r)
    {F : Set V → Set V} (cl : Closed F) : Closed (restrictRoots c k F) := by
  obtain ⟨empty, extn, mono, idem⟩ := cl
  have lower (A : Set V) : A ⊆ restrictRoots c k F A := fun _ h => Or.inl h
  have upper (A : Set V) : restrictRoots c k F A ⊆ F A :=
    fun _ h => h.elim (fun a => extn A a) And.left
  refine ⟨?_, lower, ?_, ?_⟩
  · exact Set.Subset.antisymm ((upper ∅).trans empty.le) (lower ∅)
  · intro A B ab i h
    exact h.elim (fun a => Or.inl (ab a)) (fun h' => Or.inr ⟨mono A B ab h'.1, h'.2⟩)
  · intro A
    refine Set.Subset.antisymm ?_ (lower _)
    intro i h
    rcases h with h | ⟨h, col⟩
    · exact h
    · have hi := mono _ _ (upper A) h
      rw [idem A] at hi
      exact Or.inr ⟨hi, col⟩

private theorem restricted_swap {F : Set V → Set V} {c : V → Fin r} {k : Fin r}
    {A : Set V} {i j : V} (ne : i ≠ j) (notin : i ∉ restrictRoots c k F A)
    (force : i ∈ restrictRoots c k F (insert j A)) :
    i ∉ F A ∧ i ∈ F (insert j A) ∧ c i = k := by
  rcases force with h | ⟨h, col⟩
  · exact (notin (Or.inl (h.resolve_left ne))).elim
  · exact ⟨fun hi => notin (Or.inr ⟨hi, col⟩), h, col⟩

/-- The graph of *all* exchanges supplies a general upper bound. -/
theorem union_of_exchange_coloring
    (cl : ∀ n, 1 ≤ n → n ≤ T → Closed (C n)) (down : Decreasing C T)
    (c : V → Fin r) (proper : ∀ i j, Exchange C T i j → c i ≠ c j) :
    Representable C T r := by
  refine ⟨fun k n => restrictRoots c k (C n), ?_, ?_, ?_⟩
  · intro n hn hnt A i
    constructor
    · intro h
      exact ⟨c i, Or.inr ⟨h, rfl⟩⟩
    · rintro ⟨k, h | ⟨h, _⟩⟩
      · exact (cl n hn hnt).2.1 A h
      · exact h
  · intro k m n hm hmn hnt A i h
    exact h.elim Or.inl (fun h' => Or.inr ⟨down m n hm hmn hnt A h'.1, h'.2⟩)
  · intro k n hn hnt
    refine ⟨restrict_closed c k (cl n hn hnt), ?_⟩
    intro A i j ni nj hi hj
    by_contra ne
    obtain ⟨ui, vi, ci⟩ := restricted_swap ne ni hi
    obtain ⟨uj, vj, cj⟩ := restricted_swap (Ne.symm ne) nj hj
    exact proper i j ⟨ne, n, hn, hnt, A, ui, uj, vi, vj⟩ (ci.trans cj.symm)

private theorem necessary {F : Set V → Set V} (cl : Closed F)
    (least : LeastPremises F) {A : Set V} {i j : V} (ne : i ≠ j)
    (miss : i ∉ F A) (hit : i ∈ F (insert j A)) :
    Active F i ∧ i ∉ F {x | x ≠ i ∧ x ≠ j} := by
  have ni : i ∉ A := fun h => miss (cl.2.1 A h)
  have out : i ∉ insert j A := fun h => h.elim ne ni
  have act : Active F i := by
    apply cl.2.2.1 (insert j A) _ _ hit
    intro x hx eq
    exact out (eq ▸ hx)
  refine ⟨act, ?_⟩
  intro hi
  obtain ⟨S, _, hs, minimal⟩ := least i act
  have p := minimal (insert j A) out hit
  have q := minimal {x | x ≠ i ∧ x ≠ j} (fun h => h.1 rfl) hi
  apply miss
  apply cl.2.2.1 S A _ hs
  intro x hx
  exact (p hx).resolve_left (q hx).2

/-- When each active root has a least premise, every exchange is already
visible after supplying all other labels. -/
theorem adj_of_exchange (cl : ∀ n, 1 ≤ n → n ≤ T → Closed (C n))
    (least : ∀ n, 1 ≤ n → n ≤ T → LeastPremises (C n))
    {i j : V} (h : Exchange C T i j) : Adj C T i j := by
  obtain ⟨ne, n, hn, hnt, A, ni, nj, hi, hj⟩ := h
  obtain ⟨ai, mi⟩ := necessary (cl n hn hnt) (least n hn hnt) ne ni hi
  obtain ⟨aj, mj⟩ := necessary (cl n hn hnt) (least n hn hnt) ne.symm nj hj
  have swap : {x | x ≠ i ∧ x ≠ j} = {x | x ≠ j ∧ x ≠ i} := by
    ext x
    exact and_comm
  exact ⟨ne, n, hn, hnt, ai, aj, mi, swap.symm ▸ mj⟩

/-- Exact characterization, simultaneously at all positive stages through T. -/
theorem representable_iff_coloring (hr : 0 < r)
    (cl : ∀ n, 1 ≤ n → n ≤ T → Closed (C n)) (down : Decreasing C T)
    (least : ∀ n, 1 ≤ n → n ≤ T → LeastPremises (C n)) :
    Representable C T r ↔ Coloring C T r := by
  constructor
  · rintro ⟨D, un, dec, ax⟩
    exact coloring_of_union hr D un dec (fun k n hn hnt => (ax k n hn hnt).2)
  · rintro ⟨c, proper⟩
    exact union_of_exchange_coloring cl down c
      (fun i j e => proper i j (adj_of_exchange cl least e))

#print axioms coloring_of_union
#print axioms union_of_exchange_coloring
#print axioms representable_iff_coloring

end Graviterra.Filtration


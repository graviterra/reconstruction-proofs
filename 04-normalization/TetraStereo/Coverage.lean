module
public import TetraStereo.Check

@[expose] public section
/-! Graviterra · Coverage of all possible ordered tops, without any primitivity filter. -/
namespace Graviterra.Smooth
open Finset

def interval (a b : ℕ) := (List.range (b+1-a)).map (a+·)

def tops :=
  (interval 2 7).flatMap fun a =>
  (interval a ((30-a)/3)).flatMap fun b =>
  (interval b ((30-a-b)/2)).flatMap fun c =>
  (interval c (30-a-b-c)).map fun d => Q.mk a b c d

theorem interval_mem {a b i : ℕ} (ha : a ≤ i) (hb : i ≤ b) : i ∈ interval a b :=
  List.mem_map.mpr ⟨i-a,List.mem_range.mpr (by omega),by omega⟩

theorem top_mem {N : ℕ} {w q : Q} {U : Finset Q} (h : Frame N w q U) (le : N ≤ 29) :
    q ∈ tops := by
  obtain ⟨small,bd⟩ := cap h
  obtain ⟨a,b,c⟩ := h.ordered
  unfold wt at bd
  unfold tops
  exact List.mem_flatMap.mpr ⟨q.a,interval_mem small (by omega),
    List.mem_flatMap.mpr ⟨q.b,interval_mem a (by omega),
    List.mem_flatMap.mpr ⟨q.c,interval_mem b (by omega),
    List.mem_map.mpr ⟨q.d,interval_mem c (by omega),rfl⟩⟩⟩⟩

def test : List Q → List Tree → Bool
  | [], [] => true
  | q::qs, t::ts => run q (anchors q) none t && test qs ts
  | _,_ => false

def Covered (qs : List Q) : Prop := ∀ q ∈ qs, ∀ U, Safe q U → Listed q U

theorem passed (qs : List Q) (ts : List Tree) (h : test qs ts) : Covered qs := by
  induction qs generalizing ts with
  | nil => simp [Covered]
  | cons q qs ih =>
    cases ts with
    | nil => simp [test] at h
    | cons t ts =>
      simp only [test,Bool.and_eq_true] at h
      intro x hx U ok
      rcases List.mem_cons.mp hx with rfl|mem
      · exact classification ok t _ _ ok.axes (by simp) h.1
      exact ih _ h.2 x mem U ok

theorem join {a b : List Q} (ha : Covered a) (hb : Covered b) : Covered (a ++ b) := by
  intro q h
  rcases List.mem_append.mp h with h|h
  · exact ha _ h
  exact hb _ h

end Graviterra.Smooth

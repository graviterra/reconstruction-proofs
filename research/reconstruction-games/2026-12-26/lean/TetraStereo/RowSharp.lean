module
public import TetraStereo.RowHub
public import TetraStereo.AsymptoticTrial
public import TetraStereo.AsymptoticRobust

@[expose] public section
/-! Graviterra · Exact critical loss, least integer cost and canonical charged count. -/
noncomputable section
namespace Graviterra.Capped.Row
open Peel Finset Filter Topology
open scoped Classical


open Graviterra.Endpoint
variable {I : Type} [Fintype I] {U V : I → Set I} {h k : ℕ} {r : ℝ}

/-- The run, critical loss and leading term are realized with one target
and precisely the rows of the matrix as rivals. The canonical copoint
menu has the same charged count and the same leading coefficient. -/
def SharpAt (U V : I → Set I) (r : ℝ) (h : ℕ) :=
  Run U V r Set.univ h ∧
  (∀ t, 0 ≤ t → (Positive U V t ↔ t < r)) ∧
  (∀ t, 0 ≤ t → ((∃ j, possibleAt U V t j) ↔ t < r)) ∧
  ∃ (C : Set (Option I) → Set (Option I)) (c : ℝ),
    Implements C none some U V ∧ Leading U V r h c ∧
    (∀ t, 0 ≤ t → ((∃ j, Double.Guarantee C t j) ↔ t < r)) ∧
    (∀ t, 0 ≤ t → t < r → ∀ j, Double.Guarantee C t j ↔ price U V t ≤ j) ∧
    (let A : Set (Option I) := Set.range some
     let P := plus A (C:=C) (i:=none)
     let N := minus A (C:=C) (i:=none)
     Run P N r Set.univ h ∧ Leading P N r h c)

theorem sharp_of_run [Nonempty I] (hr : 0 < r) (hh : 0 < h)
    (dis : ∀ j, Disjoint (U j) (V j)) (run : Run U V r Set.univ h)
    (real : ∃ C, Implements C (none : Option I) some U V) : SharpAt U V r h := by
  obtain ⟨C,cl,eq⟩ := real
  have pos := run.cut hr hh
  have cut (t) (ht : 0 ≤ t) : (∃ j, possibleAt U V t j) ↔ t < r :=
    (integral_positive ht).trans (pos t ht)
  have link (t) (ht : 0 ≤ t) (j) : Double.Guarantee C t j ↔ possibleAt U V t j :=
    (eq t ht (fun _ => 1) j).symm
  have crit (t) (ht : 0 ≤ t) : (∃ j, Double.Guarantee C t j) ↔ t < r :=
    (exists_congr (link t ht)).trans (cut t ht)
  have least (t) (ht : 0 ≤ t) (lt : t < r) (j) :
      Double.Guarantee C t j ↔ price U V t ≤ j := by
    rw [link t ht]
    let S := {n | possibleAt U V t n}
    have ne : S.Nonempty := (cut t ht).mpr lt
    constructor
    · exact fun e => Nat.sInf_le (s:=S) e
    · intro le
      obtain ⟨z,sz,hz⟩ := (show possibleAt U V t (price U V t) from Nat.sInf_mem ne)
      exact ⟨z,sz.trans le,hz⟩
  have ha := (critical_degree dis (fun t ht => (pos t ht).mpr) hr
    (fun p => lt_irrefl _ ((pos _ hr.le).mp p))).1
  obtain ⟨c,lead⟩ := run.leading hr ha hh
  have least' : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j, Double.Guarantee C (r-δ) j ↔
      price U V (r-δ) ≤ j :=
    (small_delta hr).mono fun δ hd => least _ (sub_nonneg.mpr hd.2.1) (sub_lt_self _ hd.1)
  obtain ⟨a,b,_⟩ := Graviterra.Cost.closure_rates
    (A:=Set.range some) (i:=none) (W:=fun δ => price U V (r-δ))
    cl hr lead.1.ne' crit least' (h:=h) lead.2.2.1
  exact ⟨run,pos,cut,C,c,⟨cl,eq⟩,lead,crit,least,⟨a,b⟩⟩

/-- ONE §5. Equality in the row bound for every positive round count h
at either threshold, with no labels other than the target and rivals. -/
theorem sharp (hk : 0 < k) (hh : 0 < h) (b : Bool) :
    SharpAt (I:=Label h k) (P b) (N b) (rate k b) h ∧
    (h:ℝ)*(1+max (rate k b) (1/rate k b)) = Fintype.card (Label h k) := by
  let _ : NeZero h := ⟨hh.ne'⟩
  exact ⟨sharp_of_run (rate_pos hk b) hh (separate b) (groups hk b h) (unmarked hk b),
    size hk b h⟩

theorem both (hk : 0 < k) (hh : 0 < h) :
    SharpAt (I:=Label h k) (P false) (N false) (1/k) h ∧
    SharpAt (I:=Label h k) (P true) (N true) k h ∧
    Fintype.card (Label h k) = h*(k+1) := by
  exact ⟨(sharp hk hh false).1,(sharp hk hh true).1,by simp [Label]⟩

theorem Hub.exact (hr : 0 < r) (e : (k:ℝ)*r^2=1) :
    SharpAt (Hub.P k) (Hub.N k) r 1 :=
  sharp_of_run hr one_pos (Hub.separate k) (Hub.single hr e) (Hub.unmarked k)

end Graviterra.Capped.Row

module
public import TetraStereo.CostLimit
public import TetraStereo.EndpointClassification

/-! # Graviterra · Prescribing the exact leading term at any positive algebraic threshold

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped IntermediateField Classical
namespace Graviterra.Cost
open Graviterra.Capped

/-- There is a finite closure with the prescribed threshold and cost asymptotic.
Every label except the target is a rival. The second equivalence concerns
all budgets and defines the minimum, including any rounding effects. -/
def Realized (r : ℝ) (h : ℕ) (c : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (C : Set (Option I) → Set (Option I)) (W : ℝ → ℕ),
    Closed C ∧
    (∀ t : ℝ, 0 ≤ t → ((∃ k, Double.Guarantee C t k) ↔ t < r)) ∧
    (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, Double.Guarantee C (r-δ) k ↔ W δ ≤ k) ∧
    Tendsto (fun δ => δ^h*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 c)

variable {r c : ℝ} {h : ℕ}

theorem signed_realization {I : Type} [Fintype I] [Nonempty I] {P N : I → Set I}
    (dis : ∀ e, Disjoint (P e) (N e)) (sep : ∀ e f, e ≠ f → ∃ a, a ∈ P e ∧ a ∈ N f)
    (hr : 0 < r) (hc : 0 < c) (hh : 0 < h)
    (d : Dual (signed P N r) h c) (u : Primal (signed P N r) h c) : Realized r h c := by
  have no (e f) (hd : Disjoint (P e) (N f)) : e = f := by
    by_contra hn
    obtain ⟨a,b,g⟩ := sep e f hn
    exact Set.disjoint_left.mp hd b g
  have anti (e f) (sub : P e ⊆ P f) : P f ⊆ P e := by
    have eq := no e f (Disjoint.mono_left sub (dis f))
    rw [eq]
  obtain ⟨C,cl,he⟩ := no_markers P N dis anti (fun e f g => (no e f g) ▸ Set.Subset.rfl)
  have eq (t : ℝ) (ht : 0 ≤ t) (k) : Double.Guarantee C t k ↔ budget P N t k :=
    (he t ht (fun _ => 1) k).symm
  obtain ⟨W,hW,hlim⟩ := limit d u hc hh
  refine ⟨I,inferInstance,inferInstance,C,W,cl,?_,?_,hlim⟩
  · intro t ht
    simp only [eq t ht]
    exact threshold d u hc hh t
  · filter_upwards [Ioo_mem_nhdsGT hr] with δ hd k
    exact (eq _ (sub_nonneg.mpr hd.2.le) k).trans (hW δ hd.1 k)

theorem Plan.realized (plan : Plan r h c) (hr : 0 < r) (hc : 0 < c) (hh : 0 < h) :
    Realized r h c := by
  obtain ⟨I,_,P,N,hp,hs,d,u⟩ := plan
  let _ : Nonempty I := ⟨hs.choose⟩
  obtain ⟨p,_,U,V,counts,hsep⟩ := copy_words P N hp hs
  obtain ⟨dis,sep⟩ := marked (fun i j => (counts i j).2.2) hsep
  exact signed_realization dis sep hr hc hh (clone_dual counts d) (clone_primal counts u)

/-- GAMES §§5–6. Simultaneous prescription of the loss threshold, order
and leading coefficient. The only exceptional order is one. -/
theorem prescription (hr : 0 < r) (alg : IsAlgebraic ℚ r) (hh : 0 < h)
    (hc : 0 < c) (mem : c ∈ ℚ⟮r⟯)
    (boundary : h = 1 → 1+r < c ∨ (c = 1+r ∧ ∃ q : ℚ, (q:ℝ) = r)) :
    Realized r h c := by
  obtain _ | k := h
  · omega
  by_cases b : k = 0 → 1+r < c
  · exact (plans hr alg k hc mem b).realized hr hc hh
  push Not at b
  obtain ⟨rfl,le⟩ := b
  obtain ⟨rfl,hq⟩ := (boundary rfl).resolve_left (not_lt.mpr le)
  obtain ⟨I,hI,hi,C,W,w⟩ := (Endpoint.rational_iff hr).mp hq
  exact ⟨I,hI,hi,C,W,w.closed,w.threshold,w.least,by simpa using w.leading⟩

/-- Sharp classification on the positive elements of the specified
number field. Membership is supplied, not inferred, here. -/
theorem field_spectrum (hr : 0 < r) (alg : IsAlgebraic ℚ r) (hh : 0 < h)
    (hc : 0 < c) (mem : c ∈ ℚ⟮r⟯) :
    Realized r h c ↔ (h = 1 → 1+r < c ∨ (c = 1+r ∧ ∃ q : ℚ, (q:ℝ) = r)) := by
  refine ⟨?_,prescription hr alg hh hc mem⟩
  rintro ⟨I,_,_,C,W,cl,cut,least,lim⟩ rfl
  have bad (k) : ¬ Endpoint.Budget C none (Set.range some) r k :=
    fun w => (lt_irrefl r) ((cut r hr.le).mp ⟨k,w⟩)
  obtain ⟨le,hq⟩ := Endpoint.coefficient cl hr bad W
    (least.mono fun _ x => (x _).mpr le_rfl) (c:=c) (by simpa using lim)
  exact le.lt_or_eq.imp_right fun e => ⟨e.symm,hq e.symm⟩

end Graviterra.Cost

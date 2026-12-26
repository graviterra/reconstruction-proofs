module
public import TetraStereo.AsymptoticCloning
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

open Capped
def SharpRealized (r : ℝ) (h : ℕ) (c : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (C : Set (Option I) → Set (Option I)) (W : ℝ → ℕ),
    Closed C ∧
    (∀ t : ℝ, 0 ≤ t → ((∃ k, Double.Guarantee C t k) ↔ t < r)) ∧
    (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, Double.Guarantee C (r-δ) k ↔ W δ ≤ k) ∧
    Tendsto (fun δ => δ^h*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ δ in 𝓝[>] (0:ℝ), c+ρ*δ^Peel.exponent r < δ^h*(W δ:ℝ))

theorem signed_sharp {I : Type} [Fintype I] [Nonempty I] {P N : I → Set I}
    (dis : ∀ e, Disjoint (P e) (N e)) (sep : ∀ e f, e ≠ f → ∃ a, a ∈ P e ∧ a ∈ N f)
    (hr : 0 < r) (hc : 0 < c) (hh : 0 < h)
    (d : Dual (signed P N r) h c) (u : Primal (signed P N r) h c)
    (sp : Spike (signed P N r) h c (minpoly ℚ r).natDegree) : SharpRealized r h c := by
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
  refine ⟨I,inferInstance,inferInstance,C,W,cl,?_,?_,hlim,?_⟩
  · intro t ht
    simp only [eq t ht]
    exact threshold d u hc hh t
  · filter_upwards [Ioo_mem_nhdsGT hr] with δ hd k
    exact (eq _ (sub_nonneg.mpr hd.2.le) k).trans (hW δ hd.1 k)
  obtain ⟨ρ,hρ,bad⟩ := sp
  refine ⟨ρ,hρ,(bad.and_eventually (Ioo_mem_nhdsGT hr)).mono ?_⟩
  rintro δ ⟨no,hd⟩
  exact lt_of_not_ge fun le => no (cheap_of_budget hd.1 ((hW δ hd.1 _).mpr le_rfl) le)

theorem SharpPlan.sharp (plan : SharpPlan r h c) (hr : 0 < r) (hc : 0 < c) (hh : 0 < h) :
    SharpRealized r h c := by
  obtain ⟨I,_,P,N,hp,hs,d,u,s,_⟩ := plan
  let _ : Nonempty I := ⟨hs.choose⟩
  obtain ⟨p,_,U,V,counts,hsep⟩ := copy_words P N hp hs
  obtain ⟨dis,sep⟩ := marked (fun i j => (counts i j).2.2) hsep
  exact signed_sharp dis sep hr hc hh (clone_dual counts d) (clone_primal counts u)
    (clone_spike counts s)


theorem endpoint_sharp {x : ℚ} (hr : 0 < (x:ℝ)) : SharpRealized x 1 (1+(x:ℝ)) := by
  have hx : 0 < x.num := Rat.num_pos.mpr (by exact_mod_cast hr)
  have hh : (x.num.natAbs:ℤ) = x.num := Int.natAbs_of_nonneg hx.le
  have hp : 0 < x.num.natAbs := Int.natAbs_pos.mpr hx.ne'
  have hq := x.den_pos
  have he : (x.num.natAbs:ℝ) = (x:ℝ) * x.den := by
    rw [← Int.cast_natCast,hh]
    exact_mod_cast (Rat.mul_den_eq_num x).symm
  obtain ⟨C,h,_,_,hits,_⟩ := Endpoint.rational_construction hp hq x.reduced he
  let a : ℝ := (x.num.natAbs+x.den:ℕ)
  have ap : 0 < a := by unfold a;positivity
  refine ⟨Fin (x.num.natAbs+x.den),inferInstance,⟨⟨0,by omega⟩⟩,C,_,h.closed,h.threshold,
    h.least,by simpa using h.leading,a/4,by positivity,?_⟩
  have eq : (minpoly ℚ (x:ℝ)).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr ⟨x,rfl⟩
  have e := hits (a/2) (by positivity) (by change a/2 < a;linarith)
  refine (e.and_eventually (Ioo_mem_nhdsGT hr)).mono ?_
  rintro δ ⟨cost,hd⟩
  simp only [Peel.exponent,eq,Nat.cast_one,inv_one,Real.rpow_one,pow_one]
  have g := congrArg (fun t : ℝ => t*δ) cost
  simp only [sub_mul,div_mul_cancel₀ _ hd.1.ne'] at g
  linarith [mul_pos ap hd.1]

/-- THREE-LIMIT §§4–6, including the prescribed coefficient and rational
endpoint. In every case the scaled excess is positive on a sequence at
the predicted order, stronger than a nonvanishing absolute error. -/
theorem sharp_prescription (hr : 0 < r) (alg : IsAlgebraic ℚ r) (hh : 0 < h)
    (hc : 0 < c) (mem : c ∈ ℚ⟮r⟯)
    (boundary : h = 1 → 1+r < c ∨ (c = 1+r ∧ ∃ q : ℚ, (q:ℝ) = r)) :
    SharpRealized r h c := by
  obtain _ | k := h
  · omega
  by_cases b : k = 0 → 1+r < c
  · exact (sharp_plans hr alg k hc mem b).sharp hr hc hh
  push Not at b
  obtain ⟨rfl,le⟩ := b
  obtain ⟨rfl,q,rfl⟩ := (boundary rfl).resolve_left (not_lt.mpr le)
  exact endpoint_sharp hr


end Graviterra.Cost

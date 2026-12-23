module
public import TetraStereo.Primal
public import TetraStereo.ResidueIndex

/-! # Graviterra · Support from the incident columns at an arbitrary simple top
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Adapter
open Finset Matrix Graviterra.EdgeIndex Graviterra.Height Graviterra.Criterion
open scoped Classical

def TopEdge (w : Fin 14 → Fin 4 → ℕ) (q p : Fin 4 → ℕ) :=
  p ∈ D w q ∧ p ≠ q ∧ ∃ f : Point →ₗ[ℝ] ℝ, f (counts p) = f (counts q) ∧
    ∀ x ∈ D w q, x ≠ p → x ≠ q → f (counts q) < f (counts x)

/-- The columns give exactly the displacements from the adjacent contacts
to the top, with no condition on the rest of the digit set. -/
structure Steps (w : Fin 14 → Fin 4 → ℕ) (q : Fin 4 → ℕ) (A : Edge) : Prop where
  forward : ∀ p, TopEdge w q p → ∃ j, counts q - counts p = (edge A).col j
  backward : ∀ j, ∃ i, TopEdge w q (w i) ∧ counts q - counts (w i) = (edge A).col j

variable {A : Edge} {N : ℕ} {w : Fin 14 → Fin 4 → ℕ} {q : Fin 4 → ℕ}

private def price : Point →ₗ[ℝ] ℝ := evalF (fun _ => 1)

private theorem price_eq (x : Fin 4 → ℕ) : price (counts x) = (Replication.FiniteBudget.cost x : ℝ) := by
  simp [price,eval_counts,Replication.FiniteBudget.total,Replication.FiniteBudget.cost]

private theorem cheaper (h : Geometric N w q) (x : Fin 4 → ℕ) (hx : x ∈ D w q) (ne : x ≠ q) :
    price (counts x) < price (counts q) := by
  rw [price_eq,price_eq]
  have top := h.2.1
  rcases hx with rfl|rfl|⟨i,rfl⟩
  · rw [show Replication.FiniteBudget.cost (0 : Fin 4 → ℕ) = 0 from by simp [Replication.FiniteBudget.cost]]
    exact_mod_cast Nat.zero_lt_of_lt top
  · exact (ne rfl).elim
  exact_mod_cast lt_of_le_of_lt (h.1 i).2 top

private theorem private_form (h : Geometric N w q) (p : Fin 4 → ℕ) (hp : p ∈ D w q) (ne : p ≠ q) :
    ∃ g : Point →ₗ[ℝ] ℝ, g (counts p) = 0 ∧ 0 < g (counts q) ∧
      ∀ y ∈ D w q, y ≠ p → y ≠ q → 0 ≤ g (counts y) ∧
        (price (counts p) = price (counts y) → 0 < g (counts y)) := by
  rcases hp with rfl|rfl|⟨i,rfl⟩
  · refine ⟨price,by rw [show counts (0 : Fin 4 → ℕ) = 0 by ext; simp [counts],map_zero],?_,?_⟩
    · rw [price_eq]
      exact_mod_cast Nat.zero_lt_of_lt h.2.1
    rintro y (rfl|rfl|⟨j,rfl⟩) nz nq
    · exact (nz rfl).elim
    · exact (nq rfl).elim
    have py : 0 < price (counts (w j)) := by rw [price_eq]; exact_mod_cast (h.1 j).1
    exact ⟨py.le,fun _ => py⟩
  · exact (ne rfl).elim
  obtain ⟨g,z,c,win⟩ := (primal_iff.mpr h).2.2.2.2
  refine ⟨evalF (g i),by rw [eval_counts,z],by rw [eval_counts]; exact win i,?_⟩
  rintro y (rfl|rfl|⟨j,rfl⟩) a b
  · have py : 0 < price (counts (w i)) := by rw [price_eq]; exact_mod_cast (h.1 i).1
    rw [show counts (0 : Fin 4 → ℕ) = 0 by ext; simp [counts],map_zero,map_zero]
    exact ⟨le_rfl,fun t => (py.ne' t).elim⟩
  · exact (b rfl).elim
  rw [eval_counts]
  have py := c i j (by intro eq; subst i; exact a rfl)
  exact ⟨py.le,fun _ => py⟩

private theorem perturb (S : Finset (Fin 4 → ℕ)) (a b : (Fin 4 → ℕ) → ℝ)
    (nonneg : ∀ x ∈ S, 0 ≤ a x)
    (tie : ∀ x ∈ S, a x = 0 → 0 < b x) :
    ∃ L : ℝ, ∀ m ≥ L, ∀ x ∈ S, 0 < m * a x + b x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨L,t⟩ := ih (fun y hy => nonneg y (mem_insert_of_mem hy))
      (fun y hy => tie y (mem_insert_of_mem hy))
    refine ⟨max L (1 - b x / a x),?_⟩
    intro m hm y hy
    rcases mem_insert.mp hy with rfl|hy
    · rcases (nonneg _ (mem_insert_self _ _)).eq_or_lt with zero|pos
      · simpa only [← zero,mul_zero,zero_add] using tie _ (mem_insert_self _ _) zero.symm
      have bd := (le_max_right _ _).trans hm
      have p : -b y / a y < m := by rw [neg_div]; linarith
      linarith [(div_lt_iff₀ pos).mp p]
    exact t m ((le_max_left _ _).trans hm) y hy

private theorem isolate (h : Geometric N w q) (p : Fin 4 → ℕ) (hp : p ∈ D w q) (ne : p ≠ q)
    (f : Point →ₗ[ℝ] ℝ) (eq : f (counts p) = f (counts q))
    (support : ∀ x ∈ D w q, x ≠ q → f (counts q) ≤ f (counts x))
    (largest : ∀ x ∈ D w q, x ≠ q → f (counts x) = f (counts q) →
      price (counts x) ≤ price (counts p)) : TopEdge w q p := by
  obtain ⟨g,gp,gq,other⟩ := private_form h p hp ne
  let F : Point →ₗ[ℝ] ℝ := (price (counts q) - price (counts p)) • g - g (counts q) • price
  have d (x) : F (counts x) - F (counts q) =
      (price (counts p) - price (counts x)) * g (counts q) +
      (price (counts q) - price (counts p)) * g (counts x) := by
    change ((price (counts q) - price (counts p)) * g (counts x) - g (counts q) * price (counts x)) -
      ((price (counts q) - price (counts p)) * g (counts q) - g (counts q) * price (counts q)) = _
    ring
  have fpeq : F (counts p) = F (counts q) := sub_eq_zero.mp (by rw [d,gp];ring)
  let S := (finD w q).toFinset.filter (fun x => x ≠ p ∧ x ≠ q)
  have mem (x) : x ∈ S ↔ x ∈ D w q ∧ x ≠ p ∧ x ≠ q := by simp [S]
  obtain ⟨L,t⟩ := perturb S (fun x => f (counts x) - f (counts q))
      (fun x => F (counts x) - F (counts q)) (by
        intro x hx
        obtain ⟨a,_,b⟩ := (mem x).mp hx
        exact sub_nonneg.mpr (support x a b)) (by
        intro x hx tie
        obtain ⟨hx,np,nq⟩ := (mem x).mp hx
        rw [d]
        obtain ⟨gx,same⟩ := other x hx np nq
        have drop := sub_pos.mpr (cheaper h p hp ne)
        rcases (largest x hx nq (sub_eq_zero.mp tie)).eq_or_lt with e|l
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr e.le) gq.le)
            (mul_pos drop (same e.symm))
        exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr l) gq) (mul_nonneg drop.le gx))
  let H : Point →ₗ[ℝ] ℝ := L • f + F
  refine ⟨hp,ne,H,?_,?_⟩
  · change L * f (counts p) + F (counts p) = L * f (counts q) + F (counts q)
    rw [eq,fpeq]
  intro x hx np nq
  change L * f (counts q) + F (counts q) < L * f (counts x) + F (counts x)
  linarith [t L le_rfl x ((mem x).mpr ⟨hx,np,nq⟩)]

/-- Any linear functional that increases from the top to some digit must
already increase on one incident edge. -/
private theorem upper_of_incident (h : Geometric N w q)
    (g : Point →ₗ[ℝ] ℝ) (incident : ∀ p, TopEdge w q p → g (counts p) ≤ g (counts q))
    (x : Fin 4 → ℕ) (hx : x ∈ D w q) : g (counts x) ≤ g (counts q) := by
  by_contra! high
  have ne : x ≠ q := by intro eq; subst x; exact lt_irrefl _ high
  let S := (finD w q).toFinset.erase q
  have mem (y) : y ∈ S ↔ y ≠ q ∧ y ∈ D w q := by simp [S]
  let r (y : Fin 4 → ℕ) := (g (counts y) - g (counts q)) / (price (counts q) - price (counts y))
  obtain ⟨z,hz,m⟩ := exists_max_image S r ⟨x,(mem x).mpr ⟨ne,hx⟩⟩
  let T := S.filter (fun y => r y = r z)
  obtain ⟨p,hp,maxp⟩ := exists_max_image T (fun y => price (counts y))
    ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨hps,eqp⟩ := mem_filter.mp hp
  obtain ⟨np,hp⟩ := (mem p).mp hps
  let f : Point →ₗ[ℝ] ℝ := -(g + r z • price)
  have tied (y) (hy : y ∈ D w q) (ny : y ≠ q) :
      f (counts y) = f (counts q) ↔ r y = r z := by
    unfold r
    rw [div_eq_iff (sub_pos.mpr (cheaper h _ hy ny)).ne']
    change -(g (counts y) + r z * price (counts y)) =
      -(g (counts q) + r z * price (counts q)) ↔
      g (counts y) - g (counts q) = r z * (price (counts q) - price (counts y))
    constructor <;> intro a <;> linarith
  have edge := isolate h p hp np f ((tied p hp np).mpr eqp) (by
    intro y hy ny
    have b := (div_le_iff₀ (sub_pos.mpr (cheaper h _ hy ny))).mp (m y ((mem y).mpr ⟨ny,hy⟩))
    change -(g (counts q) + r z * price (counts q)) ≤ -(g (counts y) + r z * price (counts y))
    linarith) (by
    intro y hy ny eq
    exact maxp y (mem_filter.mpr ⟨(mem y).mpr ⟨ny,hy⟩,(tied y hy ny).mp eq⟩))
  have pp : 0 < r p := by
    rw [eqp]
    exact lt_of_lt_of_le (div_pos (sub_pos.mpr high) (sub_pos.mpr (cheaper h x hx ne)))
      (m x ((mem x).mpr ⟨ne,hx⟩))
  have inc := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr (cheaper h p hp np))).mp pp)
  exact inc.not_ge (incident p edge)

/-- Each digit is below the top in the coordinates of the incident columns.
This assertion requires no unimodularity or index restriction. -/
theorem support_of_edges (r : Geometric N w q) (reg : A.det ≠ 0) (e : Steps w q A) :
    (∀ j, ∃ i, counts q - counts (w i) = (edge A).col j) ∧
    (∀ x ∈ D w q, ∃ t : Point, 0 ≤ t ∧ edge A *ᵥ t = counts q - counts x) := by
  refine ⟨fun j => ?_,fun x hx => ?_⟩
  · obtain ⟨i,_,eq⟩ := e.backward j
    exact ⟨i,eq⟩
  have inj : Function.Injective (edge A).mulVecLin :=
    Matrix.mulVec_injective_of_det_ne_zero (regular reg)
  let B := LinearEquiv.ofBijective (edge A).mulVecLin
    ⟨inj,LinearMap.surjective_of_injective inj⟩
  refine ⟨B.symm (counts q - counts x),?_,B.apply_symm_apply _⟩
  intro i
  let g : Point →ₗ[ℝ] ℝ := (LinearMap.proj i).comp B.symm.toLinearMap
  have incident (p) (hp : TopEdge w q p) : g (counts p) ≤ g (counts q) := by
    obtain ⟨j,eq⟩ := e.forward p hp
    have col : (edge A).col j = B (Pi.single j 1) := (Matrix.mulVec_single_one _ _).symm
    rw [← sub_nonneg,← map_sub,eq,col]
    change 0 ≤ (B.symm (B (Pi.single j 1))) i
    rw [B.symm_apply_apply]
    by_cases h : i = j
    · subst i; simp
    simp [h]
  change 0 ≤ g (counts q - counts x)
  rw [map_sub]
  exact sub_nonneg.mpr (upper_of_incident r g incident x hx)

#print axioms support_of_edges
end Graviterra.Adapter

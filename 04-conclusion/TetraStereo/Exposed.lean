module
public import TetraStereo.BasisNormalize

/-! # Graviterra · A lattice basis of exposed edges gives the supporting orthant
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion Graviterra.Smooth
open scoped Classical
open Replication.Fourteen (P)

def TopEdge (w : Family) (q p : Counts) :=
  p ∈ D w q ∧ p ≠ q ∧ ∃ f : P →+ ℝ, f (embed p) = f (embed q) ∧
    ∀ x ∈ D w q, x ≠ p → x ≠ q → f (embed q) < f (embed x)

/-- With coordinates in a signed lattice basis, a displacement on a
negative coordinate ray may initially have any integral length. -/
def Direction (q p : Counts) (E : P ≃+ P) (i : Fin 4) :=
  E (embed p) i < E (embed q) i ∧ ∀ j, j ≠ i → E (embed p) j = E (embed q) j

/-- The exposed edges have precisely the four negative coordinate
directions. There is no condition on nonincident points. -/
structure SmoothAt (w : Family) (q : Counts) (E : P ≃+ P) : Prop where
  forward : ∀ p, TopEdge w q p → ∃ i, Direction q p E i
  backward : ∀ i, ∃ p, TopEdge w q p ∧ Direction q p E i

variable {N : ℕ} {w : Family} {q : Counts} {E : P ≃+ P}

def price : P →+ ℝ := (Int.castAddHom ℝ).comp amount

def reading (E : P ≃+ P) (j : Fin 4) : P →+ ℝ where
  toFun z := (E z j : ℝ)
  map_zero' := by simp
  map_add' := by intros; simp

theorem price_eq (x : Counts) : price (embed x) = (Replication.FiniteBudget.cost x : ℝ) := by
  simp [price,weight_embed]

theorem cheaper (h : Geometric N w q) (x : Counts) (hx : x ∈ D w q) (ne : x ≠ q) :
    price (embed x) < price (embed q) := by
  rw [price_eq,price_eq]
  have top := h.2.1
  rcases hx with rfl|rfl|⟨i,rfl⟩
  · rw [show Replication.FiniteBudget.cost (0 : Counts) = 0 from by simp [Replication.FiniteBudget.cost]]
    exact_mod_cast Nat.zero_lt_of_lt top
  · exact (ne rfl).elim
  exact_mod_cast lt_of_le_of_lt (h.1 i).2 top

theorem private_form (h : Geometric N w q) (p : Counts) (hp : p ∈ D w q) (ne : p ≠ q) :
    ∃ g : P →+ ℝ, g (embed p) = 0 ∧ 0 < g (embed q) ∧
      ∀ y ∈ D w q, y ≠ p → y ≠ q → 0 ≤ g (embed y) ∧
        (price (embed p) = price (embed y) → 0 < g (embed y)) := by
  rcases hp with rfl|rfl|⟨i,rfl⟩
  · refine ⟨price,by rw [show embed 0 = 0 from rfl,map_zero],?_,?_⟩
    · rw [price_eq]
      exact_mod_cast Nat.zero_lt_of_lt h.2.1
    rintro y (rfl|rfl|⟨j,rfl⟩) nz nq
    · exact (nz rfl).elim
    · exact (nq rfl).elim
    have py : 0 < price (embed (w j)) := by rw [price_eq]; exact_mod_cast (h.1 j).1
    exact ⟨py.le,fun _ => py⟩
  · exact (ne rfl).elim
  obtain ⟨g,z,c,win⟩ := (primal_iff.mpr h).2.2.2.2
  refine ⟨evaluate (g i),by rw [evaluate_embed,z],by rw [evaluate_embed]; exact win i,?_⟩
  rintro y (rfl|rfl|⟨j,rfl⟩) a b
  · have py : 0 < price (embed (w i)) := by rw [price_eq]; exact_mod_cast (h.1 i).1
    rw [show embed 0 = 0 from rfl,map_zero,map_zero]
    exact ⟨le_rfl,fun t => (py.ne' t).elim⟩
  · exact (b rfl).elim
  rw [evaluate_embed]
  have py := c i j (by intro eq; subst i; exact a rfl)
  exact ⟨py.le,fun _ => py⟩

theorem perturb (S : Finset Counts) (a b : Counts → ℝ)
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

theorem isolate (h : Geometric N w q) (p : Counts) (hp : p ∈ D w q) (ne : p ≠ q)
    (f : P →+ ℝ) (eq : f (embed p) = f (embed q))
    (support : ∀ x ∈ D w q, x ≠ q → f (embed q) ≤ f (embed x))
    (largest : ∀ x ∈ D w q, x ≠ q → f (embed x) = f (embed q) →
      price (embed x) ≤ price (embed p)) : TopEdge w q p := by
  obtain ⟨g,gp,gq,other⟩ := private_form h p hp ne
  let F : P →+ ℝ := {
    toFun := fun z => (price (embed q) - price (embed p)) * g z - g (embed q) * price z
    map_zero' := by simp
    map_add' := by intros; rw [map_add,map_add]; ring }
  have d (x) : F (embed x) - F (embed q) =
      (price (embed p) - price (embed x)) * g (embed q) +
      (price (embed q) - price (embed p)) * g (embed x) := by
    change ((price (embed q) - price (embed p)) * g (embed x) - g (embed q) * price (embed x)) -
      ((price (embed q) - price (embed p)) * g (embed q) - g (embed q) * price (embed q)) = _
    ring
  have fpeq : F (embed p) = F (embed q) := sub_eq_zero.mp (by rw [d,gp];ring)
  let S := (finD w q).toFinset.filter (fun x => x ≠ p ∧ x ≠ q)
  have mem (x) : x ∈ S ↔ x ∈ D w q ∧ x ≠ p ∧ x ≠ q := by simp [S]
  obtain ⟨L,t⟩ := perturb S (fun x => f (embed x) - f (embed q))
      (fun x => F (embed x) - F (embed q)) (by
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
  let H : P →+ ℝ := {
    toFun := fun z => L * f z + F z
    map_zero' := by simp
    map_add' := by intros; rw [map_add,map_add]; ring }
  refine ⟨hp,ne,H,?_,?_⟩
  · change L * f (embed p) + F (embed p) = L * f (embed q) + F (embed q)
    rw [eq,fpeq]
  intro x hx np nq
  change L * f (embed q) + F (embed q) < L * f (embed x) + F (embed x)
  linarith [t L le_rfl x ((mem x).mpr ⟨hx,np,nq⟩)]

/-- A coordinate violating support would already increase along a top edge.
Maximize the ratio of its increase to the price drop. Resolve ties by
choosing the largest price and perturbing by its private exposing form. -/
theorem support_of_edges (h : Geometric N w q) (e : SmoothAt w q E) :
    EdgeBasis w q E := by
  refine ⟨?_,fun i => ?_⟩
  · intro x hx j
    by_contra! outside
    have ne : x ≠ q := by intro eq; subst x; exact lt_irrefl _ outside
    let g := reading E j
    have high : g (embed q) < g (embed x) := Int.cast_lt.mpr outside
    let S := (finD w q).toFinset.erase q
    have mem (y) : y ∈ S ↔ y ≠ q ∧ y ∈ D w q := by simp [S]
    let r (y : Counts) := (g (embed y) - g (embed q)) / (price (embed q) - price (embed y))
    obtain ⟨z,hz,m⟩ := exists_max_image S r ⟨x,(mem x).mpr ⟨ne,hx⟩⟩
    let T := S.filter (fun y => r y = r z)
    obtain ⟨p,hp,maxp⟩ := exists_max_image T (fun y => price (embed y))
      ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
    obtain ⟨hps,eqp⟩ := mem_filter.mp hp
    obtain ⟨np,hp⟩ := (mem p).mp hps
    let f : P →+ ℝ := {
      toFun := fun y => -(g y + r z * price y)
      map_zero' := by simp
      map_add' := by intros; rw [map_add,map_add]; ring }
    have tied (y) (hy : y ∈ D w q) (ny : y ≠ q) :
        f (embed y) = f (embed q) ↔ r y = r z := by
      unfold r
      rw [div_eq_iff (sub_pos.mpr (cheaper h _ hy ny)).ne']
      change -(g (embed y) + r z * price (embed y)) =
        -(g (embed q) + r z * price (embed q)) ↔
        g (embed y) - g (embed q) = r z * (price (embed q) - price (embed y))
      constructor <;> intro a <;> linarith
    have edge := isolate h p hp np f ((tied p hp np).mpr eqp) (by
      intro y hy ny
      have b := (div_le_iff₀ (sub_pos.mpr (cheaper h _ hy ny))).mp (m y ((mem y).mpr ⟨ny,hy⟩))
      change -(g (embed q) + r z * price (embed q)) ≤ -(g (embed y) + r z * price (embed y))
      linarith) (by
      intro y hy ny eq
      exact maxp y (mem_filter.mpr ⟨(mem y).mpr ⟨ny,hy⟩,(tied y hy ny).mp eq⟩))
    have pp : 0 < r p := by
      rw [eqp]
      exact lt_of_lt_of_le (div_pos (sub_pos.mpr high) (sub_pos.mpr (cheaper h x hx ne)))
        (m x ((mem x).mpr ⟨ne,hx⟩))
    have inc := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr (cheaper h p hp np))).mp pp)
    have inc' : E (embed q) j < E (embed p) j := Int.cast_lt.mp inc
    obtain ⟨i,di,rest⟩ := e.forward p edge
    by_cases ji : j = i
    · subst j; exact di.not_ge inc'.le
    exact inc'.ne' (rest _ ji)
  obtain ⟨p,hp,dir⟩ := e.backward i
  exact ⟨p,hp.1,dir⟩

#print axioms support_of_edges

end Graviterra.Normal
end

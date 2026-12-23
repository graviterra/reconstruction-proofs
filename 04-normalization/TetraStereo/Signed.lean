module
public import TetraStereo.Core
public import TetraStereo.Primal
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Graviterra · Signed integral top directions and descent
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion Replication.FiniteBudget
open Replication.Fourteen (P axis row)
open scoped Classical

abbrev Counts := Fin 4 → ℕ
abbrev Family := Fin 14 → Counts
def embed (x : Counts) : P := fun i => x i

/-- Signed edge coordinates. The top supports every coordinate and
every coordinate ray actually occurs. The adjacent points could a priori
be the origin or at any positive lattice distance. -/
structure EdgeBasis (w : Family) (q : Counts) (E : P ≃+ P) : Prop where
  upper : ∀ x ∈ D w q, ∀ j, E (embed x) j ≤ E (embed q) j
  directions : ∀ i, ∃ x ∈ D w q, E (embed x) i < E (embed q) i ∧
    ∀ j, j ≠ i → E (embed x) j = E (embed q) j

variable {N : ℕ} {w : Family} {q : Counts} {E : P ≃+ P}

/- Adapted from the supporting half-space lemma in Reverse.lean. -/
variable {J : Type} [Fintype J]
private theorem trapped (A : Set (J → ℕ)) (S : Finset (J → ℕ)) (ne : S.Nonempty)
    (step : ∀ x ∈ S, ∃ p ∈ A, ∃ y ∈ S, ∀ j, y j + y j = x j + p j) :
    ∃ x ∈ S, Hull A x := by
  let closed := fun T : Finset (J → ℕ) =>
    T.Nonempty ∧ ∀ x ∈ T, ∃ p ∈ A, ∃ y ∈ T, ∀ j, y j + y j = x j + p j
  let family := S.powerset.filter closed
  have fam : S ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S), ne, step⟩
  obtain ⟨T,hT,minT⟩ := exists_min_image family card ⟨S,fam⟩
  obtain ⟨inc,nT,nextT⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp inc
  obtain ⟨x,hx⟩ := nT
  refine ⟨x,sub hx,?_⟩
  intro f b support
  let U := T.filter (fun z => b ≤ total f z)
  have nonempty : U.Nonempty := by
    obtain ⟨z,hz,maxz⟩ := exists_max_image T (total f) ⟨x,hx⟩
    obtain ⟨p,hp,y,hy,e⟩ := nextT z hz
    have eq := double_total f e
    have := support p hp
    have := maxz y hy
    exact ⟨z,mem_filter.mpr ⟨hz,by linarith⟩⟩
  have su : U ⊆ T := filter_subset _ _
  have member : U ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans su sub), nonempty, ?_⟩
    intro z hz
    obtain ⟨p,hp,y,hy,e⟩ := nextT z (su hz)
    have eq := double_total f e
    have := (mem_filter.mp hz).2
    have := support p hp
    exact ⟨p,hp,y,mem_filter.mpr ⟨hy,by linarith⟩,e⟩
  have eq := eq_of_subset_of_card_le su (minT U member)
  have : x ∈ U := eq.symm ▸ hx
  exact (mem_filter.mp this).2


theorem strict_lower (h : Config N w q) (e : EdgeBasis w q E) (x : Counts)
    (win : ∀ (g : Fin 14 → Fin 4 → ℝ), (∀ i, total (g i) (w i) = 0) →
      (∀ i j, i ≠ j → 0 < total (g i) (w j)) → (∀ i, 0 < total (g i) q) →
      ∀ i, 0 < total (g i) x) (j : Fin 4) : E (embed q) j ≤ E (embed x) j := by
  obtain ⟨budget,later,parity,hull,g,zero,positive,exit⟩ := h
  by_contra! low
  let M := max (cost x) (cost q)
  let W := (univ : Finset (Word (Fin 4) M)).image (fun z => z.val)
  let S := W.filter fun z => (∀ i, 0 < total (g i) z) ∧ E (embed z) j < E (embed q) j
  have feasible (z) : z ∈ W ↔ 0 < cost z ∧ cost z ≤ M := by
    constructor
    · intro hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      exact u.property
    · intro h
      exact mem_image.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩
  have pos (z : Counts) (hz : ∀ i, 0 < total (g i) z) : 0 < cost z := by
    by_contra! neg
    have hl (i) : z i ≤ cost z := single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have eq : z = 0 := funext fun i => Nat.eq_zero_of_le_zero ((hl i).trans neg)
    have := hz 0
    simp [eq,total] at this
  have good := win g zero positive exit
  have ne : S.Nonempty := ⟨x,mem_filter.mpr
    ⟨(feasible x).mpr ⟨pos x good,le_max_left _ _⟩,good,low⟩⟩
  have move : ∀ z ∈ S, ∃ p ∈ D w q, ∃ y ∈ S, ∀ j, y j + y j = z j + p j := by
    intro z hz
    obtain ⟨p,hp,eq⟩ := parity (oddSet z)
    have bound : cost p ≤ cost q := by
      rcases hp with rfl|rfl|⟨i,rfl⟩
      · simp [cost]
      · exact le_rfl
      · exact (budget i).2.trans later.le
    have nonneg (i) : 0 ≤ total (g i) p := by
      rcases hp with rfl|rfl|⟨k,rfl⟩
      · simp [total]
      · exact (exit i).le
      by_cases a : i = k
      · subst k; exact (zero i).ge
      exact (positive _ _ a).le
    let y : Counts := fun j => (z j+p j)/2
    have twice (k) : y k + y k = z k + p k := by
      have par : k ∈ oddSet p ↔ k ∈ oddSet z := by rw [eq]
      simp only [oddSet,mem_filter,mem_univ,true_and] at par
      dsimp [y]
      omega
    obtain ⟨hzW,zpos,zlow⟩ := mem_filter.mp hz
    have yp (i) : 0 < total (g i) y := by
      linarith [zpos i,nonneg i,double_total (g i) twice]
    have cost_y : y ∈ W := by
      have := double_cost twice
      have := (feasible z).mp hzW
      have : cost q ≤ M := le_max_right _ _
      exact (feasible y).mpr ⟨pos y yp,by omega⟩
    refine ⟨p,hp,y,mem_filter.mpr ⟨cost_y,yp,?_⟩,twice⟩
    have em : embed y + embed y = embed z + embed p := by
      funext k
      simp only [Pi.add_apply,embed]
      exact_mod_cast twice k
    have a := congrArg E em
    rw [map_add,map_add] at a
    have b := congrFun a j
    simp only [Pi.add_apply] at b
    have := e.upper p hp j
    omega
  obtain ⟨z,hz,t⟩ := trapped (D w q) S ne move
  obtain ⟨_,zpos,zlow⟩ := mem_filter.mp hz
  rcases hull _ t with rfl|rfl|⟨i,rfl⟩
  · have := zpos 0
    simp [total] at this
  · exact lt_irrefl _ zlow
  exact (zpos i).ne (zero i).symm

theorem pair_floor (h : Geometric N w q) (e : EdgeBasis w q E)
    (i k : Fin 14) (ne : i ≠ k) (j : Fin 4) :
    E (embed q) j ≤ E (embed (w i)) j + E (embed (w k)) j := by
  have eq : embed (w i + w k) = embed (w i) + embed (w k) := by funext l; simp [embed]
  have b := strict_lower (primal_iff.mpr h) e (w i+w k) (by
    intro g z c _ s
    have t : total (g s) (w i+w k) = total (g s) (w i) + total (g s) (w k) := by
      simp [total,add_mul,sum_add_distrib]
    rw [t]
    by_cases a : s = i
    · subst s; rw [z,zero_add]; exact c _ _ ne
    by_cases b : s = k
    · subst s; rw [z,add_zero]; exact c _ _ a
    exact add_pos (c _ _ a) (c _ _ b)) j
  rwa [eq,map_add,Pi.add_apply] at b

theorem signed_nonnegative (h : Geometric N w q) (e : EdgeBasis w q E) :
    ∀ x ∈ D w q, ∀ j, 0 ≤ E (embed x) j := by
  rintro x (rfl|rfl|⟨i,rfl⟩) j
  · simp [show embed 0 = 0 from rfl]
  · have b := e.upper 0 (Or.inl rfl) j
    simpa only [show embed 0 = 0 from rfl,map_zero,Pi.zero_apply] using b
  obtain ⟨k,hk⟩ := exists_ne i
  have := e.upper (w k) (.inr (.inr ⟨k,rfl⟩)) j
  have := pair_floor h e i k hk.symm j
  omega

theorem transported_parity (h : Geometric N w q) (E : P ≃+ P) (t : P) :
    ∃ x ∈ D w q, ∀ j, E (embed x) j % 2 = t j % 2 := by
  obtain ⟨x,hx,eq⟩ := h.2.2.1 (univ.filter fun j => E.symm t j % 2 = 1)
  let z : P := fun j => ((x j : ℤ) - E.symm t j) / 2
  have em : embed x = E.symm t + z + z := by
    funext j
    have par : j ∈ oddSet x ↔ j ∈ univ.filter (fun k => E.symm t k % 2 = 1) := by rw [eq]
    simp only [oddSet,mem_filter,mem_univ,true_and] at par
    simp only [embed, Pi.add_apply,z]
    omega
  refine ⟨x,hx,fun j => ?_⟩
  rw [em,map_add,map_add,E.apply_symm_apply,Pi.add_apply,Pi.add_apply]
  omega

theorem positive_contacts (h : Geometric N w q) (e : EdgeBasis w q E)
    (r : Fin 14) (i : Fin 4) : 0 < E (embed (w r)) i := by
  obtain ⟨j,k,a,b,c⟩ := (show ∀ i : Fin 4, ∃ j k : Fin 4, j ≠ i ∧ k ≠ i ∧ k ≠ j
    from by decide) i
  let t : P := fun l => if l = i then E (embed q) i + 1 else
      if l = j then 1 else E (embed (w r)) k + 1
  obtain ⟨x,hx,p⟩ := transported_parity h E t
  have pi := p i
  have pj := p j
  have pk := p k
  simp only [t,ite_eq_left rfl,ite_eq_right a,ite_eq_right b,ite_eq_right c] at pi pj pk
  have ne : E (embed x) i ≠ E (embed q) i := by omega
  have drop := lt_of_le_of_ne (e.upper x hx i) ne
  rcases hx with rfl|rfl|⟨s,rfl⟩
  · simp [show embed 0 = 0 from rfl] at pj
  · exact (ne rfl).elim
  have rs : r ≠ s := by intro eq; subst s; omega
  have := pair_floor h e r s rs i
  omega

theorem top_positive (h : Geometric N w q) (e : EdgeBasis w q E) (i : Fin 4) :
    0 < E (embed q) i := by
  obtain ⟨x,hx,hi,_⟩ := e.directions i
  exact lt_of_le_of_lt (signed_nonnegative h e x hx i) hi

def evaluate (f : Fin 4 → ℝ) : P →+ ℝ where
  toFun z := ∑ j, (z j : ℝ) * f j
  map_zero' := by simp
  map_add' := by intros; simp [add_mul,sum_add_distrib]

theorem evaluate_embed (f : Fin 4 → ℝ) (x : Counts) : evaluate f (embed x) = total f x := by
  simp [evaluate,embed,total]

/-- Integral points of the supporting half-spaces transfer through any
signed basis, without assuming positivity of the inverse matrix. -/
theorem signed_hull (h : Geometric N w q) (E : P ≃+ P) (z : P)
    (hz : ∀ (f : P →+ ℝ) (b : ℝ), (∀ x ∈ D w q, b ≤ f (E (embed x))) → b ≤ f z) :
    ∃ x ∈ D w q, E (embed x) = z := by
  let x : Counts := fun i => (E.symm z i).toNat
  have ex : embed x = E.symm z := by
    funext i
    apply Int.toNat_of_nonneg
    let proj : P →+ ℝ := {
      toFun := fun y => (E.symm y i : ℝ)
      map_zero' := by simp
      map_add' := by intros; simp }
    have b : (0 : ℝ) ≤ E.symm z i := hz proj 0 (by
      intro y _
      simp [proj,embed])
    exact_mod_cast b
  refine ⟨x,(primal_iff.mpr h).2.2.2.1 x ?_,by rw [ex,E.apply_symm_apply]⟩
  intro f b hb
  rw [← evaluate_embed,ex]
  apply hz ((evaluate f).comp E.symm.toAddMonoidHom) b
  intro y hy
  simpa only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,E.symm_apply_apply,evaluate_embed]
    using hb y hy

/-- Every unit step is a contact. Neither primitivity nor nonadjacency
to the origin is a hypothesis. -/
theorem primitive_anchors (h : Geometric N w q) (e : EdgeBasis w q E) (i : Fin 4) :
    ∃ r, E (embed (w r)) = E (embed q) - axis i := by
  obtain ⟨p,hp,drop,other⟩ := e.directions i
  let k := E (embed q) i - E (embed p) i
  have pos : 1 ≤ k := by unfold k; omega
  have a : k • (E (embed q) - axis i) = (k-1) • E (embed q) + E (embed p) := by
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply]
    simp only [zsmul_eq_mul,Int.cast_id]
    by_cases he : j = i
    · subst j
      simp [axis,k]
      ring
    simp [axis,he,other j he]
    ring
  obtain ⟨x,hx,hxq⟩ := signed_hull h E (E (embed q) - axis i) (by
    intro f b support
    have eq := congrArg f a
    rw [map_zsmul,map_add,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at eq
    have ke : ((k-1 : ℤ) : ℝ) = (k : ℝ) - 1 := by simp
    rw [ke] at eq
    have pp := support p hp
    have qq := support q (.inr (.inl rfl))
    have pk : (1:ℝ) ≤ k := by exact_mod_cast pos
    nlinarith)
  have diff (j) := congrFun hxq j
  rcases hx with rfl|rfl|⟨r,rfl⟩
  · obtain ⟨j,hj⟩ := exists_ne i
    have t := diff j
    simp only [show embed 0 = 0 from rfl,map_zero,Pi.zero_apply,Pi.sub_apply,axis,ite_eq_right hj,
      sub_zero] at t
    exact ((top_positive h e j).ne t).elim
  · have t := diff i
    simp [axis] at t
    omega
  exact ⟨r,hxq⟩

#print axioms pair_floor
#print axioms positive_contacts
#print axioms primitive_anchors

end Graviterra.Normal
end

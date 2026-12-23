module
public import TetraStereo.Signed

/-! # Graviterra · Transport to the ordered frame of the classification
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion Graviterra.Smooth
open Replication.Fourteen (P axis row)
open scoped Classical

def asQ (x : P) : Q := ⟨(x 0).toNat,(x 1).toNat,(x 2).toNat,(x 3).toNat⟩
def lattice (z : Q) : P := row z.a z.b z.c z.d
def point (E : P ≃+ P) (x : Counts) : Q := asQ (E (embed x))
def contacts (E : P ≃+ P) (w : Family) : Finset Q := univ.image (fun i => point E (w i))
def amount : P →+ ℤ where
  toFun z := ∑ j, z j
  map_zero' := by simp
  map_add' := by intros; simp [sum_add_distrib]
def charges (E : P ≃+ P) : P := fun i => amount (E.symm (axis i))

variable {N : ℕ} {w : Family} {q : Counts} {E : P ≃+ P}

theorem embed_injective : Function.Injective embed := by
  intro x y e
  funext i
  exact Int.ofNat_injective (congrFun e i)

theorem asQ_lattice (z : Q) : asQ (lattice z) = z := by
  simp [asQ,lattice,row]

theorem lattice_of_nonneg {x : P} (h : ∀ j, 0 ≤ x j) : lattice (asQ x) = x := by
  funext i
  fin_cases i <;> simp [lattice,asQ,row, Int.toNat_of_nonneg (h _)]

theorem lattice_plus (z y : Q) : lattice (plus z y) = lattice z + lattice y := by
  funext i
  fin_cases i <;> simp [plus,lattice,row]

theorem lattice_point (h : Geometric N w q) (e : EdgeBasis w q E)
    {x : Counts} (hx : x ∈ D w q) : lattice (point E x) = E (embed x) :=
  lattice_of_nonneg (signed_nonnegative h e x hx)

theorem point_injective (h : Geometric N w q) (e : EdgeBasis w q E) :
    Set.InjOn (point E) (D w q) := by
  intro x hx y hy eq
  apply embed_injective
  apply E.injective
  rw [← lattice_point h e hx,← lattice_point h e hy,eq]

theorem mem_contact (w : Family) (q : Counts) (i : Fin 14) : w i ∈ D w q :=
  .inr (.inr ⟨i,rfl⟩)

theorem mem_top (w : Family) (q : Counts) : q ∈ D w q := .inr (.inl rfl)

theorem point_zero (E : P ≃+ P) : point E 0 = zero := by
  simp [point,show embed 0 = 0 from rfl,asQ,zero]

theorem member (E : P ≃+ P) (w : Family) (q : Counts) {y : Q} :
    y ∈ insert zero (insert (point E q) (contacts E w)) ↔
    ∃ x ∈ D w q, point E x = y := by
  simp only [mem_insert,contacts,mem_image,mem_univ,true_and]
  constructor
  · rintro (rfl|rfl|⟨i,rfl⟩)
    · exact ⟨0,.inl rfl,point_zero E⟩
    · exact ⟨q,mem_top w q,rfl⟩
    exact ⟨w i,mem_contact w q i,rfl⟩
  rintro ⟨x,(rfl|rfl|⟨i,rfl⟩),rfl⟩
  · exact .inl (point_zero E)
  · exact .inr (.inl rfl)
  exact .inr (.inr ⟨i,rfl⟩)

theorem weight_embed (x : Counts) : amount (embed x) = Replication.FiniteBudget.cost x := by
  simp [amount,embed,Replication.FiniteBudget.cost]

theorem charge_pos (h : Geometric N w q) (e : EdgeBasis w q E)
    (j : Fin 4) : 0 < charges E j := by
  obtain ⟨i,hi⟩ := primitive_anchors h e j
  have eq := congrArg E.symm hi
  rw [map_sub,E.symm_apply_apply,E.symm_apply_apply] at eq
  have b := congrArg amount eq
  rw [map_sub,weight_embed,weight_embed] at b
  unfold charges
  have := h.2.1
  have := (h.1 i).2
  omega

theorem expand (z : Q) :
    lattice z = z.a • axis 0 + z.b • axis 1 + z.c • axis 2 + z.d • axis 3 := by
  funext i
  fin_cases i <;> simp [lattice,row,axis]

theorem charged_amount (h : Geometric N w q) (e : EdgeBasis w q E) (z : Q) :
    (cost (asQ (charges E)) z : ℤ) = amount (E.symm (lattice z)) := by
  rw [expand]
  simp only [map_add,map_nsmul]
  simp only [cost,asQ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,
    Int.toNat_of_nonneg (charge_pos h e _).le]
  unfold charges
  ring

theorem cost_point (h : Geometric N w q) (e : EdgeBasis w q E)
    {x : Counts} (hx : x ∈ D w q) :
    cost (asQ (charges E)) (point E x) = Replication.FiniteBudget.cost x := by
  apply Nat.cast_injective (R := ℤ)
  rw [charged_amount h e,lattice_point h e hx,E.symm_apply_apply,weight_embed]

theorem linear_test (f : P →+ ℝ) : Linear (fun z => f (lattice z)) := by
  intro x y
  dsimp only
  rw [lattice_plus,map_add]

theorem interior (h : Geometric N w q) (e : EdgeBasis w q E) {z : Q}
    (hz : Inside (insert zero (insert (point E q) (contacts E w))) z) :
    z ∈ insert zero (insert (point E q) (contacts E w)) := by
  obtain ⟨x,hx,eq⟩ := signed_hull h E (lattice z) (by
    intro f b supp
    apply hz _ (linear_test f) b
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (member E w q).mp hy
    rw [lattice_point h e hx]
    exact supp x hx)
  exact (member E w q).mpr ⟨x,hx,by rw [point,eq,asQ_lattice]⟩

theorem distinct_contacts (h : Geometric N w q) (e : EdgeBasis w q E) :
    Function.Injective (fun i => point E (w i)) := by
  intro i j eq
  have h1 := point_injective h e (mem_contact w q i) (mem_contact w q j) eq
  obtain ⟨g,z,c,_⟩ := (primal_iff.mpr h).2.2.2.2
  by_contra ne
  have hl := c i j ne
  rw [← h1,z] at hl
  exact lt_irrefl _ hl

theorem exposed (h : Geometric N w q) (e : EdgeBasis w q E) :
    ∃ f : Q → Q → ℝ, ∀ v ∈ contacts E w, Linear (f v) ∧ f v v = 0 ∧
      0 < f v (point E q) ∧ ∀ u ∈ contacts E w, u ≠ v → 0 < f v u := by
  obtain ⟨g,z,c,win⟩ := (primal_iff.mpr h).2.2.2.2
  have ex (v : Q) : ∃ i, v ∈ contacts E w → point E (w i) = v := by
    by_cases hv : v ∈ contacts E w
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact ⟨i,fun _ => rfl⟩
    exact ⟨0,fun b => (hv b).elim⟩
  choose i hi using ex
  let f (v : Q) := (evaluate (g (i v))).comp E.symm.toAddMonoidHom
  have val (v : Q) (x : Counts) (hx : x ∈ D w q) :
      f v (lattice (point E x)) = Replication.FiniteBudget.total (g (i v)) x := by
    rw [lattice_point h e hx]
    simp [f,evaluate_embed]
  refine ⟨fun v y => f v (lattice y),fun v hv => ⟨linear_test _,?_,?_,?_⟩⟩
  · have a := val v _ (mem_contact w q (i v))
    rw [hi v hv,z] at a
    exact a
  · dsimp only
    rw [val v _ (mem_top w q)]
    exact win _
  intro u hu ne
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  dsimp only
  rw [val v _ (mem_contact w q j)]
  exact c _ _ (by intro he; subst j; exact ne (hi v hv))

theorem all_codes (h : Geometric N w q) (e : EdgeBasis w q E)
    (i : ℕ) (hi : i < 16) :
    ∃ z ∈ insert zero (insert (point E q) (contacts E w)), Smooth.code z = i := by
  let t := row i (i/2 : ℕ) (i/4 : ℕ) (i/8 : ℕ)
  obtain ⟨x,hx,par⟩ := transported_parity h E t
  refine ⟨point E x,(member E w q).mpr ⟨x,hx,rfl⟩,?_⟩
  have a := par 0
  have b := par 1
  have c := par 2
  have d := par 3
  rw [← lattice_point h e hx] at a b c d
  simp [t,lattice,row] at a b c d
  unfold Smooth.code
  omega

theorem anchor_step (h : Geometric N w q) (e : EdgeBasis w q E)
    (i : Fin 4) : asQ (E (embed q) - axis i) ∈ contacts E w := by
  obtain ⟨r,hr⟩ := primitive_anchors h e i
  exact mem_image.mpr ⟨r,mem_univ _,congrArg asQ hr⟩

theorem all_anchors (h : Geometric N w q) (e : EdgeBasis w q E)
    (x : Q) (hx : x ∈ anchors (point E q)) : x ∈ contacts E w := by
  simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · simpa [point,asQ,axis,Int.toNat_sub] using anchor_step h e 0
  · simpa [point,asQ,axis,Int.toNat_sub] using anchor_step h e 1
  · simpa [point,asQ,axis,Int.toNat_sub] using anchor_step h e 2
  · simpa [point,asQ,axis,Int.toNat_sub] using anchor_step h e 3

theorem positive_asQ (x : P) (h : ∀ i, 0 < x i) : Pos (asQ x) := by
  unfold Pos asQ
  have pos (i : Fin 4) : 0 < (x i).toNat := by have := h i; omega
  exact ⟨pos 0,pos 1,pos 2,pos 3⟩

theorem normalized (h : Geometric N w q) (e : EdgeBasis w q E)
    (order : Monotone (E (embed q))) :
    Frame N (asQ (charges E)) (point E q) (contacts E w) := by
  refine ⟨?_,positive_asQ _ (top_positive h e),positive_asQ _ (charge_pos h e),?_,?_,?_,?_,
    all_anchors h e,all_codes h e,fun _ => interior h e,exposed h e⟩
  · exact ⟨Int.toNat_le_toNat (order (show (0:Fin 4) ≤ 1 by decide)),
      Int.toNat_le_toNat (order (show (1:Fin 4) ≤ 2 by decide)),
      Int.toNat_le_toNat (order (show (2:Fin 4) ≤ 3 by decide))⟩
  · rw [cost_point h e (mem_top _ _)]
    exact h.2.1
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [cost_point h e (mem_contact w q i)]
    exact h.1 i
  · rw [contacts,card_image_of_injective _ (distinct_contacts h e),card_univ,Fintype.card_fin]
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have le (j) := Int.toNat_le_toNat (e.upper _ (mem_contact w q i) j)
  exact ⟨le 0,le 1,le 2,le 3⟩

def permute (E : P ≃+ P) (σ : Equiv.Perm (Fin 4)) : P ≃+ P where
  toFun z := E z ∘ σ
  invFun z := E.symm (z ∘ σ.symm)
  left_inv z := by simp [Function.comp_def]
  right_inv z := by simp [Function.comp_def]
  map_add' := by intros; rw [map_add]; rfl

theorem sorted_basis (e : EdgeBasis w q E) (σ : Equiv.Perm (Fin 4)) :
    EdgeBasis w q (permute E σ) := by
  refine ⟨fun x hx i => e.upper x hx (σ i),?_⟩
  intro i
  obtain ⟨x,hx,hi,t⟩ := e.directions (σ i)
  exact ⟨x,hx,hi,fun j ne => t (σ j) (σ.injective.ne ne)⟩

theorem normalize (h : Geometric N w q) (e : EdgeBasis w q E) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ B : P ≃+ P, (∀ z i, B z i = E z (σ i)) ∧
      Frame N (asQ (charges B)) (point B q) (contacts B w) ∧
      (∀ x ∈ D w q, lattice (point B x) = B (embed x)) ∧
      (∀ x ∈ D w q, cost (asQ (charges B)) (point B x) = Replication.FiniteBudget.cost x) ∧
      (∀ i, Pos (point B (w i))) ∧
      (∀ i, 0 < charges B i) ∧
      (∀ z, (cost (asQ (charges B)) z : ℤ) = amount (B.symm (lattice z))) := by
  let σ := Tuple.sort (E (embed q))
  have t := sorted_basis e σ
  exact ⟨σ,permute E σ,fun _ _ => rfl,normalized h t (Tuple.monotone_sort (E (embed q))),
    fun _ hx => lattice_point h t hx,fun _ hx => cost_point h t hx,
    fun i => positive_asQ _ (positive_contacts h t i),charge_pos h t,charged_amount h t⟩

#print axioms normalize

end Graviterra.Normal
end

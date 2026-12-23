module
public import TetraStereo.Contacts
@[expose] public section
/-!
# Graviterra · Quotient geometry of a first win
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
open Set Metric
namespace Graviterra.FirstWin
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
variable {W : Type} [AddCommGroup W] [Module ℝ W] {π : E →ₗ[ℝ] W}


def polar (K : Set E) (q : E) :=
  {f : E →ₗ[ℝ] ℝ | f q = 1 ∧ ∀ x ∈ K, 0 ≤ f x}

/-- The top is primitive. -/
theorem primitive_top (a : Configuration L V q c h) (r : ℝ) (lr : r • q ∈ L) :
    ∃ n : ℤ, r = n := by
  have lq : q ∈ L := a.integral (Or.inr (Or.inl rfl))
  have lf : Int.fract r • q ∈ L := by
    rw [Int.fract,sub_smul,Int.cast_smul_eq_zsmul]
    exact L.sub_mem lr (L.zsmul_mem lq _)
  have fr := Int.fract_nonneg r
  have fu := Int.fract_lt_one r
  rcases fr.eq_or_lt with e|pos
  · exact ⟨⌊r⌋,sub_eq_zero.mp e.symm⟩
  have ec : c (Int.fract r • q) = Int.fract r * c q := by rw [map_smul,smul_eq_mul]
  have lo : 0 < c (Int.fract r • q) := ec.symm ▸ mul_pos pos a.cost
  have hi : c (Int.fract r • q) < c q := by rw [ec];exact mul_lt_of_lt_one_left a.cost fu
  have ne : Int.fract r • q ≠ 0 := by intro e;rw [e,map_zero] at lo;exact lt_irrefl _ lo
  have e := strict_min a lf ne lo.le hi.le (by
    intro v hv
    rw [map_smul,(a.support v hv).2.1,smul_eq_mul,mul_one]
    exact pos)
  exact (hi.ne (congrArg c e)).elim

/-- Width at most one on any nonzero integral direction modulo the top is
equivalent to complementarity. Every such direction has width at least one. -/
theorem width (a : Configuration L V q c h) (p : Projection q π)
    (K : Set E) (rays : V ⊆ K) (weak : ∀ v ∈ V, ∀ y ∈ K, 0 ≤ h v y)
    (nv : V.Nonempty) {x : E} (lx : x ∈ L) (nx : π x ≠ 0) :
    (∃ f ∈ polar K q, ∃ g ∈ polar K q, 1 ≤ f x - g x) ∧
    ((∀ f ∈ polar K q, ∀ g ∈ polar K q, f x - g x ≤ 1) ↔
      ∃ v ∈ V, q-v ∈ V ∧ π v = π x) := by
  have mem (v) (hv : v ∈ V) : h v ∈ polar K q :=
    ⟨(a.support v hv).2.1,weak v hv⟩
  have forward (small : ∀ f ∈ polar K q, ∀ g ∈ polar K q, f x - g x ≤ 1) :
      ∃ v ∈ V, q-v ∈ V ∧ π v = π x := by
    obtain ⟨v,hv,mn⟩ := a.finite.exists_minimalFor (fun u => h u x) V nv
    let z := x + (-h v x) • q
    have eq : π z = π x := by rw [map_add,map_smul,p.axis,smul_zero,add_zero]
    have sz : z ∈ slab V h := by
      intro u hu
      rw [map_add,map_smul,(a.support u hu).2.1,smul_eq_mul,mul_one]
      have lo : h v x ≤ h u x := le_of_not_gt (fun gt => gt.not_ge (mn hu gt.le))
      constructor <;> linarith [small _ (mem u hu) _ (mem v hv)]
    obtain ⟨vz,wz,_⟩ := lift_contacts a p sz ⟨x,lx,eq.symm⟩ (eq.symm ▸ nx)
    exact ⟨z,vz,wz,eq⟩
  constructor
  · by_cases small : ∀ f ∈ polar K q, ∀ g ∈ polar K q, f x - g x ≤ 1
    · obtain ⟨v,hv,hc,eq⟩ := forward small
      refine ⟨_,mem _ hc,_,mem _ hv,?_⟩
      obtain ⟨r,er⟩ := p.fiber _ _ eq
      have e := (a.support _ hc).1
      rw [map_sub,(a.support _ hc).2.1] at e
      rw [er,map_add,map_smul,map_add,map_smul,(a.support _ hv).1,
        (a.support _ hv).2.1,(a.support _ hc).2.1]
      linarith
    push Not at small
    obtain ⟨f,hf,g,hg,lt⟩ := small
    exact ⟨f,hf,g,hg,lt.le⟩
  refine ⟨forward,?_⟩
  rintro ⟨v,hv,hc,eq⟩ f ⟨fq,hf⟩ g ⟨gq,hg⟩
  obtain ⟨r,er⟩ := p.fiber _ _ eq
  have e := hf _ (rays hc)
  rw [map_sub,fq] at e
  rw [er,map_add,map_smul,map_add,map_smul,fq,gq]
  linarith [hg v (rays hv)]

end Graviterra.FirstWin

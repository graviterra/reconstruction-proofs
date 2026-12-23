module
public import TetraStereo.Lift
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

structure Projection (q : E) (π : E →ₗ[ℝ] W) : Prop where
  axis : π q = 0
  fiber : ∀ x y, π x = π y → ∃ r : ℝ, y = x + r • q

def slab (V : Set E) (h : E → E →ₗ[ℝ] ℝ) :=
  {x | ∀ v ∈ V, 0 ≤ h v x ∧ h v x ≤ 1}

def body (q : E) (K : Set E) (π : E →ₗ[ℝ] W) :=
  π '' {x | x ∈ K ∧ q - x ∈ K}


theorem strict_min (a : Configuration L V q c h) {x : E} (lx : x ∈ L)
    (nz : x ≠ 0) (cx : 0 ≤ c x) (tx : c x ≤ c q)
    (wx : ∀ v ∈ V, 0 < h v x) : x = q := by
  rcases cheap a lx cx tx (fun v hv => (wx v hv).le) with e|e|⟨v,hv,n,m⟩
  · exact (nz e).elim
  · exact e
  have p := wx v hv
  rw [m,map_nsmul,(a.support v hv).1,smul_zero] at p
  exact (lt_irrefl _ p).elim

private theorem contact (a : Configuration L V q c h) (p : Projection q π)
    {x : E} (lx : x ∈ L) (cx : 0 ≤ c x) (tx : c x ≤ c q)
    (hx : x ∈ slab V h) (nx : π x ≠ 0) : x ∈ V := by
  rcases cheap a lx cx tx (fun v hv => (hx v hv).1) with e|e|⟨v,hv,n,m⟩
  · exact (nx (e ▸ map_zero π)).elim
  · exact (nx (e ▸ p.axis)).elim
  cases n with
  | zero => simpa [m] using hv
  | succ n =>
    have lq : q ∈ L := a.integral (Or.inr (Or.inl rfl))
    have lv : v ∈ L := a.integral (Or.inr (Or.inr hv))
    have cost : c (q-v) = c q - c v := map_sub c q v
    have cv := a.level v hv
    have nv : q-v ≠ 0 := by intro e; rw [e,map_zero] at cost; linarith
    have good : ∀ u ∈ V, 0 < h u (q-v) := by
      intro u hu
      rw [map_sub,(a.support _ hu).2.1]
      by_cases e : v = u
      · rw [e,(a.support _ hu).1]; norm_num
      have lt := (a.support _ hu).2.2 _ hv e
      have b := (hx u hu).2
      rw [m,map_nsmul, nsmul_eq_mul, Nat.cast_add,Nat.cast_succ,Nat.cast_one] at b
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) lt.le]
    have e := strict_min a (L.sub_mem lq lv) nv (by linarith) (by linarith) good
    rw [e] at cost
    linarith

/-- Every nonzero integral direction in the projected strip intersection
has a unique lift there, split into complementary contacts. -/
theorem lift_contacts (a : Configuration L V q c h) (p : Projection q π)
    {x : E} (hx : x ∈ slab V h) (ix : π x ∈ π '' (L : Set E)) (nx : π x ≠ 0) :
    x ∈ V ∧ q-x ∈ V ∧ ∀ z ∈ slab V h, π z = π x → z = x := by
  obtain ⟨u,lu,eu⟩ := ix
  let n : ℤ := ⌊c u / c q⌋
  let y := u - n • q
  have lq : q ∈ L := a.integral (Or.inr (Or.inl rfl))
  have ly : y ∈ L := L.sub_mem lu (L.zsmul_mem lq n)
  have cy : c y = c u - n * c q := by rw [map_sub,map_zsmul,zsmul_eq_mul]
  have low : 0 ≤ c y := by
    rw [cy]; exact sub_nonneg.mpr ((le_div_iff₀ a.cost).mp (Int.floor_le _))
  have high : c y < c q := by
    have t : c u < ((n : ℝ)+1) * c q := (div_lt_iff₀ a.cost).mp (Int.lt_floor_add_one _)
    linarith
  have py : π y = π x := by rw [map_sub,map_zsmul,p.axis,smul_zero,sub_zero,eu]
  have ny : π y ≠ 0 := py ▸ nx
  have cy' : c (q-y) = c q - c y := map_sub c _ _
  have py' : π (q-y) = -π y := by rw [map_sub,p.axis,zero_sub]
  have ny' : π (q-y) ≠ 0 := by rw [py'];exact neg_ne_zero.mpr ny
  have only : ∀ z ∈ slab V h, π z = π x → z = y := by
    intro z hz ez
    obtain ⟨r,er⟩ := p.fiber z y (ez.trans py.symm)
    rcases lt_trichotomy r 0 with neg|zero|pos
    · have nz : q-y ≠ 0 := by intro e; rw [e,map_zero] at ny'; contradiction
      have w : ∀ v ∈ V, 0 < h v (q-y) := by
        intro v hv
        rw [map_sub,er,map_add,map_smul,smul_eq_mul,(a.support v hv).2.1]
        linarith [(hz v hv).2]
      have bad := strict_min a (L.sub_mem lq ly) nz (by linarith) (by linarith) w
      rw [bad,p.axis] at ny'
      contradiction
    · simpa [zero] using er.symm
    have nz : y ≠ 0 := by intro e; rw [e,map_zero] at ny; contradiction
    have w : ∀ v ∈ V, 0 < h v y := by
      intro v hv
      rw [er,map_add,map_smul,smul_eq_mul,(a.support v hv).2.1]
      linarith [(hz v hv).1]
    have bad := strict_min a ly nz low high.le w
    rw [bad,p.axis] at ny
    contradiction
  have ex := only x hx rfl
  have sy : y ∈ slab V h := ex ▸ hx
  have sy' : q-y ∈ slab V h := by
    intro v hv
    rw [map_sub,(a.support v hv).2.1]
    constructor <;> linarith [sy v hv]
  refine ⟨?_,?_,fun z hz ez => (only z hz ez).trans ex.symm⟩
  · rw [ex]; exact contact a p ly low high.le sy ny
  rw [ex]; exact contact a p (L.sub_mem lq ly) (by linarith) (by linarith) sy' ny'

/-- The classification applies to any cone between the rays and their
exposing halfspaces, in particular to their conic hull. -/
theorem quotient_points (a : Configuration L V q c h) (p : Projection q π)
    (K : Set E) (zero : (0:E) ∈ K) (top : q ∈ K) (rays : V ⊆ K)
    (weak : ∀ v ∈ V, ∀ x ∈ K, 0 ≤ h v x) :
    body q K π ∩ π '' (L : Set E) = insert 0 (π '' {x | x ∈ V ∧ q-x ∈ V}) := by
  ext b
  constructor
  · rintro ⟨⟨x,⟨kx,kc⟩,rfl⟩,ix⟩
    by_cases e : π x = 0
    · exact Or.inl e
    have sx : x ∈ slab V h := by
      intro v hv
      have t := weak _ hv _ kc
      rw [map_sub,(a.support v hv).2.1] at t
      exact ⟨weak _ hv _ kx,by linarith⟩
    obtain ⟨u,v,_⟩ := lift_contacts a p sx ix e
    exact Or.inr ⟨x,⟨u,v⟩,rfl⟩
  rintro (rfl|⟨x,⟨u,v⟩,rfl⟩)
  · exact ⟨⟨0,⟨zero,by simpa using top⟩,map_zero π⟩,⟨0,L.zero_mem,map_zero π⟩⟩
  exact ⟨⟨x,⟨rays u,rays v⟩,rfl⟩,⟨x,a.integral (Or.inr (Or.inr u)),rfl⟩⟩

end Graviterra.FirstWin

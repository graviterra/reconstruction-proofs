module
public import TetraStereo.Geometry
public import TetraStereo.PriceCell
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
@[expose] public section
/-! Graviterra · Integral prices and primitive anchor rays in an ordered edge chart. -/
noncomputable section
namespace Graviterra.LiftPrice
open Height Sieve
open scoped Classical
set_option maxHeartbeats 1400000
abbrev Perm := Equiv.Perm (Fin 4)
def val (v : V) : Fin 4 → ℕ := ![v.a,v.b,v.c,v.d]
def atPoint (σ : Perm) (p : ℕ) (x : V) : Point :=
  fun i => (val x (σ.symm i) : ℝ) / p
def law (L : AddSubgroup Point) (p : ℕ) (σ : Perm) (a : V) :=
  ∀ x : Point, x ∈ L ↔ ∃ k < p, ∀ i, Int.fract (x (σ i)) =
    ((k * val a i % p : ℕ) : ℝ) / p
variable {L : AddSubgroup Point} {P H C : Finset Point} {q : Point}
  {g : Point → Point →ₗ[ℝ] ℝ} {p : ℕ} {a b : V} {σ : Perm}

theorem at_mem (rows : law L p σ a) (hp : 0 < p) (y : V) (hy : lattice p a y) :
    atPoint σ p y ∈ L := by
  obtain ⟨k,h1,h2,h3,h4⟩ := hy
  apply (rows _).2
  refine ⟨k % p, Nat.mod_lt _ hp, fun i => ?_⟩
  simp only [atPoint,Equiv.symm_apply_apply,Int.fract_div_natCast_eq_div_natCast_mod,
    Nat.mod_mul_mod]
  fin_cases i <;> simp [val,h1,h2,h3,h4]

theorem at_anchor (hp : 0 < p) (ab : above p b)
    (qb : ∀ i, q (σ i) = (val b i : ℝ)/p)
    {v : V} (hv : v ∈ anchors p b) :
    ∃ i, atPoint σ p v = q - unit i := by
  rcases ab with ⟨h1,h2,h3,h4⟩
  have pos : (0:ℝ) < p := by exact_mod_cast hp
  simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  case' inl => refine ⟨σ 0, ?_⟩
  case' inr.inl => refine ⟨σ 1, ?_⟩
  case' inr.inr.inl => refine ⟨σ 2, ?_⟩
  case' inr.inr.inr => refine ⟨σ 3, ?_⟩
  all_goals
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simp only [Pi.sub_apply,unit,atPoint,Equiv.symm_apply_apply,qb,Equiv.apply_eq_iff_eq]
    fin_cases j <;> simp [val,Nat.cast_sub h1.le,Nat.cast_sub h2.le,Nat.cast_sub h3.le,
      Nat.cast_sub h4.le,sub_div,div_self pos.ne']


def permWeight (σ : Perm) (w : Fin 4 → ℕ) : V :=
  ⟨w (σ 0), w (σ 1), w (σ 2), w (σ 3)⟩

theorem pair (σ : Perm) (p : ℕ) (w : Fin 4 → ℕ) (v : V) :
    (∑ i, (w i : ℝ) * atPoint σ p v i) = (cost (permWeight σ w) v : ℝ) / p := by
  rw [← Equiv.sum_comp σ (fun i => (w i : ℝ) * atPoint σ p v i)]
  simp [Fin.sum_univ_four,permWeight,cost,atPoint,val,add_div,mul_div_assoc]

theorem eligible (r : Geometry L P H C q g) (hp : 0 < p) (ab : above p b)
    (qb : ∀ i, q (σ i) = (val b i : ℝ)/p)
    (rows : law L p σ a) (w : Fin 4 → ℕ) (pos : ∀ i, 0 < w i)
    (integral : ∀ x ∈ L, ∃ z : ℤ, ∑ i, (w i:ℝ)*x i = z)
    (prices : ∀ x ∈ C, ∑ i, (w i:ℝ)*x i ≤ 29) :
    Eligible p a b := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  refine ⟨permWeight σ w, ⟨pos _,pos _,pos _,pos _⟩,?_,?_⟩
  · obtain ⟨z,hz⟩ := integral _ (at_mem rows hp a ⟨1,by simp⟩)
    rw [pair,div_eq_iff hp'.ne',mul_comm] at hz
    apply Nat.mod_eq_zero_of_dvd
    apply Int.natCast_dvd_natCast.mp
    exact ⟨z,by exact_mod_cast hz⟩
  intro v hv
  obtain ⟨i,e⟩ := at_anchor hp ab qb hv
  have h := prices _ (r.axes i)
  rw [← e, pair, div_le_iff₀ hp'] at h
  exact_mod_cast h

theorem scaled (d : ℕ) (y : V) (σ : Perm) (p : ℕ) :
    atPoint σ p (times d y) = (d:ℝ) • atPoint σ p y := by
  ext i
  have h (j : Fin 4) : val (times d y) j = d * val y j := by fin_cases j <;> rfl
  simp [atPoint,h,mul_div_assoc]

theorem prim (r : Geometry L P H C q g) (hp : 0 < p) (ab : above p b)
    (qb : ∀ i, q (σ i) = (val b i : ℝ)/p)
    (rows : law L p σ a) : Primitive p a b := by
  intro y hy v hv n d hn hd eq
  obtain ⟨i,e⟩ := at_anchor hp ab qb hv
  have h := congrArg (atPoint σ p) eq
  rw [scaled,scaled,e] at h
  have hd' : (0:ℝ) < d := by exact_mod_cast hn.trans hd
  let c : ℝ := (n:ℝ)/d
  have cp : 0 < c := div_pos (by exact_mod_cast hn) hd'
  have cu : c < 1 := (div_lt_one hd').mpr (by exact_mod_cast hd)
  let z : Point := c • unit i
  have form : anchor q z = atPoint σ p y := by
    ext j
    have hj := congrFun h j
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at hj
    have ht' : ht z = c := by simp [ht,z,unit]
    rw [anchor,ht']
    change c * q j - c * unit i j = _
    rw [← mul_sub]
    unfold c
    rw [div_mul_eq_mul_div, div_eq_iff hd'.ne',← hj,mul_comm]
  have hz : Box z := by
    intro j
    simp [z,unit]
    split <;> simp [cp.le,cu]
  have hl := at_mem rows hp y hy
  rw [← form] at hl
  obtain ⟨j,ne,hj⟩ := Height.primitive r z hz hl i (by simpa [z,unit] using cp)
  simp [z,unit,ne] at hj

end Graviterra.LiftPrice

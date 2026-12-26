module
public import TetraStereo.EndpointNecessity
public import TetraStereo.EndpointOscillation
public import Mathlib.Order.LiminfLimsup

/-! Graviterra · Classification and sharp error at the simple endpoint. -/
@[expose] public noncomputable section
open Filter Topology Finset Graviterra.Absorption Graviterra.Capped
namespace Graviterra.Endpoint

variable {p q b : ℕ} {r : ℝ}

/-- The least budget at loss r−δ is W δ for all sufficiently small δ > 0. -/
structure Sharp {I : Type} (C : Set (Option I) → Set (Option I)) (r : ℝ)
    (W : ℝ → ℕ) : Prop where
  closed : Closed C
  threshold : ∀ t, 0 ≤ t → ((∃ k, Double.Guarantee C t k) ↔ t < r)
  least : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, Double.Guarantee C (r-δ) k ↔ W δ ≤ k
  leading : Tendsto (fun δ => δ*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (1+r))

theorem Sharp.rational {I : Type} [Fintype I] {C : Set (Option I) → Set (Option I)}
    {W : ℝ → ℕ} (h : Sharp C r W) (hr : 0 < r) : ∃ x : ℚ, (x:ℝ) = r := by
  refine rational_limit (i:=none) (A:=Set.range some) h.closed hr ?_ W ?_ h.leading
  · exact fun k hk => (lt_irrefl _) ((h.threshold r hr.le).mp ⟨k,hk⟩)
  · exact h.least.mono fun δ hd => (hd _).mpr le_rfl

theorem endpoint_error (hq : 0 < q) (hb : 0 < b) (he : (b:ℝ) = (1+r)*q) :
    limsup (fun δ => |(cost b q δ:ℝ) - (1+r)/δ|) (𝓝[>] 0) = b ∧
    liminf (fun δ => |(cost b q δ:ℝ) - (1+r)/δ|) (𝓝[>] 0) = 0 := by
  let err := fun δ => |(cost b q δ:ℝ) - (1+r)/δ|
  have hb' : 0 < (b:ℝ) := by positivity
  have lo : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ err δ := Eventually.of_forall fun _ => abs_nonneg _
  have hi : ∀ᶠ δ in 𝓝[>] (0:ℝ), err δ ≤ b := by
    filter_upwards [self_mem_nhdsWithin] with δ hd
    obtain ⟨hl,hu⟩ := cost_bounds hq hb he (show 0 < δ from hd)
    unfold err
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  have hits (a : ℝ) (ha : 0 ≤ a) (ha' : a < b) :
      ∃ᶠ δ in 𝓝[>] (0:ℝ), err δ = a := by
    exact (recurrent hq hb he ha ha').mono fun _ h => by simp only [err,h,abs_of_nonneg ha]
  have bdd : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) err := ⟨b,hi⟩
  have floor : IsBoundedUnder (· ≥ ·) (𝓝[>] (0:ℝ)) err := ⟨0,lo⟩
  refine ⟨le_antisymm (limsup_le_of_le floor.isCoboundedUnder_le hi)
    (le_limsup_of_le bdd ?_),le_antisymm ?_ (le_liminf_of_le bdd.isCoboundedUnder_ge lo)⟩
  · intro x hx
    by_contra! lt
    obtain ⟨a,ha,ha'⟩ := exists_between (max_lt lt hb')
    obtain ⟨_,eq,le⟩ := ((hits a (le_max_right _ _ |>.trans ha.le) ha').and_eventually hx).exists
    exact ha.not_ge (eq ▸ le.trans (le_max_left _ _))
  · exact liminf_le_of_frequently_le ((hits 0 le_rfl hb').mono fun _ h => h.le) floor

/-- No extra labels or factor-two loss. The bound on the normalized
remainder and its exact upper limit use the reduced numerator and denominator. -/
theorem rational_construction (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (he : (p:ℝ) = r*q) :
    ∃ C : Set (Option (Fin (p+q))) → Set (Option (Fin (p+q))),
      Sharp C r (cost (p+q) q) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ r → (q:ℝ)*δ*(p+q:ℕ) ≤ 1 → ∀ k,
        Double.Guarantee C (r-δ) k ↔ (p+q) * ⌈1 / ((q:ℝ)*δ)⌉₊ ≤ k) ∧
      (∀ δ : ℝ, 0 < δ →
        (1+r)/δ ≤ cost (p+q) q δ ∧ (cost (p+q) q δ:ℝ) < (1+r)/δ + (p+q:ℕ)) ∧
      (∀ a : ℝ, 0 ≤ a → a < (p+q:ℕ) →
        ∃ᶠ δ in 𝓝[>] (0:ℝ), (cost (p+q) q δ:ℝ) - (1+r)/δ = a) ∧
      limsup (fun δ => |(cost (p+q) q δ:ℝ) - (1+r)/δ|) (𝓝[>] 0) = (p+q:ℕ) ∧
      liminf (fun δ => |(cost (p+q) q δ:ℝ) - (1+r)/δ|) (𝓝[>] 0) = 0 := by
  have hb : 0 < p+q := by omega
  let _ : NeZero (p+q) := ⟨hb.ne'⟩
  have hr : 0 < r := pos_of_mul_pos_left
    (he ▸ (show 0 < (p:ℝ) by positivity)) (Nat.cast_nonneg _)
  have e : ((p+q:ℕ):ℝ) = (1+r)*q := by rw [Nat.cast_add,he]; ring
  obtain ⟨C,h⟩ := realization (show p ≤ p+q by omega)
  exact ⟨C,⟨h.1,fun _ ht => threshold rfl hq he h ht,
    eventual_exact rfl hq hc he hr h,cost_limit hq hb e⟩,
    fun _ hd ht hs => exact_cost rfl hq hc he hd ht hs h,
    fun _ hd => cost_bounds hq hb e hd,fun _ ha ha' => recurrent hq hb e ha ha',
    endpoint_error hq hb e⟩

theorem rational_iff (hr : 0 < r) :
    (∃ x : ℚ, (x:ℝ) = r) ↔
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
        (C : Set (Option I) → Set (Option I)) (W : ℝ → ℕ), Sharp C r W := by
  constructor
  · rintro ⟨x,rfl⟩
    have hx : 0 < x.num := Rat.num_pos.mpr (by exact_mod_cast hr)
    have hh : (x.num.natAbs:ℤ) = x.num := Int.natAbs_of_nonneg hx.le
    have hp : 0 < x.num.natAbs := Int.natAbs_pos.mpr hx.ne'
    have hq := x.den_pos
    have he : (x.num.natAbs:ℝ) = (x:ℝ) * x.den := by
      rw [← Int.cast_natCast,hh]
      exact_mod_cast (Rat.mul_den_eq_num x).symm
    obtain ⟨C,h,_⟩ := rational_construction hp hq x.reduced he
    exact ⟨Fin (x.num.natAbs+x.den),inferInstance,⟨⟨0,by omega⟩⟩,C,_,h⟩
  · rintro ⟨I,f,_,C,W,h⟩
    exact h.rational hr

end Graviterra.Endpoint

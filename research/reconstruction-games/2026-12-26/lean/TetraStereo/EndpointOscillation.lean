module
public import TetraStereo.EndpointExact

/-! Graviterra · A bounded endpoint error with a complete interval of recurrent values. -/
@[expose] public noncomputable section
open Filter Topology Finset Graviterra.Absorption Graviterra.Capped
namespace Graviterra.Endpoint

variable {p q b : ℕ} {r δ : ℝ}

def cost (b q : ℕ) (δ : ℝ) := b * width q δ

theorem cost_bounds (hq : 0 < q) (hb : 0 < b) (he : (b:ℝ) = (1+r)*q)
    (hd : 0 < δ) :
    (1+r)/δ ≤ cost b q δ ∧ (cost b q δ:ℝ) < (1+r)/δ + b := by
  have eq : (1+r)/δ = b*(1/((q:ℝ)*δ)) := by rw [he];field_simp
  rw [eq,cost,Nat.cast_mul]
  constructor
  · exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  · have hw : (width q δ:ℝ) < 1 / ((q:ℝ)*δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    simpa only [mul_add,mul_one] using mul_lt_mul_of_pos_left hw (by positivity : 0 < (b:ℝ))

theorem cost_limit (hq : 0 < q) (hb : 0 < b) (he : (b:ℝ) = (1+r)*q) :
    Tendsto (fun δ => δ*(cost b q δ:ℝ)) (𝓝[>] 0) (𝓝 (1+r)) := by
  have td : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0) tendsto_id
  have top : Tendsto (fun δ => 1+r+δ*b) (𝓝[>] 0) (𝓝 (1+r)) := by
    simpa using tendsto_const_nhds (x:=1+r) |>.add (td.mul_const (b:ℝ))
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · exact pos.mono fun δ hd => by
      simpa only [mul_comm δ] using (div_le_iff₀ hd).mp (cost_bounds hq hb he hd).1
  · refine pos.mono fun δ hd => ?_
    have u := mul_le_mul_of_nonneg_left (cost_bounds hq hb he hd).2.le hd.le
    rwa [mul_add,mul_div_cancel₀ _ hd.ne'] at u

theorem phase (hq : 0 < q) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (n : ℕ) :
    width q (1 / (q*((n:ℝ)+u))) = n+1 := by
  have e : 1 / ((q:ℝ) * (1 / (q*((n:ℝ)+u)))) = (n:ℝ)+u := by
    field_simp
  rw [width,e]
  exact le_antisymm (Nat.ceil_le.mpr (by push_cast;linarith))
    (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by linarith)))

/-- Every residual in the half-open range occurs arbitrarily near zero. -/
theorem recurrent (hq : 0 < q) (hb : 0 < b) (he : (b:ℝ) = (1+r)*q)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < b) :
    ∃ᶠ δ in 𝓝[>] (0:ℝ), (cost b q δ:ℝ) - (1+r)/δ = a := by
  have hb' : 0 < (b:ℝ) := by positivity
  let u := 1 - a / (b:ℝ)
  have hu : 0 < u := sub_pos.mpr ((div_lt_one hb').mpr ha')
  have hu' : u ≤ 1 := sub_le_self _ (div_nonneg ha hb'.le)
  intro h
  obtain ⟨ε,hε,near⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  let δ := 1 / ((q:ℝ)*((n:ℝ)+u))
  have hd : 0 < δ := by unfold δ;positivity
  have ht : δ < ε := by
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hgt := hn.trans_le ((le_add_of_nonneg_right hu.le).trans
      (le_mul_of_one_le_left (by positivity : 0 ≤ (n:ℝ)+u) hq'))
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp hgt])
  apply near (y:=δ) (by rwa [Real.dist_eq,sub_zero,abs_of_pos hd])
    (show δ ∈ Set.Ioi (0:ℝ) from hd)
  unfold cost δ
  rw [phase hq hu hu',Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_div_eq_mul_div,div_one,
    ← mul_assoc,← he]
  dsimp only [u]
  field_simp
  ring

variable [NeZero b]

theorem threshold (hb : p+q = b) (hq : 0 < q) (hr : (p:ℝ) = r*q)
    {C} (model : Encodes C (table b p)) {t : ℝ} (ht : 0 ≤ t) :
    (∃ k, Double.Guarantee C t k) ↔ t < r := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨z,_,hw⟩ := (model.2 t ht k).mp hk
    by_contra! h
    have hcut := cut hb (t:=t) (hr.le.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))
    obtain ⟨y,hy,hy'⟩ := Game.scaled_word (r:=t) (δ:=0) (G:=table b p) (z:=z)
      (by simpa using hw)
    simp only [sub_zero] at hy'
    exact hcut ⟨y,fun i => pos_of_mul_pos_right (one_pos.trans_le (hy' i)) hy.le⟩
  · intro h
    refine ⟨_,(model.2 t ht _).mpr ⟨fun _ => width q (r-t),le_rfl,?_⟩⟩
    simpa only [sub_sub_cancel] using uniform_word hb hq hr (sub_pos.mpr h)

theorem eventual_exact (hb : p+q = b) (hq : 0 < q) (hc : Nat.Coprime p q)
    (hr : (p:ℝ) = r*q) (hp : 0 < r) {C} (model : Encodes C (table b p)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, Double.Guarantee C (r-δ) k ↔ cost b q δ ≤ k := by
  have td : Tendsto (fun δ : ℝ => (q:ℝ)*δ*b) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0) tendsto_id
    simpa using (h.const_mul (q:ℝ)).mul_const (b:ℝ)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp), td.eventually (gt_mem_nhds zero_lt_one)]
    with δ hd ht hs
  exact exact_cost hb hq hc hr hd (le_of_lt ht) (le_of_lt hs) model

end Graviterra.Endpoint

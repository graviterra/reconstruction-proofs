module
public import TetraStereo.ConstructionRate
/-! Graviterra • inverse-linear sufficient rewards with the minimal diagonal mask. -/
open Matrix Polynomial Filter Topology Set
open scoped ComplexConjugate
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

def Window (α e A : ℝ) (Q : Mat n ℝ) : Set (Mat n ℝ) :=
  {B | ∀ i j, |e * (B i j - α * Q i j)| < A}

theorem open_window (α e A : ℝ) (Q : Mat n ℝ) : IsOpen (Window α e A Q) := by
  rw [isOpen_iff_mem_nhds]
  intro B hB
  change ∀ᶠ D in 𝓝 B, ∀ i j, |e * (D i j - α * Q i j)| < A
  simp only [Filter.eventually_all]
  intro i j
  have hc : Continuous (fun D : Mat _ ℝ => |e * (D i j - α * Q i j)|) := by fun_prop
  exact hc.continuousAt.eventually_lt continuousAt_const (hB i j)

theorem balanced_window (α : ℝ) (δ : Fin (n+1) → ℂ) (hn : 2 ≤ n+1)
    (ht : ∑ i, (δ i).re ≠ 0)
    (σ : Equiv.Perm (Fin (n+1))) (hs : ∀ i, conj (δ i) = δ (σ i)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ Z : Mat n ℝ,
      Small (n+1) e (2*e) ∧ Balanced (beta (n+1) e) Z ∧
      (∀ i, ∃ x : Vec n ℂ, cmplx Z *ᵥ x = δ i • x ∧ ∑ j, x j ≠ 0) ∧
      mask (n+1) ℝ * realTable α e Z ∈ Window α e A (mask (n+1) ℝ) := by
  let τ := ∑ i, (δ i).re
  have hn' : 1 < (↑(n+1):ℝ) := by exact_mod_cast hn
  let r₀ := τ / ((↑(n+1):ℝ)-1)
  have hr₀ : r₀ ≠ 0 := div_ne_zero ht (sub_pos.mpr hn').ne'
  let d : Vec n ℂ := fun i => δ i / r₀
  obtain ⟨A,hA,ha⟩ := scaled_bound d r₀
  refine ⟨A,hA,?_⟩
  filter_upwards [residual_near d hn, self_mem_nhdsWithin,
    (gt_mem_nhds (cutoff_pos (n+1))).filter_mono nhdsWithin_le_nhds] with e heq hp he'
  have he := cutoff_small (Nat.succ_ne_zero n) (le_of_lt he') hp
  obtain ⟨u,hu',heq,hm⟩ := heq
  have hu := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hu'.1

  let r := r₀ * u
  let b := beta (n+1) e
  obtain ⟨hb,hnb⟩ := beta_small he
  change 0 < b at hb
  have hb₁ : 0 < 1-b := sub_pos.mpr <|
    (le_mul_of_one_le_left hb.le hn'.le).trans_lt hnb
  let c := (1-b)*r/b
  let t := nodes d b u
  have hδ (i : Fin (n+1)) : δ i = (r:ℂ) + c*t i := by
    have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hr' : (r₀:ℂ) ≠ 0 := by exact_mod_cast hr₀
    have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have h1 : 1 - (b:ℂ) ≠ 0 := by exact_mod_cast hb₁.ne'
    simp only [c,t,r,nodes,d, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul]
    generalize hx : 1 - (b:ℂ) = z at h1 ⊢
    field_simp
    ring
  have ht' (i) : conj (t i) = t (σ i) := by simp [t,nodes,d,hs]
  refine ⟨assigned r c t,he,assigned_balanced r c b t ?_ ?_,?_,?_⟩
  · unfold c
    field_simp
    ring
  · have hτ : τ = ↑(n+1)*r + c*(∑ i, (t i).re) := by
      unfold τ
      simp [hδ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hτ₀ : r₀ * ((↑(n+1):ℝ)-1) = τ := div_mul_cancel₀ _ (sub_pos.mpr hn').ne'
    have hc : b*c = (1-b)*r := by
      change b * ((1-b)*r/b) = _
      field_simp
    change (↑(n+1):ℝ)*u - ((↑(n+1):ℝ)-1) - (1-b)*u*(∏ i, (1-t i)).re = 0 at heq
    change c * (∑ i, (t i).re) = -b*c*(∏ i, (1-t i)).re
    rw [neg_mul,hc]
    unfold r at *
    linear_combination -hτ - hτ₀ - r₀ * heq

  · intro i
    refine ⟨fun j => t i ^ j.val,?_,geo_nonzero (t i) (hm i)⟩
    rw [hδ i]
    exact assigned_spectrum r c t σ ht' i
  · intro i j
    have h := ha e u ⟨le_of_lt hp,le_of_lt he'⟩ hu' i j
    rw [scaled_eq α d r₀ u he] at h
    exact h


theorem spectral_window (α e η A : ℝ) (a : Vec n ℂ) (c : Vec n ℚ)
    (hin : Function.Injective a) (ha₀ : a 0 = (α:ℂ))
    (hp : ∀ j, (a j)^(n+1) = ∑ k, (c k : ℂ) * (a j)^k.val)
    (Z : Matrix (Fin n) (Fin n) ℝ)
    (he : Small n e η) (hb : Balanced (beta n e) Z)
    (hx : ∀ i : Fin n, ∃ x : Fin n → ℂ,
      Z.map Complex.ofRealHom *ᵥ x = (a i.succ - (α:ℂ)) • x ∧ ∑ j, x j ≠ 0)
    (hW : mask n ℝ * realTable α e Z ∈ Window α e A (mask n ℝ)) :
    ∃ (B : Mat n ℚ) (x y : Vec n ℝ), Legal (mask n ℚ) B ∧
      cast B ∈ Window α e A (mask n ℝ) ∧ Eligible x η ∧ Eligible y η ∧
      cast B *ᵥ y = α • (mask n ℝ *ᵥ y) ∧
      x ᵥ* cast B = α • (x ᵥ* mask n ℝ) := by
  have hall : ∀ j, ∃ v : Vec n ℂ, cmplx (realTable α e Z) *ᵥ v = a j • v ∧ v 0 ≠ 0 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [ha₀]; exact visible_alpha α e Z
    · obtain ⟨x,hx₁,hx₂⟩ := hx i
      simpa using visible_lift he α hx₁ hx₂
  obtain ⟨ho,hf⟩ := real_spectral_model (realTable α e Z) a c hin hp hall
  have hh := approx_any (mask n ℚ) unit_mask (by rw [cast_mask]; exact mask_entries)
    (fun i => by simp [mask])
    (by rw [cast_mask];exact masked_zero (lifted_mask he α Z hb))
    ho (companion c) (companion_step c) hf α η (rightLaw n e) (leftLaw n e)
    (right_eligible he) (left_eligible he) (lifted_right α e Z)
    (by rw [cast_mask];exact lifted_left he α Z)
    (Window α e A (mask n ℝ)) (by rw [cast_mask];exact (open_window _ _ _ _).mem_nhds hW)
  simpa only [cast_mask] using hh

theorem upper (α : ℝ) (hn : 2 ≤ n) (ha : Irrational α) (p : ℚ[X])
    (hp : p.Monic) (hd : p.natDegree = n+1)
    (hsa : p.Separable) (hroot : Polynomial.aeval α p = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
    ∃ (B : Mat n ℚ) (x y : Vec n ℝ), Legal (mask n ℚ) B ∧ Eligible x η ∧ Eligible y η ∧
      cast B *ᵥ y = α • (mask n ℝ *ᵥ y) ∧
      x ᵥ* cast B = α • (x ᵥ* mask n ℝ) ∧
      ∀ i j, |cast B i j - α * mask n ℝ i j| < A / η := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a,σ,hin,ha₀,heval,ht,hconj⟩ := root_data α ha p hp hd hsa hroot
    let δ := fun i : Fin (n+1) => a i.succ - (α:ℂ)
    obtain ⟨A,hA,hu⟩ := balanced_window α δ hn ht σ hconj
    refine ⟨2*A,by positivity,?_⟩
    have hh : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using ((continuous_id.div_const (2:ℝ)).continuousWithinAt
          (x := 0) (s := Ioi 0)).tendsto
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact half_pos hx
    filter_upwards [hh.eventually hu,self_mem_nhdsWithin] with η hη hp'
    obtain ⟨Z,he,hb,hx,hW⟩ := hη
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    let c := fun i : Fin (n+1+1) => -p.coeff i.val
    obtain ⟨B,x,y,hB,hD,hx',hy,hR,hL⟩ := spectral_window α (η/2) η A a c hin ha₀
      (fun i => root_recurrence p hp hd (a i) (heval i)) Z he hb hx hW
    refine ⟨B,x,y,hB,hx',hy,hR,hL,fun i j => ?_⟩
    have hb' := hD i j
    rw [abs_mul,abs_of_pos he.1] at hb'
    rw [lt_div_iff₀ hp']
    linarith


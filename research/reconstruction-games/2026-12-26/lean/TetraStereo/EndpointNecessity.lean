module
public import TetraStereo.GameCost
public import TetraStereo.ClosureThreshold

/-! Graviterra · The game endpoint obstruction for all finite capped closures. -/
@[expose] public noncomputable section
open Filter Topology Finset Graviterra.Absorption Graviterra.Capped
open scoped Classical
namespace Graviterra.Endpoint

variable {V : Type} {C : Set V → Set V} {i : V} {A : Set V} {t r δ : ℝ}

/-- A robust unit-margin budget for the indicated target and rivals. -/
def Budget (C : Set V → Set V) (i : V) (A : Set V) (t : ℝ) (k : ℕ) :=
  ∀ (D : Type) [Fintype D] [Nonempty D] (s : V → D → ℝ),
    Admits C i A t s → Feasible A (benefit s i) (fun _ => 1) k

theorem has_rival (bad : ∀ k, ¬ Budget C i A r k) : Nonempty A := by
  by_contra none
  apply bad 0
  intro D _ _ s _
  exact ⟨fun _ => 0,by simp,fun a ha => (none ⟨⟨a,ha⟩⟩).elim⟩

def plus (A : Set V) (e : Poles C i) := {a : A | a.val ∈ e.val}
def minus (A : Set V) (e : Poles C i) := {a : A | a.val ∉ C (insert i e.val)}

def poleGame (C : Set V → Set V) (i : V) (A : Set V) : Game A (Poles C i) where
  loop a e := a ∉ plus A e ∧ a ∉ minus A e
  reward a e := if a ∈ plus A e then 1 else 0

theorem score_pencil (a : A) (e : Poles C i) (t : ℝ) :
    (poleGame C i A).score t a e = pencil C i t a.val e := by
  by_cases h : a.val ∈ e.val
  · simp [Game.score,poleGame,plus,pencil,coeff,h]
  by_cases g : a.val ∈ C (insert i e.val) <;>
    simp [Game.score,poleGame,plus,minus,pencil,coeff,h,g]

theorem score_menu (a : A) (e : Poles C i) (t : ℝ) :
    (poleGame C i A).score t a e = rowGap (plus A) (minus A) t a e := by
  rw [score_pencil]
  by_cases g : a.val ∈ C (insert i e.val) <;> simp [rowGap,plus,minus,pencil,coeff,g]

variable [Fintype V]

theorem budget_iff (cl : Closed C) (ht : 0 ≤ t) (i : V) (A : Set V) (k : ℕ) :
    Budget C i A t k ↔ ∃ z : Poles C i → ℕ, (∑ j,z j) ≤ k ∧ (poleGame C i A).word t z := by
  unfold Budget
  rw [← robust_iff cl ht]
  simp [Feasible,Game.word,score_pencil,Subtype.forall]

theorem pole_cut (cl : Closed C) (hr : 0 < r) (bad : ∀ k, ¬ Budget C i A r k) :
    (poleGame C i A).cut r := by
  let _ : Nonempty A := has_rival bad
  rintro ⟨y,hy⟩
  have pos : Positive (plus A (C:=C) (i:=i)) (minus A) r := by
    refine ⟨y.p,y.nonneg,fun a => ?_⟩
    simpa only [score_menu] using hy a
  obtain ⟨k,z,hk,hz⟩ := (integral_positive hr.le).mpr pos
  exact bad k ((budget_iff cl hr.le i A k).mpr
    ⟨z,hk,fun a => by simpa only [score_menu] using hz a (Set.mem_univ _)⟩)

theorem closure_lower (cl : Closed C) (hr : 0 < r) (bad : ∀ k, ¬ Budget C i A r k)
    (hd : 0 < δ) (ht : δ ≤ r) {k : ℕ} (hk : Budget C i A (r-δ) k) :
    1+r ≤ δ*k := by
  let _ : Nonempty A := has_rival bad
  obtain ⟨z,hz,hw⟩ := (budget_iff cl (sub_nonneg.mpr ht) i A k).mp hk
  apply (Game.sharp_cost hr hd (by linarith) (pole_cut cl hr bad) hw).trans
  rw [← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz) hd.le

/-- Even a sequence of feasible budgets with limiting coefficient 1+r forces
a rational threshold. Minimality of these budgets is unnecessary. -/
theorem rational_sequence (cl : Closed C) (hr : 0 < r) (bad : ∀ k, ¬ Budget C i A r k)
    (d : ℕ → ℝ) (w : ℕ → ℕ) (hd : Tendsto d atTop (𝓝 0))
    (hp : ∀ n, 0 < d n ∧ d n ≤ r) (hw : ∀ n, Budget C i A (r-d n) (w n))
    (lim : Tendsto (fun n => d n * w n) atTop (𝓝 (1+r))) :
    ∃ x : ℚ, (x:ℝ) = r := by
  let _ : Nonempty A := has_rival bad
  have cut := pole_cut cl hr bad
  choose z hz hwz using fun n => (budget_iff cl (sub_nonneg.mpr (hp n).2) i A _).mp (hw n)
  refine Game.endpoint hr cut d z hd hwz ?_
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
  · exact fun n => Game.sharp_cost hr (hp n).1 (by linarith [(hp n).2]) cut (hwz n)
  · intro n
    simp only [← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz n) (hp n).1.le

theorem rational_limit (cl : Closed C) (hr : 0 < r) (bad : ∀ k, ¬ Budget C i A r k)
    (W : ℝ → ℕ) (hw : ∀ᶠ δ in 𝓝[>] (0:ℝ), Budget C i A (r-δ) (W δ))
    (lim : Tendsto (fun δ => δ * W δ) (𝓝[>] (0:ℝ)) (𝓝 (1+r))) :
    ∃ x : ℚ, (x:ℝ) = r := by
  let d := fun n : ℕ => (1/2:ℝ)^n
  have hd : Tendsto d atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have hp (n) : 0 < d n := by unfold d; positivity
  have td : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd,Eventually.of_forall hp⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hd.eventually (gt_mem_nhds hr)).and (td.eventually hw))
  let f := fun n : ℕ => n+N
  have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat N
  exact rational_sequence cl hr bad (d ∘ f) (W ∘ d ∘ f) (hd.comp hf)
    (fun n => ⟨hp _,le_of_lt (hN _ (Nat.le_add_left N n)).1⟩)
    (fun n => (hN _ (Nat.le_add_left N n)).2) (lim.comp (td.comp hf))

theorem coefficient (cl : Closed C) (hr : 0 < r) (bad : ∀ k, ¬ Budget C i A r k)
    (W : ℝ → ℕ) (hw : ∀ᶠ δ in 𝓝[>] (0:ℝ), Budget C i A (r-δ) (W δ))
    {c : ℝ} (lim : Tendsto (fun δ => δ * W δ) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    1+r ≤ c ∧ (c = 1+r → ∃ x : ℚ, (x:ℝ) = r) := by
  refine ⟨ge_of_tendsto lim ?_,fun he => rational_limit cl hr bad W hw (he ▸ lim)⟩
  filter_upwards [hw,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with δ h hp ht
  exact closure_lower cl hr bad hp (le_of_lt ht) h

/-- At an irrational obstruction, the scaled cost has a uniform positive
gap above the endpoint, even if no leading coefficient is postulated. -/
theorem strict_gap (cl : Closed C) (hr : 0 < r) (hi : Irrational r)
    (bad : ∀ k, ¬ Budget C i A r k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ r → δ ≤ ε →
      ∀ k, Budget C i A (r-δ) k → 1+r+ε ≤ δ*k := by
  by_contra! no
  let u := fun n : ℕ => (1/2:ℝ)^n
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose d hp ht small w hw upper using fun n => no (u n) (by unfold u; positivity)
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (hp n).le) small
  apply hi
  apply rational_sequence cl hr bad d w hd (fun n => ⟨hp n,ht n⟩) hw
  have top : Tendsto (fun n => 1+r+u n) atTop (𝓝 (1+r)) := by
    simpa using (tendsto_const_nhds (x:=1+r)).add hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
    (fun n => closure_lower cl hr bad (hp n) (ht n) (hw n)) (fun n => (upper n).le)

end Graviterra.Endpoint

module
public import TetraStereo.ConstructionPrescribed
public import TetraStereo.GameValues

/-! Graviterra • realize the law-density and localization statements in the game model. -/
open Matrix Finset Graviterra.Laws Graviterra.Absorption
open scoped Classical
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

abbrev Table (n : ℕ) := Index n → Index n → ℚ

def localGame (B : Table n) : Game (Index n) (Index n) where
  loop i j := i = j ∧ plain 0 j ≠ 0
  reward := B

theorem local_eq (B : Table n) (i j : Index n) :
    (localGame B).loop i j ↔ plain 0 i = plain 0 j ∧ plain 0 j ≠ 0 := by
  cases i <;> cases j <;> simp [localGame,plain]
  grind

theorem local_entry {B : Table n} (hz : ∀ j, j ≠ 0 → B (some j) (some j) = 0)
    (α : ℝ) (i j : Index n) :
    (localGame B).gap α i j = (B i j:ℝ) - α * (physical 0 i j:ℝ) := by
  by_cases h : (localGame B).loop i j
  · have h' := (local_eq _ _ _).mp h
    have he : B i j = 0 := by
      obtain ⟨rfl,hj⟩ := h
      cases i with
      | none => exact False.elim (hj rfl)
      | some k => exact hz k hj
    simp [Game.gap,h,physical,coarse,h',he]
  · have h' := mt (local_eq _ _ _).mpr h
    simp [Game.gap,h,physical,coarse,h'];rfl

theorem local_equalizers {B : Table n} (hz : ∀ j, j ≠ 0 → B (some j) (some j) = 0)
    {α : ℝ} {x y : Index n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hr : whole α B (physical 0) y) (hl : whole α (tr B) (physical 0) x) :
    (localGame B).rowEqual x α ∧ (localGame B).colEqual y α := by
  constructor
  · refine ⟨hx,fun j => ⟨none,?_⟩,fun j => ?_⟩
    · rintro ⟨rfl,hj⟩;exact hj rfl
    · have h := hl j
      unfold linQ at h
      rw [← sub_eq_zero.mpr h,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have e : physical 0 j i = physical 0 i j := by
        by_cases he : plain 0 j = plain 0 i
        · simp [physical,coarse,he]
        · simp [physical,coarse,he,Ne.symm he]
      rw [local_entry hz,e]
      unfold tr;ring
  · refine ⟨hy,fun i => ⟨none,fun h => h.2 rfl⟩,fun i => ?_⟩
    have h := hr i
    unfold linQ at h
    rw [← sub_eq_zero.mpr h,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [local_entry hz];ring

theorem local_wait (B : Table n) (x y : Mix (Index n))
    {η : ℝ} (hη : 0 < η) (hx : ∀ i, i ≠ 0 → x.p (some i) ≤ η) :
    Game.joint x y (localGame B).waiting ≤ η := by
  have h (j : Index n) : (∑ i, x.p i * (localGame B).waiting i j) ≤ η := by
    cases j with
    | none => simp [Game.waiting,localGame,plain,hη.le]
    | some k =>
      by_cases hk : k = 0
      · simp [Game.waiting,localGame,plain,hk,hη.le]
      · simpa [Game.waiting,localGame,plain,hk] using hx k hk
  rw [Game.joint,sum_comm]
  calc
    _ ≤ ∑ j, y.p j * η := by
      refine sum_le_sum fun j _ => ?_
      simp_rw [mul_comm (x.p _) (y.p _),mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (h j) (y.nonneg j)
    _ = η := by rw [←sum_mul,y.prob,one_mul]

theorem local_wait' (B : Table n) (x y : Mix (Index n))
    {η : ℝ} (hη : 0 < η) (hy : ∀ i, i ≠ 0 → y.p (some i) ≤ η) :
    Game.joint x y (localGame B).waiting ≤ η := by
  apply le_trans _ (local_wait B y x hη hy)
  rw [Game.joint, Game.joint,sum_comm]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  have he : (localGame B).waiting i j = (localGame B).waiting j i := by
    by_cases e : i = j
    · rw [e]
    · simp [Game.waiting,localGame,e,Ne.symm e]
  rw [he,mul_comm (x.p i)]


theorem prescribed_game (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {u v : Index (n+1) → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hus : ∑ i, u i = 1) (hvs : ∑ i, v i = 1)
    {ε ρ : ℝ} (he : 0 < ε) (hp : 0 < ρ) :
    ∃ (B : Table (n+1)) (x y : Index (n+1) → ℝ),
    (∀ j, j ≠ 0 → B (some j) (some j) = 0) ∧
    (localGame B).StrongValue α ∧
    (localGame B).rowEqual x α ∧ (localGame B).colEqual y α ∧
    Single α B (physical 0) y ∧ Single α (tr B) (physical 0) x ∧
    (∀ i, |x i / (∑ j, x j) - u i| < ε) ∧
    (∀ i, |y i / (∑ j, y j) - v i| < ε) ∧
    (∀ i j, |(localGame B).gap α i j| < ρ) ∧
    0 < B none none - B none (some 0) - B (some 0) none + B (some 0) (some 0) := by
  obtain ⟨B,x,y,hz,hr,hl,h₁,h₂,hx,hy,hw,hdiff⟩ := prescribed α ha hd hu hv hus hvs he hp
  obtain ⟨hx',hy'⟩ := local_equalizers hz (fun i => (hx i).1) (fun i => (hy i).1) hr hl
  exact ⟨B,x,y,hz,Game.strong ⟨x,y,hx',hy'⟩,hx',hy',h₁,h₂,fun i => (hx i).2,
    fun i => (hy i).2,fun i j => by rw [local_entry hz];exact hw i j,hdiff⟩

theorem small_law (k : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ x : Index k → ℝ, (∀ i, 0 < x i) ∧ (∑ i, x i = 1) ∧ ∀ i, x (some i) ≤ η/2 := by
  let t := min (η/2) (1 / ((k:ℝ)+2))
  have ht : 0 < t := by unfold t;positivity
  have h : ((k:ℝ)+2) * t ≤ 1 :=
    (le_div_iff₀' (by positivity : 0 < (k:ℝ)+2)).mp (min_le_right _ _)
  let x : Index k → ℝ := fun i => match i with
    | none => 1 - ((k:ℝ)+1)*t
    | some _ => t
  refine ⟨x,fun i => ?_,?_,fun _ => min_le_left _ _⟩
  · cases i
    · change 0 < 1 - ((k:ℝ)+1)*t
      linarith
    · exact ht
  · simp [Fintype.sum_option,x]

theorem localized_game (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {η ρ : ℝ} (he : 0 < η) (hp : 0 < ρ) :
    ∃ (B : Table (n+1)) (x y : Mix (Index (n+1))) (q : ℝ),
    (localGame B).StrongValue α ∧
    (∀ i j, |(localGame B).gap α i j| < ρ) ∧
    q < η ∧ (∀ i, 0 < x.p i) ∧ (∀ i, 0 < y.p i) ∧
    (∀ c, (localGame B).Control (fun _ => x) c α q) ∧
    (∀ r, (localGame B).Control r (fun _ => y) α q) := by
  let q := min (η/2) (1/2)
  have hq : 0 < q := by unfold q;positivity
  have hq₁ : q < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hq₂ : q < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨u,hu,hus,hsmall⟩ := small_law (n+1) hq
  obtain ⟨B,x,y,_,hs,hx,hy,_,_,hr,hc,hw,_⟩ := prescribed_game α ha hd hu hu hus hus
    (half_pos hq) hp
  obtain ⟨_,a⟩ := Game.row_control hx
  obtain ⟨_,b⟩ := Game.col_control hy
  refine ⟨B,Game.normalize x hx.1,Game.normalize y hy.1,q,hs,hw,hq₂,Game.norm_pos _ hx.1,
    Game.norm_pos _ hy.1,fun c => ⟨hq.le,hq₁,(a c).center,fun h => local_wait B _ (c h) hq ?_⟩,
    fun r => ⟨hq.le,hq₁,(b r).center,fun h => local_wait' B (r h) _ hq ?_⟩⟩
  · intro i _
    simp only [Game.normalize]
    linarith [(abs_lt.mp (hr (some i))).2,hsmall i]
  · intro i _
    simp only [Game.normalize]
    linarith [(abs_lt.mp (hc (some i))).2,hsmall i]


module
public import TetraStereo.ClosureAlgebraic

@[expose] public section
/-!
# Graviterra • Independent prescription of the threshold and growth order

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Each new layer has one balanced signed menu. Every subsequent column
incurs a loss on every row of the new layer. Integer costs multiply,
up to fixed positive factors, by the reciprocal distance to threshold.
-/

noncomputable section
namespace Graviterra.Capped.Menu
open Finset
open scoped Classical

variable {r t : ℝ} {M T : Menu} {k h : ℕ}

def Good (M : Menu) (t : ℝ) (k : ℕ) := Feasible Set.univ (rowGap M.P M.N t) (fun _ => 1) k

def Rate (M : Menu) (r : ℝ) (h : ℕ) : Prop :=
  ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ t, 0 ≤ t →
    (∀ n, M.Good t n → t < r ∧ (r/2 ≤ t → c ≤ (r-t)^h*n)) ∧
    (t < r → ∃ n, M.Good t n ∧ (r-t)^h*n ≤ B)

theorem start (hM : Boundary M.P M.N r) : Rate M r 1 := by
  obtain ⟨B,pos,up⟩ := gap_upper hM
  refine ⟨1,B,by norm_num,pos,fun t ht => ⟨?_,?_⟩⟩
  · intro n hn
    have h := gap_lower hM.1 hn
    exact ⟨h.1,fun _ => by simpa using h.2⟩
  · intro lt
    simpa [Good] using up t ht lt

def prepend (M T : Menu) : Menu where
  rows := M.rows ⊕ T.rows
  cols := M.cols ⊕ T.cols
  P := Sum.elim (fun e => Sum.inl '' M.P e) (fun e => Sum.inr '' T.P e)
  N := Sum.elim (fun e => Sum.inl '' M.N e)
    (fun e => Set.range Sum.inl ∪ Sum.inr '' T.N e)
  dis := by
    rintro (e|e)
    · apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
      exact Set.disjoint_left.mp (M.dis e) ha (Sum.inl.inj eq ▸ hb)
    · apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,rfl⟩ (⟨b,eq⟩|⟨b,hb,eq⟩)
      · contradiction
      · exact Set.disjoint_left.mp (T.dis e) ha (Sum.inr.inj eq ▸ hb)
  gain := by
    rintro (e|e)
    · exact (M.gain e).image _
    · exact (T.gain e).image _
  loss := by
    rintro (e|e)
    · exact (M.loss e).image _
    · exact ((T.loss e).image _).mono Set.subset_union_right

theorem regroup :
    (prepend M T).Good t k ↔
      ∃ (x : M.cols → ℕ) (y : T.cols → ℕ),
        (∑ e, x e) + (∑ e, y e) ≤ k ∧
        (∀ a, 1 + t * (↑(∑ e, y e) : ℝ) ≤ ∑ e, (x e : ℝ) * rowGap M.P M.N t a e) ∧
        ∀ a, 1 ≤ ∑ e, (y e : ℝ) * rowGap T.P T.N t a e := by
  have eq (z : M.cols ⊕ T.cols → ℕ) (a : M.rows) :
      (∑ e, (z e : ℝ) * rowGap (prepend M T).P (prepend M T).N t (.inl a) e) =
      (∑ e, (z (.inl e) : ℝ) * rowGap M.P M.N t a e) - t * (↑(∑ e, z (.inr e)) : ℝ) := by
    rw [Fintype.sum_sum_type]
    dsimp [rowGap,prepend]
    simp [Set.mem_image,Set.mem_range,← sum_mul,← Nat.cast_sum,sub_eq_add_neg,mul_comm t]
  have eq' (z : M.cols ⊕ T.cols → ℕ) (a : T.rows) :
      (∑ e, (z e : ℝ) * rowGap (prepend M T).P (prepend M T).N t (.inr a) e) =
      (∑ e, (z (.inr e) : ℝ) * rowGap T.P T.N t a e) := by
    rw [Fintype.sum_sum_type]
    dsimp [rowGap,prepend]
    simp [Set.mem_image,Set.mem_range]
  constructor
  · rintro ⟨z,sz,w⟩
    refine ⟨z ∘ Sum.inl,z ∘ Sum.inr,?_,?_,?_⟩
    · exact le_trans (Fintype.sum_sum_type z).ge sz
    · intro a
      exact le_sub_iff_add_le.mp ((w (.inl a) trivial).trans (eq z a).le)
    · intro a
      exact (w (.inr a) trivial).trans (eq' z a).le
  · rintro ⟨x,y,sz,hx,hy⟩
    let z := Sum.elim x y
    refine ⟨z,(Fintype.sum_sum_type z).le.trans sz,?_⟩
    rintro (a|a) _
    · exact (le_sub_iff_add_le.mpr (hx a)).trans (eq z a).ge
    · exact (hy a).trans (eq' z a).ge

theorem lower_margin (hM : Boundary M.P M.N r) (lt : t < r) (x : M.cols → ℕ) (b : ℝ)
    (win : ∀ a, b ≤ ∑ e, (x e : ℝ) * rowGap M.P M.N t a e) :
    b ≤ (r-t) * (↑(∑ e, x e) : ℝ) := by
  have small : ∃ a, (∑ e, (x e : ℝ) * rowGap M.P M.N r a e) ≤ 0 := by
    by_contra! pos
    exact hM.1 ⟨_,fun e => Nat.cast_nonneg (x e),pos⟩
  obtain ⟨a,ha⟩ := small
  have each (e : M.cols) :
      (x e : ℝ) * rowGap M.P M.N t a e ≤
      (x e : ℝ) * rowGap M.P M.N r a e + (r-t)*x e := by
    unfold rowGap
    split_ifs <;> linarith [mul_nonneg (sub_nonneg.mpr lt.le) (Nat.cast_nonneg (α := ℝ) (x e))]
  have estimate := sum_le_sum (s := univ) (fun e _ => each e)
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum] at estimate
  linarith [win a]

theorem auxiliary {m n K B H : ℝ} (ht : 0 ≤ t) (lt : t < r)
    (hm : 0 ≤ m) (hn : 0 ≤ n)
    (cost : K ≤ 2 + t * n) (short : (r-t) * m ≤ B)
    (later : (r-t)^h * n ≤ H) :
    (r-t)^(h+1) * (K*m+n) ≤ (2*r^h + r*H)*B + r*H := by
  have hp : 0 ≤ r-t := sub_nonneg.mpr lt.le
  have q : 0 ≤ (r-t)^h := pow_nonneg hp _
  have ub : r-t ≤ r := by linarith
  have hy : (r-t)^h * K ≤ 2*r^h + r*H := by
    calc
      _ ≤ (r-t)^h * (2+t*n) := mul_le_mul_of_nonneg_left cost q
      _ = 2*(r-t)^h + t*((r-t)^h*n) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp ub h) (by norm_num))
        (mul_le_mul lt.le later (mul_nonneg q hn) (ht.trans lt.le))
  rw [pow_succ]
  calc
    _ = ((r-t)^h*K)*((r-t)*m) + (r-t)*((r-t)^h*n) := by ring
    _ ≤ _ := add_le_add (mul_le_mul hy short (mul_nonneg hp hm)
      (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (ht.trans lt.le) _))
        (mul_nonneg (ht.trans lt.le) ((mul_nonneg q hn).trans later))))
      (mul_le_mul ub later (mul_nonneg q hn) (ht.trans lt.le))

theorem add_layer (pos : 0 < r) (hM : Boundary M.P M.N r) (rate : T.Rate r h) :
    (M.prepend T).Rate r (h+1) := by
  obtain ⟨c,H,hc,hH,rates⟩ := rate
  obtain ⟨B,hB,base⟩ := gap_upper hM
  refine ⟨r/2*c,(2*r^h + r*H)*B + r*H,by positivity,by positivity,?_⟩
  intro t ht
  constructor
  · intro n win
    obtain ⟨x,y,size,hx,hy⟩ := regroup.mp win
    have yes : Good T t (∑ e, y e) := ⟨y,le_rfl,fun a _ => hy a⟩
    obtain ⟨lt,low⟩ := (rates t ht).1 _ yes
    refine ⟨lt,?_⟩
    intro near
    have le := lower_margin hM lt x _ hx
    have low' : t * (↑(∑ e, y e) : ℝ) ≤ (r-t)*n := by
      have cost : (↑(∑ e, x e) : ℝ) ≤ n := by
        exact_mod_cast (show ∑ e, x e ≤ n by omega)
      linarith [mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr lt.le)]
    calc
      _ ≤ t*((r-t)^h*(↑(∑ e, y e) : ℝ)) := mul_le_mul near (low near) hc.le ht
      _ = (r-t)^h * (t*(↑(∑ e, y e) : ℝ)) := by ring
      _ ≤ (r-t)^h * ((r-t)*n) := mul_le_mul_of_nonneg_left low' (pow_nonneg (sub_nonneg.mpr lt.le) _)
      _ = _ := by ring
  · intro lt
    obtain ⟨m,⟨x,sx,hx⟩,cost⟩ := base t ht lt
    obtain ⟨n,⟨y,sy,hy⟩,later⟩ := (rates t ht).2 lt
    let K := ⌊t*(n:ℝ)⌋₊ + 2
    have small : (K : ℝ) ≤ 2 + t*n := by
      unfold K
      push_cast
      linarith [Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg n))]
    refine ⟨K*m+n,regroup.mpr ⟨fun e => K*x e,y,?_,?_,fun a => hy a trivial⟩,?_⟩
    · rw [← mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ sx) sy
    · intro a
      simp only [Nat.cast_mul,mul_assoc,← mul_sum]
      have need : 1 + t * (↑(∑ e, y e) : ℝ) ≤ K := by
        have len : (↑(∑ e, y e) : ℝ) ≤ n := by exact_mod_cast sy
        unfold K
        push_cast
        push_cast at len
        linarith [Nat.lt_floor_add_one (t*n),mul_le_mul_of_nonneg_left len ht]
      exact need.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (hx a trivial))
    · rw [Nat.cast_add,Nat.cast_mul]
      exact auxiliary ht lt (Nat.cast_nonneg _) (Nat.cast_nonneg _) small cost later

theorem prescribe {r : ℝ} (pos : 0 < r) (alg : IsAlgebraic ℚ r)
    (k : ℕ) : ∃ M : Menu, M.Rate r (k+1) := by
  obtain ⟨M,hM⟩ := algebraic_boundary pos alg
  induction k with
  | zero => exact ⟨M,start hM⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    exact ⟨_,add_layer pos hM hT⟩

/-- ONE §6, existence at the level of power-law order. All other labels are
rivals. Both the threshold and the positive integer exponent are prescribed.
This does not assume or prove existence of the limiting leading constant. -/
theorem all_orders {r : ℝ} (pos : 0 < r) (alg : IsAlgebraic ℚ r)
    {h : ℕ} (positive : 0 < h) :
    ∃ (R : Type) (_ : Fintype R) (C : Set (Option R) → Set (Option R)) (c B : ℝ),
      Closed C ∧ 0 < c ∧ 0 < B ∧ ∀ t, 0 ≤ t →
      (∀ n, Double.Guarantee C t n → t < r ∧ (r/2 ≤ t → c ≤ (r-t)^h*n)) ∧
      (t < r → ∃ n, Double.Guarantee C t n ∧ (r-t)^h*n ≤ B) := by
  obtain _|k := h
  · omega
  obtain ⟨M,c,B,hc,hB,rate⟩ := prescribe pos alg k
  obtain ⟨C,cl,imp⟩ := Double.simulate M.dis M.gain M.loss
  refine ⟨_,inferInstance,C,c,B+B,cl,hc,by linarith,?_⟩
  intro t ht
  refine ⟨fun n w => (rate t ht).1 n ((imp t ht n).1 w),?_⟩
  intro lt
  obtain ⟨n,win,cost⟩ := (rate t ht).2 lt
  exact ⟨n+n,(imp t ht n).2 win,by rw [Nat.cast_add,mul_add];linarith⟩

end Graviterra.Capped.Menu

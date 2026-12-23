module
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Graviterra · The sharp error in a missed win
Michael J Reale, Ph.D. and ChatGPT Astra (AI).

A row is the score of a rival relative to the root. A prefix contains
all positive lengths through N. Each finite set counts distinct rows.
-/

noncomputable section
namespace Graviterra.MissedWin
open Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
  {N k t : ℕ} {V : Finset (I → ℝ)} {R A B : ℝ} {w : I → ℝ}

/-- Probability vectors. -/
def simplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Frequencies obtained with between one and N letters. -/
def grid (I : Type*) [Fintype I] (N : ℕ) : Set (I → ℝ) :=
  {p | ∃ m : ℕ, 0 < m ∧ m ≤ N ∧ ∃ a : I → ℕ, ∑ i, a i = m ∧ ∀ i, p i = a i / (m:ℝ)}

def score (v p : I → ℝ) := ∑ i, v i * p i

/-- A is the attained maximum of the minimum of the negated row scores. -/
def Peak (V : Finset (I → ℝ)) (D : Set (I → ℝ)) (A : ℝ) : Prop :=
  (∃ p ∈ D, ∀ v ∈ V, score v p ≤ -A) ∧
  (∀ p ∈ D, ∃ v ∈ V, -A ≤ score v p)

/-- Every row has oscillation at most R. -/
def Width (V : Finset (I → ℝ)) (R : ℝ) : Prop :=
  ∀ v ∈ V, ∀ i j, v i - v j ≤ R

def gap (d N : ℕ) : ℝ :=
  let k := min N (d / 2)
  (k:ℝ) * (d - (k:ℝ)) / (d * (N:ℝ))

omit [DecidableEq I] in
theorem grid_sub (I : Type*) [Fintype I] (N : ℕ) : grid I N ⊆ simplex I := by
  rintro p ⟨m,hm,_,a,ha,hp⟩
  constructor
  · intro i
    rw [hp]
    positivity
  simp_rw [hp,← Finset.sum_div,← Nat.cast_sum,ha]
  exact div_self (by positivity)

theorem grid_compact (I : Type*) [Fintype I] (N : ℕ) : IsCompact (grid I N) := by
  apply Set.Finite.isCompact
  let f := fun x : Fin (N+1) × (I → Fin (N+1)) => fun i => ((x.2 i).val : ℝ) / x.1.val
  refine (Set.finite_range f).subset ?_
  rintro p ⟨m,_,le,a,ha,hp⟩
  have bd (i : I) : a i < N + 1 := by
    have h : a i ≤ ∑ j, a j :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  exact ⟨(⟨m,by omega⟩,fun i => ⟨a i,bd i⟩),funext fun i => (hp i).symm⟩

omit [DecidableEq I] in
theorem optimum (ne : V.Nonempty) {D : Set (I → ℝ)} (hd : D.Nonempty)
    (hc : IsCompact D) : ∃ A, Peak V D A := by
  let f := fun p => V.sup' ne (fun v => score v p)
  have cont : Continuous f := by
    apply Continuous.finset_sup'_apply (f := fun v p => score v p)
    exact fun v _ => continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hd cont.continuousOn
  refine ⟨-f x,⟨x,hx,?_⟩,?_⟩
  · intro v hv
    rw [neg_neg]
    exact le_sup' (fun v => score v x) hv
  intro y hy
  obtain ⟨v,hv,h⟩ := exists_mem_eq_sup' ne (fun z => score z y)
  refine ⟨v,hv,?_⟩
  rw [neg_neg]
  exact (hm hy).trans_eq h

theorem attained [Nonempty I] (ne : V.Nonempty) (hn : 0 < N) :
    (∃ A, Peak V (simplex I) A) ∧ ∃ B, Peak V (grid I N) B := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have e : (fun j : I => if i = j then (1:ℝ) else 0) ∈ grid I N := by
    refine ⟨1,by decide,hn,fun j => if i = j then 1 else 0,by simp,?_⟩
    intro j
    by_cases h : i = j <;> simp [h]
  have hc : IsCompact (simplex I) := by
    have hh : simplex I = (⋂ i : I, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = (1:ℝ)} := by
      ext p; simp [simplex]
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0:I → ℝ)) (b := 1))
    · rw [hh]
      exact IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    intro x hx
    exact ⟨hx.1,fun i => (single_le_sum (f := x) (fun i _ => hx.1 i) (mem_univ i)).trans_eq hx.2⟩
  exact ⟨optimum ne ⟨_,grid_sub _ _ e⟩ hc,
    optimum ne ⟨_,e⟩ (grid_compact I N)⟩

/-- Integer and fractional parts of Np. -/
def Split (N t : ℕ) (w : I → ℝ) (a : I → ℕ) (r : I → ℝ) : Prop :=
  (∑ i, a i) + t = N ∧ (∑ i, r i) = t ∧
  (∀ i, 0 ≤ r i ∧ r i < 1) ∧ ∀ i, (N:ℝ)*w i = a i + r i

omit [DecidableEq I] in
theorem split [Nonempty I] (N : ℕ) (hw : w ∈ simplex I) :
    ∃ t, t ≤ N ∧ t < Fintype.card I ∧ ∃ a r, Split N t w a r := by
  let a := fun i => ⌊(N:ℝ)*w i⌋₊
  let r := fun i => (N:ℝ)*w i - a i
  have bounds (i) : 0 ≤ r i ∧ r i < 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw.1 i))),
      by unfold r a; linarith [Nat.lt_floor_add_one ((N:ℝ)*w i)]⟩
  have eq : ∑ i, r i = (N:ℝ) - ∑ i, (a i:ℝ) := by
    simp only [r,Finset.sum_sub_distrib,← Finset.mul_sum,hw.2,mul_one]
  have le : ∑ i, a i ≤ N := by
    have h : 0 ≤ ∑ i, r i := sum_nonneg fun i _ => (bounds i).1
    rw [eq,sub_nonneg] at h
    exact_mod_cast h
  let t := N - ∑ i, a i
  have h : ∑ i, r i = (t:ℝ) := by rwa [show (t:ℝ) = N - ∑ i, (a i:ℝ) by simp [t,Nat.cast_sub le]]
  have lt : (t:ℝ) < Fintype.card I := by
    rw [← h]
    simpa using (sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
      (f := r) (g := fun _ => (1:ℝ)) fun i _ => (bounds i).2)
  exact ⟨t,Nat.sub_le _ _,by exact_mod_cast lt,a,r,by omega,h,bounds,fun i => by unfold r;ring⟩

def bit (T : Finset I) (i : I) : ℕ := if i ∈ T then 1 else 0

theorem bit_sum (T : Finset I) : ∑ i, bit T i = T.card := by
  simp [bit]

theorem bit_sum_mul (T : Finset I) (u : I → ℝ) :
    ∑ i, (bit T i : ℝ) * u i = ∑ i ∈ T, u i := by
  simp [bit,ite_mul]

theorem swing {r : I → ℝ} (T : Finset I) (ht : T.card = t) (hr : ∑ i, r i = (t:ℝ)) :
    (∑ i ∈ T, ∑ j ∈ Tᶜ, (r i - r j)) =
      Fintype.card I * (∑ i ∈ T, r i) - (t:ℝ)^2 := by
  have h : ∑ i ∈ Tᶜ, r i = (t:ℝ) - ∑ i ∈ T, r i := by
    rw [eq_sub_iff_add_eq,add_comm,sum_add_sum_compl,hr]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,h,← mul_sum,card_compl,ht]
  rw [Nat.cast_sub (by simpa [ht] using card_le_univ T)]
  ring

theorem largest (r : I → ℝ) (ht : t ≤ Fintype.card I) :
    ∃ T : Finset I, T.card = t ∧ ∀ i ∈ T, ∀ j ∈ Tᶜ, 0 ≤ r i - r j := by
  have ne : (univ.powersetCard t : Finset (Finset I)).Nonempty := by
    obtain ⟨T,hT,h⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using ht)
    exact ⟨T,mem_powersetCard.mpr ⟨hT,h⟩⟩
  obtain ⟨T,hT,top⟩ := exists_max_image _ (fun S => ∑ i ∈ S, r i) ne
  have sz := (mem_powersetCard.mp hT).2
  refine ⟨T,sz,?_⟩
  intro i hi j hj
  have out := mem_compl.mp hj
  have he : j ∉ T.erase i := fun h => out (mem_of_mem_erase h)
  have le := top (insert j (T.erase i)) (mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_insert_of_notMem he,card_erase_add_one hi,sz]⟩)
  rw [sum_insert he,← add_sum_erase T r hi] at le
  exact sub_nonneg.mpr (le_of_add_le_add_right le)

theorem parabola {d : ℕ} (hn : t ≤ N) (hk : k = min N (d/2)) :
    (t:ℝ)*(d - (t:ℝ)) ≤ k * (d - (k:ℝ)) ∧
    ((t:ℝ)*(d - (t:ℝ)) = k * (d - (k:ℝ)) → t = k ∨ t + k = d) := by
  constructor
  · rcases le_total t k with h|h
    · have p : (0:ℝ) ≤ k - (t:ℝ) := sub_nonneg.mpr (by exact_mod_cast h)
      have q : (0:ℝ) ≤ d - (k:ℝ) - t := by
        have : (k:ℝ) + t ≤ d := by exact_mod_cast (show k+t ≤ d by omega)
        linarith
      nlinarith [mul_nonneg p q]
    rcases h.eq_or_lt with e|e
    · rw [e]
    have p : (0:ℝ) ≤ t - (k:ℝ) := sub_nonneg.mpr (by exact_mod_cast h)
    have q : (0:ℝ) ≤ (k:ℝ) + t - d := by
      exact sub_nonneg.mpr (by exact_mod_cast (show d ≤ k+t by omega))
    nlinarith [mul_nonneg p q]
  intro e
  have z : ((t:ℝ) - k) * ((t:ℝ)+k-d) = 0 := by nlinarith
  rcases mul_eq_zero.mp z with h|h
  · left; exact_mod_cast (sub_eq_zero.mp h)
  right; exact_mod_cast (sub_eq_zero.mp h)


/-- One rounded word costs the sum of the upward remainders times R.
At equality the row attaining the bound has exactly this set of high coordinates. -/
theorem roundRow [Nonempty I] {a : I → ℕ} {r : I → ℝ} (hn : 0 < N)
    (hs : Split N t w a r) (hw : ∀ v ∈ V, score v w ≤ -A)
    (hb : Peak V (grid I N) B) (width : Width V R)
    (T : Finset I) (ht : T.card = t) :
    (N:ℝ)*(A-B) ≤ R*(t - ∑ i ∈ T, r i) ∧
    (0 < R → (∀ i, 0 < r i) → R*(t - ∑ i ∈ T, r i) ≤ (N:ℝ)*(A-B) →
      ∃ v ∈ V, ∀ i, i ∈ T ↔ v i = univ.inf' univ_nonempty v + R) := by
  obtain ⟨ha,hr,bd,split⟩ := hs
  let q : I → ℝ := fun i => ((a i:ℝ) + bit T i) / N
  have hq : q ∈ grid I N := by
    refine ⟨N,hn,le_rfl,(fun i => a i + bit T i),?_,?_⟩
    · rw [sum_add_distrib,bit_sum,ht,ha]
    exact fun i => by simp [q]
  obtain ⟨v,hv,below⟩ := hb.2 q hq
  let m := univ.inf' univ_nonempty v
  have osc (i : I) : 0 ≤ v i - m ∧ v i - m ≤ R := by
    obtain ⟨j,_,e⟩ := exists_mem_eq_inf' univ_nonempty v
    exact ⟨sub_nonneg.mpr (inf'_le v (mem_univ i)),by unfold m; rw [e];exact width _ hv i j⟩
  let D := fun i => (v i - m) * ((bit T i:ℝ) - r i)
  let L := fun i => (bit T i:ℝ) * (R*(1-r i))
  have upper (i) : D i ≤ L i := by
    unfold D L bit
    by_cases h : i ∈ T
    · simpa [h] using mul_le_mul_of_nonneg_right (osc i).2 (sub_nonneg.mpr (bd i).2.le)
    simp only [h,ite_false,Nat.cast_zero,zero_sub,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (osc i).1 (neg_nonpos.mpr (bd i).1)
  have total : ∑ i, D i = (N:ℝ) * (score v q - score v w) := by
    have eq (i) : D i = (N:ℝ)*(v i*q i - v i*w i) - m*((bit T i:ℝ)-r i) := by
      have e : (N:ℝ)*q i = a i + (bit T i:ℝ) := mul_div_cancel₀ _ (by positivity)
      unfold D
      linear_combination v i * (split i) - v i * e
    simp_rw [eq,sum_sub_distrib,← mul_sum,sum_sub_distrib,← Nat.cast_sum,bit_sum,ht,hr,sub_self,mul_zero,sub_zero]
    rfl
  have lim : ∑ i, L i = R * (t - ∑ i ∈ T, r i) := by
    unfold L
    rw [bit_sum_mul,← mul_sum,sum_sub_distrib]
    simp [ht]
  have lo : (N:ℝ)*(A-B) ≤ ∑ i, D i := by
    rw [total]
    exact mul_le_mul_of_nonneg_left (by linarith [hw _ hv]) (Nat.cast_nonneg N)
  have le := sum_le_sum (s := univ) (fun i _ => upper i)
  refine ⟨(lo.trans le).trans_eq lim,?_⟩
  intro pos pr hi
  have eq : ∑ i, (L i - D i) = 0 := by
    rw [sum_sub_distrib,sub_eq_zero]
    exact le_antisymm (lim.le.trans (hi.trans lo)) le
  refine ⟨v,hv,?_⟩
  intro i
  have e := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => sub_nonneg.mpr (upper i))).mp eq i (mem_univ i))
  change i ∈ T ↔ v i = m + R
  by_cases h : i ∈ T
  · simp only [L,D,bit,h,ite_true,Nat.cast_one,one_mul] at e
    have := mul_right_cancel₀ (sub_pos.mpr (bd i).2).ne' e
    exact iff_of_true h (by linarith)
  simp only [L,D,bit,h,ite_false,Nat.cast_zero,zero_mul,zero_sub] at e
  have := (mul_eq_zero.mp e.symm).resolve_right (neg_ne_zero.mpr (pr i).ne')
  exact iff_of_false h (by linarith)


/-- Vanishing cross differences at a maximal rounded set force every
    remainder to be the same positive number. -/
theorem flat {r : I → ℝ} {T : Finset I} (hT : T.card = t) (pos : 0 < t)
    (lt : t < Fintype.card I) (hr : ∑ i, r i = (t:ℝ))
    (hl : ∀ i ∈ T, ∀ j ∈ Tᶜ, 0 ≤ r i - r j)
    (he : (∑ i ∈ T, ∑ j ∈ Tᶜ, (r i - r j)) = 0) :
    (∀ i, 0 < r i) ∧ ∀ U : Finset I, U.card = t → ∑ i ∈ U, r i = ∑ i ∈ T, r i := by
  have e (i) (hi : i ∈ T) (j) (hj : j ∈ Tᶜ) : r i = r j := by
    have inner := (sum_eq_zero_iff_of_nonneg
      (fun i hi => sum_nonneg (hl i hi))).mp he i hi
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (hl i hi)).mp inner j hj)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Tᶜ.card by rw [card_compl];omega)
  have const (i) : r i = r a := by
    by_cases h : i ∈ T
    · exact (e i h b hb).trans (e a ha b hb).symm
    exact (e a ha i (mem_compl.mpr h)).symm
  have mass (U : Finset I) : ∑ i ∈ U, r i = (U.card:ℝ)*r a :=
    (sum_congr rfl (fun i _ => const i)).trans (by simp)
  have gt : 0 < r a := by
    by_contra! h
    have z := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (univ : Finset I).card) h
    rw [← mass,hr] at z
    exact (not_lt.mpr z) (by positivity)
  exact ⟨fun i => by rw [const]; exact gt,fun U hu => by rw [mass,mass,hT,hu]⟩

/-- The bound uses every frequency of denominator at most N.
    Equality at a nonzero width forces the full binomial number of distinct rows. -/
theorem sharp [Nonempty I] (hn : 0 < N) (width : Width V R)
    (ha : Peak V (simplex I) A) (hb : Peak V (grid I N) B) :
    0 ≤ A - B ∧ A - B ≤ R * gap (Fintype.card I) N ∧
      (2 ≤ Fintype.card I → 0 < R → A - B = R * gap (Fintype.card I) N →
        (Fintype.card I).choose (min N (Fintype.card I / 2)) ≤ V.card) := by
  obtain ⟨q,hq,h⟩ := hb.1
  obtain ⟨v,hv,hv'⟩ := ha.2 q (grid_sub _ _ hq)
  have z : 0 ≤ A - B := by linarith [h _ hv]
  obtain ⟨i⟩ := ‹Nonempty I›
  have nn : 0 ≤ R := by simpa using width _ hv i i
  let d := Fintype.card I
  let k := min N (d/2)
  have nd : 0 < d := Fintype.card_pos
  obtain ⟨w,hw,up⟩ := ha.1
  obtain ⟨t,le,lt,a,r,hs⟩ := split N hw
  have hr := hs.2.1
  obtain ⟨T,hT,hl⟩ := largest r lt.le
  have row := (roundRow hn hs up hb width T hT).1
  let u := ∑ i ∈ T, r i
  have cross := swing T hT hr
  have cen : 0 ≤ d * u - (t:ℝ)^2 :=
    cross ▸ sum_nonneg (fun i hi => sum_nonneg (hl i hi))
  have m : (d:ℝ)*(t-u) ≤ t*(d - (t:ℝ)) := by nlinarith
  have mx := parabola (k := k) (d := d) le rfl
  have p : (0:ℝ) < d * (N:ℝ) := by positivity
  have c1 : (A-B)*(d*N:ℝ) ≤ R*((d:ℝ)*(t-u)) := by
    unfold u
    nlinarith only [mul_le_mul_of_nonneg_left row (Nat.cast_nonneg d)]
  have c2 := mul_le_mul_of_nonneg_left m nn
  have c3 := mul_le_mul_of_nonneg_left mx.1 nn
  have bound := c1.trans (c2.trans c3)
  refine ⟨z,?_,?_⟩
  · change _ ≤ R * ((k:ℝ) * (d - (k:ℝ)) / (d * (N:ℝ)))
    rwa [← mul_div_assoc,le_div_iff₀ p]
  intro hd pos eq
  change A - B = R * ((k:ℝ)*(d - (k:ℝ))/(d*(N:ℝ))) at eq
  rw [← mul_div_assoc,eq_div_iff p.ne'] at eq
  have e3 := le_antisymm c3 (eq.ge.trans (c1.trans c2))
  have ek := mx.2 (mul_left_cancel₀ pos.ne' e3)
  have tp : 0 < t := by unfold k d at ek;omega
  have e2 := le_antisymm c2 (c3.trans (eq.ge.trans c1))
  have ec := mul_left_cancel₀ pos.ne' e2
  have kill : (∑ i ∈ T, ∑ j ∈ Tᶜ, (r i - r j)) = 0 := by
    rw [cross]
    change (d:ℝ)*u - (t:ℝ)^2 = 0
    nlinarith
  obtain ⟨pr,same⟩ := flat hT tp lt hr hl kill
  have er : R * (t - u) ≤ (N:ℝ)*(A-B) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
    nlinarith only [(c2.trans (c3.trans eq.ge))]
  let highs := fun v : I → ℝ => univ.filter (fun i => v i = univ.inf' univ_nonempty v + R)
  have incl : (univ.powersetCard t : Finset (Finset I)) ⊆ V.image highs := by
    intro U hu
    have sz := (mem_powersetCard.mp hu).2
    obtain ⟨v,hv,e⟩ := (roundRow hn hs up hb width U sz).2 pos pr (by rw [same U sz];exact er)
    exact mem_image.mpr ⟨v,hv,by ext i; simp [highs,← e i]⟩
  have lower := (card_le_card incl).trans card_image_le
  rw [card_powersetCard,card_univ] at lower
  have comb : d.choose t = d.choose k :=
    ek.elim (fun e => by rw [e]) (fun e => Nat.choose_symm_of_eq_add e.symm)
  exact comb ▸ lower


/-- Scores simplify to q(T) minus one of two thresholds, plus epsilon. -/
def row (N k : ℕ) (ε : ℝ) (a : I) (T : Finset I) (i : I) : ℝ :=
  bit T i - (if a ∈ T then 1 else (k:ℝ) / N) + ε

def design (N k : ℕ) (ε : ℝ) (a : I) : Finset (I → ℝ) :=
  (univ.powersetCard k).image (row N k ε a)

variable {ε : ℝ}

theorem rowScore (a : I) (T : Finset I) (hw : w ∈ simplex I) :
    score (row N k ε a T) w =
      (∑ i ∈ T, w i) - (if a ∈ T then 1 else (k:ℝ) / N) + ε := by
  simp only [score,row,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,bit_sum_mul,hw.2,mul_one]

theorem member (a : I) (T : Finset I) (h : T.card = k) :
    row N k ε a T ∈ design N k ε a :=
  mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _,h⟩)

theorem designWidth (N : ℕ) (ε : ℝ) (a : I) (hk : 0 < k) (lt : k < Fintype.card I) :
    Width (design N k ε a) 1 ∧ ∃ v ∈ design N k ε a, ∃ i j, v i - v j = 1 := by
  constructor
  · intro v hv i j
    obtain ⟨T,_,rfl⟩ := mem_image.mp hv
    unfold row bit
    split_ifs <;> norm_num ; linarith
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq (s := (univ : Finset I))
    (show k ≤ _ by simpa using lt.le)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Tᶜ.card by rw [card_compl];omega)
  exact ⟨_,member a T hT,i,j,by simp [row,bit,hi,mem_compl.mp hj]⟩

/-- The continuous witness puts k/(dN) at every coordinate and
    adds 1−k/N to the distinguished coordinate. -/
theorem center (a : I) (hn : 0 < N) (hk : k = min N (Fintype.card I / 2)) (ε : ℝ) :
    ∃ w ∈ simplex I, ∀ v ∈ design N k ε a, score v w = ε - gap (Fintype.card I) N := by
  let d := Fintype.card I
  have nd : 0 < d := Fintype.card_pos_iff.mpr ⟨a⟩
  let c : ℝ := k / ((d:ℝ)*N)
  let b : ℝ := 1 - (k:ℝ)/N
  let w := fun i : I => (if a = i then b else 0) + c
  have bp : 0 ≤ b := sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ)<N)).mpr
    (by exact_mod_cast (show k ≤ N by omega)))
  have mass (T : Finset I) : ∑ i ∈ T, w i = (if a ∈ T then b else 0) + (T.card:ℝ)*c := by
    simp [w,sum_add_distrib]
  have hw : w ∈ simplex I := by
    refine ⟨fun i => add_nonneg (by split <;> simp [bp]) (by unfold c;positivity),?_⟩
    rw [mass,card_univ,ite_eq_left (mem_univ _)]
    change b + (d:ℝ)*c = 1
    unfold b c
    field_simp
    ring
  refine ⟨w,hw,?_⟩
  intro v hv
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hv
  rw [rowScore a T hw,mass,(mem_powersetCard.mp ht).2]
  have g : gap (Fintype.card I) N = (k:ℝ)/N - k*c := by
    unfold gap
    rw [← hk]
    change (k:ℝ)*((d:ℝ)-k)/(d*(N:ℝ)) = _
    unfold c
    field_simp
  rw [g]
  unfold b
  split <;> ring

/-- Every old frequency hits the threshold of some row. -/
theorem covered (a : I) (le : k ≤ Fintype.card I)
    (hw : w ∈ grid I N) (ε : ℝ) :
    ∃ v ∈ design N k ε a, ε ≤ score v w := by
  have simplexW := grid_sub I N hw
  obtain ⟨m,hm,mn,x,hx,eq⟩ := hw
  let S := univ.filter (fun i => i ≠ a ∧ 0 < x i)
  by_cases h : k ≤ S.card
  · obtain ⟨T,ht,sz⟩ := exists_subset_card_eq h
    have out : a ∉ T := fun h => (mem_filter.mp (ht h)).2.1 rfl
    refine ⟨_,member a T sz,?_⟩
    rw [rowScore a T simplexW,ite_eq_right out]
    have low (i) (hi : i ∈ T) : 1 / (N:ℝ) ≤ w i := by
      rw [eq]
      exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast mn)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast (mem_filter.mp (ht hi)).2.2) (by positivity))
    have bound := sum_le_sum low
    rw [sum_const,nsmul_eq_mul,sz,mul_one_div] at bound
    linarith
  have missing : a ∉ S := by simp [S]
  have small : (insert a S).card ≤ k := by rw [card_insert_of_notMem missing]; omega
  obtain ⟨T,ht,_,sz⟩ := exists_subsuperset_card_eq (subset_univ _) small (by simpa using le)
  have mass : ∑ i ∈ T, w i = 1 := by
    apply Eq.trans _ simplexW.2
    apply sum_subset (subset_univ _)
    intro i _ hi
    have e : i ≠ a := fun e => hi (ht (mem_insert.mpr (Or.inl e)))
    have zero : x i = 0 := by
      by_contra z
      exact hi (ht (mem_insert.mpr (Or.inr
        (mem_filter.mpr ⟨mem_univ _,e,Nat.pos_of_ne_zero z⟩))))
    rw [eq,zero,Nat.cast_zero,zero_div]
  refine ⟨_,member a T sz,?_⟩
  rw [rowScore a T simplexW,ite_eq_left (ht (mem_insert_self _ _)),mass]
  simp


/-- One use of each of k letters other than a, then fill with a, gives
    a strict winning word of length N+1. -/
theorem nextWin (a : I) (hk : 0 < k) (le : k ≤ N) (lt : k < Fintype.card I)
    (small : ε < 1 / ((N:ℝ)*(N+1))) :
    ∃ x : I → ℕ, (∑ i, x i) = N+1 ∧ ∀ v ∈ design N k ε a,
      score v (fun i => (x i : ℝ)/(N+1)) < 0 := by
  have hn : 0 < N := by omega
  obtain ⟨U,hu,sz⟩ := exists_subset_card_eq (s := (univ.erase a)) (n := k)
    (by rw [card_erase_of_mem (mem_univ _),card_univ];omega)
  have out : a ∉ U := fun h => (mem_erase.mp (hu h)).1 rfl
  let x := fun i => (if a = i then N+1-k else 0) + bit U i
  have total : ∑ i, x i = N+1 := by
    unfold x
    rw [sum_add_distrib,bit_sum,sz]
    simp; omega
  let q := fun i => (x i:ℝ)/(N+1)
  have freq : q ∈ grid I (N+1) :=
    ⟨N+1,by omega,le_rfl,x,total,fun i => by simp [q]⟩
  have sq := grid_sub I (N+1) freq
  refine ⟨x,total,?_⟩
  intro v hv
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hv
  have st := (mem_powersetCard.mp ht).2
  rw [rowScore _ _ sq]
  by_cases h : a ∈ T
  · rw [ite_eq_left h]
    have bad : ¬ U ⊆ T := fun s => out ((eq_of_subset_of_card_le s (by omega)).symm ▸ h)
    obtain ⟨j,hj,nj⟩ := Finset.not_subset.mp bad
    have val : q j = 1 / ((N:ℝ)+1) := by
      have ja := (mem_erase.mp (hu hj)).1
      simp [q,x,bit,hj,ja.symm]
    have miss : q j ≤ ∑ i ∈ Tᶜ, q i :=
      single_le_sum (f := q) (fun i _ => sq.1 i) (mem_compl.mpr nj)
    have e : 1 / ((N:ℝ)*(N+1)) ≤ 1 / ((N:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)
    linarith [sq.2,sum_add_sum_compl T q]
  rw [ite_eq_right h]
  have low (i) (hi : i ∈ T) : q i ≤ 1 / ((N:ℝ)+1) := by
    have hai : a ≠ i := fun e => h (e.symm ▸ hi)
    by_cases hu : i ∈ U
    · simp [q,x,bit,hai,hu]
    simp [q,x,bit,hai,hu]; positivity
  have bd := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,st,mul_one_div] at bd
  have strict : ε < (k:ℝ)/N - k/((N:ℝ)+1) := by
    calc
      _ < 1 / ((N:ℝ)*(N+1)) := small
      _ ≤ (k:ℝ) / ((N:ℝ)*(N+1)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = _ := by field_simp;ring
  linarith

/-- Explicit sharp design on every dimension at least two. -/
theorem exactDesign (a : I) (hd : 2 ≤ Fintype.card I) (hn : 0 < N)
    (pos : 0 < ε) (small : ε < 1 / ((N:ℝ)*(N+1))) :
    let k := min N (Fintype.card I / 2)
    let V := design N k ε a
    Width V 1 ∧ (∃ v ∈ V, ∃ i j, v i - v j = 1) ∧
    V.card = (Fintype.card I).choose k ∧
    Peak V (simplex I) (gap (Fintype.card I) N - ε) ∧
    Peak V (grid I N) (-ε) ∧
    (∀ w ∈ grid I N, ∃ v ∈ V, 0 < score v w) ∧
    ∃ x : I → ℕ, (∑ i, x i) = N+1 ∧ ∀ v ∈ V,
      score v (fun i => (x i : ℝ)/(N+1)) < 0 := by
  intro k V
  have kp : 0 < k := by unfold k;omega
  have lt : k < Fintype.card I := by unfold k;omega
  obtain ⟨wd,hit⟩ := designWidth N ε a kp lt
  have ne : V.Nonempty := hit.imp fun v h => h.1
  have : Nonempty I := ⟨a⟩
  obtain ⟨⟨A,ha⟩,B,hb⟩ := attained ne hn
  obtain ⟨w,hw,h⟩ := center a hn (show k = min N (Fintype.card I / 2) from rfl) ε
  obtain ⟨v,hv,e⟩ := ha.2 w hw
  rw [h v hv] at e
  obtain ⟨p,hp,test⟩ := hb.1
  obtain ⟨u,hu,d⟩ := covered a lt.le hp ε
  have lo := test u hu
  obtain ⟨_,bd,card⟩ := sharp hn wd ha hb
  have eq : A - B = 1 * gap (Fintype.card I) N := by linarith
  have eqA : A = gap (Fintype.card I) N - ε := by linarith
  have eqB : B = -ε := by linarith
  refine ⟨wd,hit,le_antisymm ?_ (card hd one_pos eq),eqA ▸ ha,eqB ▸ hb,?_,
    nextWin a kp (min_le_left _ _) lt small⟩
  · exact card_image_le.trans_eq (by rw [card_powersetCard,card_univ])
  intro p hp
  obtain ⟨v,hv,e⟩ := covered a lt.le hp ε
  exact ⟨v,hv,pos.trans_le e⟩


/-- The root never beats all rows on any finite word. -/
def Hidden (V : Finset (I → ℝ)) : Prop :=
  ∀ N, ∀ p ∈ grid I N, ∃ v ∈ V, 0 ≤ score v p

/-- Every row has a deletion witness at some finite length. -/
def Essential (V : Finset (I → ℝ)) : Prop :=
  ∀ v ∈ V, ∃ N, ∃ p ∈ grid I N, ∀ u ∈ V, u ≠ v → score u p < 0

omit [DecidableEq I] in
theorem width_attained [Nonempty I] (ne : V.Nonempty) :
    ∃ R, Width V R ∧ ∃ v ∈ V, ∃ i j, v i - v j = R := by
  have h : (V ×ˢ (univ ×ˢ univ : Finset (I × I))).Nonempty :=
    ne.product (univ_nonempty.product univ_nonempty)
  obtain ⟨⟨v,i,j⟩,mem,top⟩ :=
    exists_max_image _ (fun x : (I → ℝ) × I × I => x.1 x.2.1 - x.1 x.2.2) h
  exact ⟨v i - v j,fun u hu r s => top (u,r,s) (by simp [hu]),
    v,(mem_product.mp mem).1,i,j,rfl⟩

/-- Strict feasibility on the simplex implies strict feasibility on a word.
    The quantitative bound supplies the integral approximation. -/
theorem permanent [Nonempty I] :
    Hidden V ↔ ∀ w ∈ simplex I, ∃ v ∈ V, 0 ≤ score v w := by
  refine ⟨?_,fun h N p hp => h p (grid_sub _ _ hp)⟩
  intro h w hw
  obtain ⟨i⟩ := ‹Nonempty I›
  have e : (fun j : I => if i = j then (1:ℝ) else 0) ∈ grid I 1 := by
    refine ⟨1,by decide,le_rfl,fun j => if i = j then 1 else 0,by simp,?_⟩
    intro j
    by_cases g : i = j <;> simp [g]
  obtain ⟨u,hu,_⟩ := h _ _ e
  have ne : V.Nonempty := ⟨u,hu⟩
  obtain ⟨R,width,_⟩ := width_attained ne
  have nn : 0 ≤ R := by simpa using width _ hu i i
  obtain ⟨A,ha⟩ := (attained ne (show 0 < 1 by decide)).1
  obtain ⟨v,hv,b⟩ := ha.2 _ hw
  by_contra! none
  have pa : 0 < A := by linarith [none _ hv]
  let d := Fintype.card I
  have dp : 0 < d := Fintype.card_pos
  obtain ⟨N,g⟩ := exists_nat_gt (R*d / A)
  have hn : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) from lt_of_le_of_lt (by positivity) g)
  obtain ⟨B,hb⟩ := (attained ne hn).2
  obtain ⟨q,hq,low⟩ := hb.1
  obtain ⟨s,hs,ss⟩ := h _ _ hq
  have neg : B ≤ 0 := by linarith [low _ hs]
  let k := min N (d/2)
  have le : (k:ℝ) ≤ d := by exact_mod_cast (show k ≤ d by unfold k;omega)
  have bd := (sharp hn width ha hb).2.1
  change A - B ≤ R*((k:ℝ)*(d-k:ℝ)/(d*N:ℝ)) at bd
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at bd
  have a1 := mul_le_mul_of_nonneg_right (show A ≤ A-B by linarith)
    (show (0:ℝ) ≤ d*N by positivity)
  have a2 : (k:ℝ)*(d-k:ℝ) ≤ d*d := by nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) d]
  have a3 := mul_le_mul_of_nonneg_left a2 nn
  have a4 := mul_lt_mul_of_pos_right ((div_lt_iff₀ pa).mp g)
    (show (0:ℝ) < d by positivity)
  nlinarith only [a1,bd,a3,a4]

section Dependence
variable {J : Type*} [Fintype J] {p : J → I → ℝ}

omit [DecidableEq I] in
theorem blendMass (hp : ∀ i, p i ∈ simplex I) (c : J → ℝ) :
    (∑ x, (∑ i, c i • p i) x) = ∑ i, c i := by
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum,(hp i).2,mul_one]

omit [DecidableEq I] in
theorem mixStrict {i : J} {v : I → ℝ} (strict : ∀ j, j ≠ i → score v (p j) < 0)
    (c : J → ℝ) (nn : ∀ j, 0 ≤ c j) (pos : 0 < ∑ j, c j) (zero : c i = 0) :
    score v (∑ j, c j • p j) < 0 := by
  have e : score v (∑ j, c j • p j) = ∑ j, c j * score v (p j) := by
    simp only [score,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
  rw [e]
  have ex : ∃ j, 0 < c j := by
    by_contra! h
    exact pos.not_ge (sum_nonpos fun j _ => h j)
  obtain ⟨j,hj⟩ := ex
  refine sum_neg' ?_ ⟨j,mem_univ _,mul_neg_of_pos_of_neg hj
    (strict j (fun e => hj.ne' (e ▸ zero)))⟩
  intro k _
  by_cases h : k = i
  · simp [h,zero]
  exact mul_nonpos_of_nonneg_of_nonpos (nn k) (strict k h).le


omit [DecidableEq I] in
/-- Minimal infeasibility on the simplex forces the deletion witnesses to
    be linearly independent. The two sides of a dependence omit disjoint sets. -/
theorem freeWitnesses (hp : ∀ j, p j ∈ simplex I) (v : J → I → ℝ)
    (strict : ∀ i j, j ≠ i → score (v i) (p j) < 0)
    (blocked : ∀ w ∈ simplex I, ∃ i, 0 ≤ score (v i) w) :
    LinearIndependent ℝ p := by
  by_contra bad
  obtain ⟨c,rel,i,ne⟩ := Fintype.not_linearIndependent_iff.mp bad
  let P := fun i => max (c i) 0
  let Q := fun i => max (-c i) 0
  have np (i) : 0 ≤ P i := le_max_right _ _
  have nq (i) : 0 ≤ Q i := le_max_right _ _
  let y := ∑ j, P j • p j
  have eq : y = ∑ j, Q j • p j := by
    unfold y
    rw [← sub_eq_zero,← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl ?_) rel
    intro j _
    rw [← sub_smul,show P j - Q j = c j by
      unfold P Q
      rcases le_total (c j) 0 with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];ring
      rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)];ring]
  have mass : ∑ j, P j = ∑ j, Q j := by
    rw [← blendMass hp,← blendMass hp]
    exact congrArg (fun f : I → ℝ => ∑ i, f i) eq
  have pos : 0 < ∑ j, P j := by
    rcases lt_or_gt_of_ne ne with h|h
    · rw [mass]
      exact (lt_of_lt_of_le (neg_pos.mpr h) (le_max_left _ _)).trans_le
        (single_le_sum (f := Q) (fun j _ => nq j) (mem_univ i))
    exact (lt_of_lt_of_le h (le_max_left _ _)).trans_le
      (single_le_sum (f := P) (fun j _ => np j) (mem_univ i))
  have hy : (fun x => y x / ∑ j, P j) ∈ simplex I := by
    constructor
    · intro x
      apply div_nonneg _ pos.le
      unfold y
      rw [Finset.sum_apply]
      exact sum_nonneg fun j _ => mul_nonneg (np j) ((hp j).1 x)
    rw [← Finset.sum_div,show (∑ i, y i) = ∑ j, P j from blendMass hp P,div_self pos.ne']
  obtain ⟨j,hj⟩ := blocked _ hy
  have neg : score (v j) y < 0 := by
    by_cases e : c j ≤ 0
    · exact mixStrict (strict j) P np pos (max_eq_right e)
    rw [eq]
    exact mixStrict (strict j) Q nq (mass ▸ pos) (max_eq_right (neg_nonpos.mpr (not_le.mp e).le))
  unfold score at hj
  simp_rw [← mul_div_assoc,← Finset.sum_div] at hj
  exact (div_neg_of_neg_of_pos neg pos).not_ge hj
end Dependence

/-- Even if each deletion first becomes detectable at a different budget,
    a minimal permanent premise has at most d rows. -/
theorem permanentBound [Nonempty I] (h : Hidden V) (ess : Essential V) :
    V.card ≤ Fintype.card I := by
  have del (v : V) : ∃ p ∈ simplex I, ∀ u : V, v ≠ u → score u.val p < 0 := by
    obtain ⟨N,p,hp,h⟩ := ess _ v.property
    exact ⟨p,grid_sub _ _ hp,fun u hu => h _ u.property (fun e => hu (Subtype.ext e.symm))⟩
  choose p hp he using del
  have lin := freeWitnesses hp (fun v : V => v.val) (fun i j hj => he j i hj) (by
    intro x hx
    obtain ⟨v,hv,b⟩ := permanent.mp h x hx
    exact ⟨⟨v,hv⟩,b⟩)
  simpa [Module.finrank_pi] using lin.fintype_card_le_finrank

/-- d coordinate thresholds attain the permanent bound. Each deletion is
    witnessed by a one-letter word, hence also at every positive budget. -/
theorem permanentTight (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∃ V : Finset (I → ℝ), V.card = Fintype.card I ∧ Hidden V ∧
      ∀ v ∈ V, ∃ p ∈ grid I 1, ∀ u ∈ V, u ≠ v → score u p < 0 := by
  let d := Fintype.card I
  have nd : 0 < d := Fintype.card_pos
  let f := fun i j : I => (if i = j then (1:ℝ) else 0) - 1/d
  have eval (i : I) (p : I → ℝ) (hp : p ∈ simplex I) : score (f i) p = p i - 1/d := by
    simp [score,f,sub_mul,ite_mul,sum_sub_distrib,← mul_sum,hp.2]
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have h := congrFun e i
    simp [f,Ne.symm ne] at h
  refine ⟨univ.image f,by rw [card_image_of_injective _ inj,card_univ],permanent.mpr ?_,?_⟩
  · intro x hx
    by_contra! no
    have less (j) (_ : j ∈ univ) : x j < 1/d := by
      have b := no _ (mem_image_of_mem f (mem_univ j))
      rw [eval _ _ hx] at b
      linarith
    have l := sum_lt_sum_of_nonempty univ_nonempty less
    rw [hx.2,sum_const,nsmul_eq_mul,card_univ] at l
    exact l.ne (mul_one_div_cancel (by positivity : (d:ℝ) ≠ 0)).symm
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  let p := fun j : I => if i = j then (1:ℝ) else 0
  have e : p ∈ grid I 1 := by
    refine ⟨1,by decide,le_rfl,fun j => if i = j then 1 else 0,by simp,?_⟩
    intro j
    by_cases g : i = j <;> simp [g,p]
  refine ⟨p,e,?_⟩
  intro u hu h
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  rw [eval _ _ (grid_sub _ _ e),show p j = 0 by simp [p,show i ≠ j from fun e => h (e ▸ rfl)]]
  exact sub_neg.mpr (by positivity)


/-- Every permanent implication admits a subpremise of at most d members. -/
theorem permanentSupport [Nonempty I] (h : Hidden V) :
    ∃ U ⊆ V, Hidden U ∧ U.card ≤ Fintype.card I := by
  have ne : (V.powerset.filter Hidden).Nonempty :=
    ⟨V,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨U,hU,low⟩ := exists_min_image _ Finset.card ne
  obtain ⟨sub,hu⟩ := mem_filter.mp hU
  refine ⟨U,mem_powerset.mp sub,hu,permanentBound hu ?_⟩
  intro v hv
  have fail : ¬ Hidden (U.erase v) := by
    intro good
    have le := low (U.erase v) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),good⟩)
    exact (card_erase_lt_of_mem hv).not_ge le
  unfold Hidden at fail
  push Not at fail
  obtain ⟨N,w,hw,g⟩ := fail
  exact ⟨N,w,hw,fun u h ne => g u (mem_erase.mpr ⟨ne,h⟩)⟩

omit [DecidableEq I] in
theorem scaleScore (v p : I → ℝ) (R : ℝ) : score (R • v) p = R * score v p := by
  simp only [score,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

omit [DecidableEq I] in
theorem scalePeak {D : Set (I → ℝ)} (h : Peak V D A) (pos : 0 < R) :
    Peak (V.image (fun v => R • v)) D (R*A) := by
  obtain ⟨⟨p,hp,hit⟩,cover⟩ := h
  constructor
  · refine ⟨p,hp,?_⟩
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [scaleScore,← mul_neg]
    exact mul_le_mul_of_nonneg_left (hit v hv) pos.le
  intro p hp
  obtain ⟨v,hv,e⟩ := cover p hp
  refine ⟨_,mem_image_of_mem _ hv,?_⟩
  rw [scaleScore,← mul_neg]
  exact mul_le_mul_of_nonneg_left e pos.le

/-- Exact attainment for every prescribed positive width, including the
    strict hiding and winning conditions at two consecutive budgets. -/
theorem saturation (I : Type*) [Fintype I] [DecidableEq I] (hd : 2 ≤ Fintype.card I)
    (hn : 0 < N) (hr : 0 < R) :
    ∃ (V : Finset (I → ℝ)) (A B : ℝ),
      Width V R ∧ (∃ v ∈ V, ∃ i j, v i - v j = R) ∧
      V.card = (Fintype.card I).choose (min N (Fintype.card I / 2)) ∧
      Peak V (simplex I) A ∧ Peak V (grid I N) B ∧
      A - B = R * gap (Fintype.card I) N ∧ B < 0 ∧
      ∃ x : I → ℕ, (∑ i, x i) = N+1 ∧ ∀ v ∈ V,
        score v (fun i => (x i : ℝ)/(N+1)) < 0 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨e,pos,small⟩ := exists_between (show (0:ℝ) < 1 / ((N:ℝ)*(N+1)) by positivity)
  let k := min N (Fintype.card I / 2)
  let V := design N k e a
  obtain ⟨wd,⟨v,hv,i,j,eq⟩,sz,ha,hb,_,x,hx,win⟩ := exactDesign a hd hn pos small
  let f := fun v : I → ℝ => R • v
  have inj : Function.Injective f := fun v w h => funext fun i =>
    mul_left_cancel₀ hr.ne' (congrFun h i)
  refine ⟨V.image f,_,_,?_,⟨_,mem_image_of_mem f hv,i,j,?_⟩,?_,
    scalePeak ha hr,scalePeak hb hr,by ring,mul_neg_of_pos_of_neg hr (neg_neg_of_pos pos),
    x,hx,?_⟩
  · intro u hu i j
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    change R*w i - R*w j ≤ R
    rw [← mul_sub]
    exact mul_le_of_le_one_right hr.le (wd w hw i j)
  · change R*v i - R*v j = R
    rw [← mul_sub,eq,mul_one]
  · rw [card_image_of_injective _ inj]
    exact sz
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  rw [show f w = R • w from rfl,scaleScore]
  exact mul_neg_of_pos_of_neg hr (win _ hw)

end Graviterra.MissedWin

namespace Graviterra.PrefixPanel
open Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}

abbrev Word (I : Type*) := (I → ℕ) × ℕ
abbrev Profile (I : Type*) := (I → ℝ) × ℝ

def cost (p : Word I) := (∑ i, p.1 i) + p.2
def offset (L : ℕ) (p : Word I) (i : I) : ℤ := (p.1 i : ℤ) - (L * p.2 : ℕ)
def dist (L : ℕ) (p : Word I) : ℕ := ∑ i, (offset L p i).natAbs
def top (L : ℕ) (p : Word I) : ℝ := max 0 ((dist L p : ℝ) - p.2)

/-- The usual linear scores in coordinates centered at the distinguished
    word. In raw coordinates the last entry is x.2 − L times the sum of x.1. -/
def val (L : ℕ) (x : Profile I) (p : Word I) : ℝ :=
  (∑ i, (offset L p i : ℝ)*x.1 i) + (p.2 : ℝ)*x.2

def Matches (L : ℕ) (E : Finset (Word I)) (X : Finset (Profile I)) : Prop :=
  (∀ p ∈ E, ∀ x ∈ X, val L x p ≤ top L p) ∧
  (∀ p ∈ E, ∃ x ∈ X, val L x p = top L p)

def forced (L : ℕ) (E : Finset (Word I)) : Prop :=
  ∀ X : Finset (Profile I), X.Nonempty → Matches L E X → 0 ∈ X

def middle (L : ℕ) : Word I := (fun _ => L,1)
def wing (L : ℕ) (i : I) (b : Bool) : Word I :=
  (fun j => if i = j then (if b then L+1 else L-1) else L,1)

def catalogue (I : Type*) [Fintype I] : Finset (Profile I) :=
  univ.image fun s : I → Bool => ((fun i => if s i then (1:ℝ) else -1),(-1:ℝ))

omit [DecidableEq I] in
theorem ordinary (x : Profile I) (p : Word I) (L : ℕ) :
    val L x p = (∑ i, (p.1 i:ℝ)*x.1 i) +
      (p.2:ℝ)*(x.2 - L * (∑ i, x.1 i)) := by
  simp only [val,offset,Int.cast_sub,Int.cast_natCast,Nat.cast_mul,Int.cast_mul,sub_mul,sum_sub_distrib,← mul_sum]
  ring

omit [DecidableEq I] in
theorem signed (p : Word I) (L : ℕ) :
    (∀ x ∈ catalogue I, val L x p ≤ (dist L p : ℝ) - p.2) ∧
    ∃ x ∈ catalogue I, val L x p = (dist L p : ℝ) - p.2 := by
  have abs (i) : (((offset L p i).natAbs : ℕ):ℝ) = |(offset L p i : ℝ)| := by
    simp
  constructor
  · intro x hx
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    simp only [val,dist,Nat.cast_sum,mul_neg,mul_one,← sub_eq_add_neg]
    refine sub_le_sub ?_ le_rfl
    exact sum_le_sum fun i _ => by
      rw [abs]
      split
      · simpa using le_abs_self ((offset L p i):ℝ)
      simpa using neg_le_abs ((offset L p i):ℝ)
  let s := fun i => decide (0 ≤ (offset L p i : ℝ))
  refine ⟨_,mem_image_of_mem _ (mem_univ s),?_⟩
  simp only [val,dist,Nat.cast_sum,mul_neg,mul_one,← sub_eq_add_neg]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [abs]
  by_cases h : 0 ≤ (offset L p i : ℝ)
  · simp only [s,decide_eq_true_eq,h,ite_true,mul_one,abs_of_nonneg]
  simp only [s,decide_eq_true_eq,h,ite_false,mul_neg,mul_one,abs_of_neg (not_le.mp h)]

omit [DecidableEq I] in
theorem realizes (E : Finset (Word I)) (L : ℕ) :
    Matches L E (insert 0 (catalogue I)) := by
  constructor
  · intro p _ x hx
    rcases mem_insert.mp hx with rfl|hx
    · simp [val,top]
    exact ((signed p L).1 x hx).trans (le_max_right _ _)
  intro p _
  rcases le_total ((dist L p : ℝ) - p.2) 0 with h|h
  · exact ⟨0,mem_insert_self _ _,by simp [val,top,max_eq_left h]⟩
  obtain ⟨x,hx,e⟩ := (signed p L).2
  exact ⟨x,mem_insert_of_mem hx,e.trans (max_eq_right h).symm⟩

variable {p : Word I} {E : Finset (Word I)}
omit [DecidableEq I] in
theorem tight (budget : 0 < cost p ∧ cost p < 2*(Fintype.card I * L))
    (bound : dist L p ≤ p.2) : p.2 = 1 := by
  have le : Fintype.card I * L * p.2 ≤ cost p := by
    have each (i) (_ : i ∈ univ) : L*p.2 ≤ p.1 i + (offset L p i).natAbs := by
      unfold offset
      omega
    have sum := sum_le_sum each
    rw [sum_const,card_univ,smul_eq_mul,← mul_assoc,sum_add_distrib] at sum
    exact sum.trans (Nat.add_le_add_left bound _)
  have lo : p.2 ≠ 0 := by
    intro z
    have e : dist L p = ∑ i, p.1 i := by simp [dist,offset,z]
    unfold cost at budget
    omega
  by_contra bad
  have h := Nat.mul_le_mul_left (Fintype.card I * L) (show 2 ≤ p.2 by omega)
  omega

omit [Fintype I] in
theorem wing_offset (hl : 3 ≤ L) (i j : I) (b : Bool) :
    offset L (wing L i b) j = if i = j then (if b then 1 else -1) else 0 := by
  unfold wing offset
  by_cases e : i = j <;> cases b <;> simp [e] ; omega

theorem wingTop (hl : 3 ≤ L) (i : I) (b : Bool) : top L (wing L i b) = 0 := by
  have e : dist L (wing L i b) = 1 := by
    unfold dist
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ h => by simp [wing_offset hl,Ne.symm h])]
    cases b <;> simp [wing_offset hl]
  rw [top,e]
  simp [wing]


omit [DecidableEq I] in
theorem zeroFree : (0 : Profile I) ∉ catalogue I := by
  intro h
  obtain ⟨s,_,e⟩ := mem_image.mp h
  have q := congrArg Prod.snd e
  simp at q

omit [DecidableEq I] in
theorem central (f : forced L E) :
    ∃ p ∈ E, dist L p < p.2 := by
  by_contra! bad
  apply zeroFree (I := I)
  apply f _ (univ_nonempty.image _)
  constructor
  · exact fun p _ x hx => ((signed p L).1 x hx).trans (le_max_right _ _)
  intro p hp
  unfold top
  rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast bad _ hp))]
  exact (signed p L).2

omit [DecidableEq I] in
theorem shift (f : forced L E) (y : Profile I) (nz : y ≠ 0)
    (touch : ∀ p ∈ E, dist L p < p.2 → val L y p = 0) :
    ∃ p ∈ E, dist L p ≤ p.2 ∧ 0 < val L y p := by
  obtain ⟨p,hp,_⟩ := central f
  obtain ⟨r,_,high⟩ := exists_max_image E (val L y) ⟨p,hp⟩
  let c := |val L y r| + 1
  have pc : 0 < c := by unfold c; positivity
  let z := c⁻¹ • y
  have e (p) : val L z p = val L y p / c := by
    simp only [val,z,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul,
      mul_add,mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    ring
  by_contra! bad
  have matchZ : Matches L E (insert z (catalogue I)) := by
    constructor
    · intro p hp x hx
      rcases mem_insert.mp hx with rfl|hx
      · rw [e]
        by_cases ht : dist L p ≤ p.2
        · exact (div_nonpos_of_nonpos_of_nonneg (bad p hp ht) pc.le).trans (le_max_left _ _)
        have bound : val L y p ≤ c := by
          unfold c; linarith [high p hp,le_abs_self (val L y r)]
        have gap : (1:ℝ) ≤ (dist L p:ℝ) - p.2 := by
          rw [le_sub_iff_add_le]
          exact_mod_cast (show 1+p.2 ≤ dist L p by omega)
        exact ((div_le_one pc).mpr bound).trans (gap.trans (le_max_right _ _))
      exact ((signed p L).1 x hx).trans (le_max_right _ _)
    intro p hp
    by_cases ht : dist L p < p.2
    · refine ⟨z,mem_insert_self _ _,?_⟩
      rw [e,touch _ hp ht,zero_div,top,max_eq_left (sub_nonpos.mpr (by exact_mod_cast ht.le))]
    obtain ⟨x,hx,h⟩ := (signed p L).2
    exact ⟨x,mem_insert_of_mem hx,h.trans
      (max_eq_right (sub_nonneg.mpr (by exact_mod_cast not_lt.mp ht))).symm⟩
  have mem := f _ (insert_nonempty _ _) matchZ
  have ze : (0:Profile I) = z := (mem_insert.mp mem).resolve_right zeroFree
  exact nz ((smul_eq_zero.mp ze.symm).resolve_left (inv_ne_zero pc.ne'))

omit [DecidableEq I] in
theorem zeroOffset (hd : dist L p = 0) (i : I) : offset L p i = 0 := by
  have le : (offset L p i).natAbs ≤ dist L p :=
    single_le_sum (f := fun j => (offset L p j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

theorem needed (hl : 3 ≤ L) (f : forced L E)
    (budget : ∀ p ∈ E, 0 < cost p ∧ cost p < 2*(Fintype.card I * L)) :
    middle L ∈ E ∧ ∀ i b, wing L i b ∈ E := by
  constructor
  · obtain ⟨p,hp,lt⟩ := central f
    have m := tight (budget p hp) lt.le
    have e : p = middle L := by
      refine Prod.ext (funext fun i => ?_) m
      have z := zeroOffset (show dist L p = 0 by omega) i
      simp [offset,m] at z
      change p.1 i = L
      omega
    exact e ▸ hp
  intro i b
  let y : Profile I := (fun j => if i = j then (if b then 1 else -1) else 0,0)
  have nz : y ≠ 0 := by
    intro e
    have h := congrFun (congrArg Prod.fst e) i
    cases b <;> simp [y] at h
  have ev (q) : val L y q = (offset L q i:ℝ) * (if b then 1 else -1) := by
    simp [val,y,mul_ite]
  obtain ⟨p,hp,le,hi⟩ := shift f y nz (by
    intro q hq lt
    have m := tight (budget q hq) lt.le
    rw [ev,zeroOffset (show dist L q = 0 by omega),Int.cast_zero,zero_mul])
  have m := tight (budget p hp) le
  rw [ev] at hi
  have bound : (offset L p i).natAbs ≤ dist L p :=
    single_le_sum (f := fun j => (offset L p j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have atI : offset L p i = if b then 1 else -1 := by
    cases b <;> simp at hi ⊢ <;> omega
  have rest : ∑ j ∈ univ.erase i, (offset L p j).natAbs = 0 := by
    unfold dist at le
    rw [← add_sum_erase _ _ (mem_univ i),atI] at le
    cases b <;> simp at le <;> omega
  have eq : p = wing L i b := by
    refine Prod.ext (funext fun j => ?_) m
    have e : offset L p j = offset L (wing L i b) j := by
      rw [wing_offset hl]
      by_cases h : i = j
      · subst j; simpa using atI
      have le0 : (offset L p j).natAbs ≤ ∑ l ∈ univ.erase i, (offset L p l).natAbs :=
        single_le_sum (f := fun l => (offset L p l).natAbs) (fun _ _ => Nat.zero_le _)
          (mem_erase.mpr ⟨Ne.symm h,mem_univ j⟩)
      rw [ite_eq_right h]
      omega
    unfold offset at e
    rw [m,show (wing L i b).2 = 1 from rfl] at e
    omega
  exact eq ▸ hp


theorem sufficient (hl : 3 ≤ L) (mid : middle L ∈ E) (all : ∀ i b, wing L i b ∈ E) :
    forced L E := by
  intro X _ h
  obtain ⟨x,hx,e⟩ := h.2 _ mid
  have z : x.2 = 0 := by simpa [val,middle,offset,top,dist] using e
  have bound (i : I) (b : Bool) : (if b then (1:ℝ) else -1)*x.1 i ≤ 0 := by
    have le := h.1 _ (all i b) x hx
    rw [wingTop hl] at le
    simp only [val,z,mul_zero,add_zero] at le
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ h => by
      simp [wing_offset hl,Ne.symm h])] at le
    cases b <;> simpa [wing_offset hl] using le
  have eq : x = 0 := by
    refine Prod.ext (funext fun i => ?_) z
    have u := bound i true
    have v := bound i false
    simp at u v
    exact le_antisymm u v
  exact eq ▸ hx

def required (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) : Finset (Word I) :=
  insert (middle L) (univ.image (fun x : I × Bool => wing L x.1 x.2))

theorem size (I : Type*) [Fintype I] [DecidableEq I] (hl : 3 ≤ L) :
    (required I L).card = 2*Fintype.card I + 1 := by
  let f := fun x : I × Bool => wing L x.1 x.2
  have diff : middle L ∉ univ.image f := by
    intro h
    obtain ⟨⟨i,b⟩,_,e⟩ := mem_image.mp h
    have eq := congrArg (fun p => offset L p i) e
    change offset L (wing L i b) i = offset L (middle L) i at eq
    rw [wing_offset hl] at eq
    cases b <;> simp [offset,middle] at eq
  have inj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    have eq := congrArg (fun p => offset L p i) e
    change offset L (wing L i b) i = offset L (wing L j c) i at eq
    rw [wing_offset hl,wing_offset hl] at eq
    have ij : j = i := by
      by_contra ne
      cases b <;> simp [ne] at eq
    subst j
    cases b <;> cases c <;> simp_all
  change (insert (middle L) (univ.image f)).card = _
  rw [card_insert_of_notMem diff,card_image_of_injective _ inj,card_univ,
    Fintype.card_prod,Fintype.card_bool,mul_comm]

theorem affordable (p : Word I) (h : p ∈ required I L) :
    0 < cost p ∧ cost p ≤ Fintype.card I * L + 2 := by
  rcases mem_insert.mp h with rfl|h
  · simp [middle,cost]
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp h
  have le (j) (_ : j ∈ univ) : (wing L i b).1 j ≤ L + (if i = j then 1 else 0) := by
    by_cases e : i = j <;> cases b <;> simp [e,wing] ; omega
  have bd := sum_le_sum le
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_ite_eq,ite_eq_left (mem_univ i)] at bd
  change 0 < cost (wing L i b) ∧ cost (wing L i b) ≤ _
  unfold cost
  rw [show (wing L i b).2 = 1 from rfl]
  omega

/-- In dimension d=|I|+1 the original catalogue is forced at zero by
    precisely those subpanels containing all 2d−1 required measurements.
    The equivalence holds up to cost 2N−5 with N=|I|L+2. -/
theorem prefixSharp (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (L : ℕ) (hl : 3 ≤ L) :
    let N := Fintype.card I * L + 2
    let P := required I L
    P.card = 2*Fintype.card I + 1 ∧
    (∀ p ∈ P, 0 < cost p ∧ cost p ≤ N) ∧
    forced L P ∧
    ∀ E : Finset (Word I), (∀ p ∈ E, 0 < cost p ∧ cost p ≤ 2*N-5) →
      (forced L E ↔ P ⊆ E) := by
  intro N P
  have enough (E : Finset (Word I)) (h : P ⊆ E) : forced L E :=
    sufficient hl (h (mem_insert_self _ _)) fun i b =>
      h (mem_insert_of_mem (mem_image_of_mem _ (mem_univ (i,b))))
  refine ⟨size I hl,fun p hp => affordable p hp,enough P (Subset.refl _),?_⟩
  intro E budget
  refine ⟨fun f => ?_,enough E⟩
  have dpos := Fintype.card_pos (α := I)
  have npos := Nat.mul_le_mul dpos hl
  obtain ⟨mid,all⟩ := needed hl f (fun p hp => by
    have bd := budget p hp
    unfold N at bd
    omega)
  intro p hp
  rcases mem_insert.mp hp with rfl|h
  · exact mid
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp h
  exact all i b
end Graviterra.PrefixPanel

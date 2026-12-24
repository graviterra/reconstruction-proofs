module
public import TetraStereo.Axis
public import Mathlib.Data.Finset.Max

/-!
# Graviterra · Sharp two-probe score range for simultaneous finite realization
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

@[expose] public section
noncomputable section
namespace Graviterra.Scores.Binary
open Replication.FiniteBudget Finset
open scoped Classical

def radius (N : ℕ) := max N (2*N-3)

def Matches {I : Type} (g : I → Fin 2 → ℝ) (N H : ℕ) : Prop :=
  ∃ (r : Fin 2 → ℕ) (s : I → Fin 2 → ℕ), Box H H r ∧ (∀ i, Box H H (s i)) ∧
    ∀ i, ∀ w : Word (Fin 2) N,
      (0 < total (g i) w.val → score (s i) w.val < score r w.val) ∧
      (total (g i) w.val ≤ 0 → score r w.val < score (s i) w.val)

def Palette (N H : ℕ) := ∀ (I : Type) [Fintype I] (g : I → Fin 2 → ℝ), Matches g N H

variable {N H x y z t : ℕ} {a b : ℝ}

private def grid (N x y : ℕ) : Prop :=
  0 < x+y ∧ x+y ≤ N ∧ (0 < x ∧ 0 < y ∨ x+y = 1)

private def freq (p : ℕ × ℕ) := (p.1:ℝ) / (p.1 + (p.2:ℝ))

private theorem freq_le (hp : 0 < x+y) (hq : 0 < z+t) :
    freq (x,y) ≤ freq (z,t) ↔ x*t ≤ z*y := by
  have h₁ : (0:ℝ) < x+y := by exact_mod_cast hp
  have h₂ : (0:ℝ) < z+t := by exact_mod_cast hq
  simp only [freq, div_le_div_iff₀ h₁ h₂]
  rw [mul_add,mul_add,mul_comm (z:ℝ) x,add_le_add_iff_left]
  exact_mod_cast Iff.rfl

private theorem separate (nb : b ≤ 0)
    (hq : grid N z t)
    (yes : 0 < x*a + y*b) (no : z*a+t*b ≤ 0) : z*y < x*t := by
  by_cases ez : z = 0
  · have px : 0 < x := by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_mul,zero_add] at yes
      exact yes.not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) nb)
    have pt : 0 < t := by have := hq.1; omega
    simpa [ez] using Nat.mul_pos px pt
  have left := mul_pos (show 0 < (z:ℝ) by exact_mod_cast Nat.pos_of_ne_zero ez) yes
  have right := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) x) no
  by_contra! fail
  have le : (x:ℝ)*t ≤ z*y := by exact_mod_cast fail
  linarith [mul_le_mul_of_nonpos_right le nb]

private theorem small (hp : grid N x y) (hq : grid N z t) (sep : z*y < x*t) :
    x+z ≤ radius N ∧ y+t ≤ radius N := by
  obtain ⟨_,p,bp⟩ := hp
  obtain ⟨_,q,bq⟩ := hq
  unfold radius
  have px : 0 < x := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,zero_mul] at sep
    omega
  have pt : 0 < t := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,mul_zero] at sep
    omega
  constructor
  · by_contra! bad
    have e : x = z := by omega
    have f : y = t := by omega
    rw [e,f] at sep
    omega
  · by_contra! bad
    have e : x = z := by omega
    have f : y = t := by omega
    rw [e,f] at sep
    omega

private theorem coefficients (hn : 0 < N) (pa : 0 < a) (nb : b ≤ 0) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A ≤ radius N ∧ B ≤ radius N ∧
      ∀ x y : ℕ, 0 < x+y → x+y ≤ N →
        (0 < x*a + y*b → B*y < A*x) ∧ (x*a + y*b ≤ 0 → A*x < B*y) := by
  let G := ((range (N+1)) ×ˢ (range (N+1))).filter (fun p => grid N p.1 p.2)
  have mem (u v : ℕ) : (u,v) ∈ G ↔ grid N u v := by
    simp only [G,mem_filter,mem_product,mem_range]
    exact ⟨And.right,fun h => ⟨by have := h.2.1; omega,h⟩⟩
  let P := G.filter (fun p => 0 < p.1*a + p.2*b)
  let Q := G.filter (fun p => p.1*a + p.2*b ≤ 0)
  have posP : P.Nonempty :=
    ⟨(1,0), mem_filter.mpr ⟨(mem 1 0).mpr ⟨by decide,hn,Or.inr rfl⟩,by simpa using pa⟩⟩
  have posQ : Q.Nonempty :=
    ⟨(0,1), mem_filter.mpr ⟨(mem 0 1).mpr ⟨by decide,hn,Or.inr rfl⟩,by simpa using nb⟩⟩
  obtain ⟨⟨p,q⟩,hp,hmin⟩ := exists_min_image P freq posP
  obtain ⟨⟨s,t⟩,hs,hmax⟩ := exists_max_image Q freq posQ
  obtain ⟨hp,yes⟩ := mem_filter.mp hp
  obtain ⟨hs,no⟩ := mem_filter.mp hs
  have gp := (mem p q).mp hp
  have gs := (mem s t).mp hs
  have sep := separate nb gs yes no
  have px : 0 < p := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,zero_mul] at sep
    omega
  have pt : 0 < t := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,mul_zero] at sep
    omega
  have cap := small gp gs sep
  refine ⟨q+t,p+s,by omega,by omega,cap.2,cap.1,?_⟩
  intro x y hxy cut
  by_cases ex : x = 0
  · subst x
    have py : 0 < y := by omega
    have bad := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) y) nb
    simp [bad.not_gt, Nat.mul_pos (show 0 < p+s by omega) py]
  by_cases ey : y = 0
  · subst y
    have good := mul_pos (show (0:ℝ) < x by exact_mod_cast Nat.pos_of_ne_zero ex) pa
    simp [good.not_ge, Nat.mul_pos (show 0 < q+t by omega) (Nat.pos_of_ne_zero ex)]
  have gxy : grid N x y := ⟨hxy,cut,Or.inl ⟨by omega,by omega⟩⟩
  constructor
  · intro win
    have lo := (freq_le gp.1 hxy).mp (hmin (x,y) (mem_filter.mpr ⟨(mem x y).mpr gxy,win⟩))
    have hi := separate nb gs win no
    linarith
  intro lose
  have hi := (freq_le hxy gs.1).mp (hmax (x,y) (mem_filter.mpr ⟨(mem x y).mpr gxy,lose⟩))
  have lo := separate nb gxy yes lose
  linarith

private theorem row (hn : 0 < N) (a b : ℝ) :
    ∃ z : Fin 2 → ℕ, Box (2*radius N) (2*radius N) z ∧
      ∀ x y : ℕ, 0 < x+y → x+y ≤ N →
        (0 < x*a+y*b → bid z x y < bid ![radius N,radius N] x y) ∧
        (x*a+y*b ≤ 0 → bid ![radius N,radius N] x y < bid z x y) := by
  let K := radius N
  have k : 0 < K := lt_of_lt_of_le hn (le_max_left _ _)
  rcases lt_or_ge 0 a with pa|na <;> rcases lt_or_ge 0 b with pb|nb
  · refine ⟨![0,0],⟨Nat.zero_le _,Nat.zero_le _⟩,?_⟩
    intro x y pos _
    have pos' : 0 < x*a+y*b := by
      rcases Nat.eq_zero_or_pos x with z|p
      · subst x
        simpa using mul_pos (show (0:ℝ) < y by exact_mod_cast (show 0 < y by omega)) pb
      exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast p) pa)
        (mul_nonneg (Nat.cast_nonneg _) pb.le)
    refine ⟨fun _ => ?_,fun h => (pos'.not_ge h).elim⟩
    simpa [bid,add_mul,K] using Nat.mul_pos pos k
  · obtain ⟨A,B,_,_,ha,hb,gap⟩ := coefficients hn pa nb
    refine ⟨![K-A,K+B],⟨?_,?_⟩,?_⟩
    · change K-A ≤ 2*K; omega
    · change K+B ≤ 2*K; omega
    intro x y pos cut
    have eq : K-A+A = K := Nat.sub_add_cancel ha
    have eq' := congrArg (fun u => x*u) eq
    simp only [bid,Matrix.cons_val_zero,Matrix.cons_val_one]
    constructor
    · intro win; linarith [ (gap x y pos cut).1 win ]
    · intro lose; linarith [ (gap x y pos cut).2 lose ]
  · obtain ⟨A,B,_,_,ha,hb,gap⟩ := coefficients hn pb na
    refine ⟨![K+B,K-A],⟨?_,?_⟩,?_⟩
    · change K+B ≤ 2*K; omega
    · change K-A ≤ 2*K; omega
    intro x y pos cut
    have eq : K-A+A = K := Nat.sub_add_cancel ha
    have eq' := congrArg (fun u => y*u) eq
    have g := gap y x (by omega) (by omega)
    rw [add_comm (y*b)] at g
    simp only [bid,Matrix.cons_val_zero,Matrix.cons_val_one]
    constructor
    · intro win; linarith [g.1 win]
    · intro lose; linarith [g.2 lose]
  refine ⟨![K+1,K+1],⟨?_,?_⟩,?_⟩
  · change K+1 ≤ 2*K; omega
  · change K+1 ≤ 2*K; omega
  intro x y pos _
  have bad : x*a+y*b ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) na)
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) nb)
  refine ⟨fun good => (bad.not_gt good).elim,fun _ => ?_⟩
  simp only [bid,Matrix.cons_val_zero,Matrix.cons_val_one]
  linarith

/-- A common root with two equal entries realizes all the signed tests at
once. All comparisons are strict, including those originally tied. -/
theorem shared_root {I : Type} (g : I → Fin 2 → ℝ) (N : ℕ) :
    ∃ s : I → Fin 2 → ℕ, (∀ i, Box (2*radius N) (2*radius N) (s i)) ∧
      ∀ i, ∀ w : Word (Fin 2) N,
        (0 < total (g i) w.val → score (s i) w.val < score ![radius N,radius N] w.val) ∧
        (total (g i) w.val ≤ 0 → score ![radius N,radius N] w.val < score (s i) w.val) := by
  by_cases hn : 0 < N
  · choose s cap h using (fun i => row hn (g i 0) (g i 1))
    refine ⟨s,cap,fun i w => ?_⟩
    have bounds := w.property
    rw [cost,Fin.sum_univ_two] at bounds
    simpa only [total,score,bid,Fin.sum_univ_two] using h i _ _ bounds.1 bounds.2
  refine ⟨fun _ _ => 0,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩,fun _ w => ?_⟩
  exact (hn (lt_of_lt_of_le w.property.1 w.property.2)).elim

private theorem affordable (h : 2*radius N ≤ H) : Palette N H := by
  intro I _ g
  obtain ⟨s,bounds,matchAll⟩ := shared_root g N
  refine ⟨_,s,⟨?_,?_⟩,fun i => ⟨(bounds i).1.trans h,(bounds i).2.trans h⟩,matchAll⟩
  · change radius N ≤ H; omega
  · change radius N ≤ H; omega

/-- The two opposite signed rows separate the consecutive slopes m and m+1. -/
def blade (m : ℕ) : Fin 2 → Fin 2 → ℝ :=
  ![![2*(m:ℝ)+1,-2],![-(2*(m:ℝ)+1),2]]

private theorem floor_limit {m : ℕ} (hm : m+1 ≤ N) (matchPair : Matches (blade m) N H) :
    2*(m+1) ≤ H ∧ (m+2 ≤ N → 2*(2*m+1) ≤ H) := by
  obtain ⟨r,s,_,cap,tests⟩ := matchPair
  let t : Word (Fin 2) N := ⟨![1,m],by simp only [cost,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]; omega⟩
  let p : Word (Fin 2) N := ⟨![0,1],by simp only [cost,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]; omega⟩
  have a := (tests 0 t).1 (by simp [t,total,blade,Fin.sum_univ_two]; linarith)
  have b := (tests 1 t).2 (by simp [t,total,blade,Fin.sum_univ_two]; linarith)
  have c := (tests 0 p).2 (by simp [p,total,blade,Fin.sum_univ_two])
  have d := (tests 1 p).1 (by simp [p,total,blade,Fin.sum_univ_two])
  simp [score,Fin.sum_univ_two,t,p] at a b c d
  have bound := (cap 1).1
  constructor
  · have e := Nat.mul_le_mul_left m c
    have f := Nat.mul_le_mul_left m d
    rw [Nat.mul_succ] at e f
    omega
  intro room
  let q : Word (Fin 2) N := ⟨![1,m+1],by simp only [cost,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]; omega⟩
  have u := (tests 0 q).2 (by simp [q,total,blade,Fin.sum_univ_two]; linarith)
  have v := (tests 1 q).1 (by simp [q,total,blade,Fin.sum_univ_two]; linarith)
  simp [score,Fin.sum_univ_two,q,add_mul] at u v
  have g : r 1 + 2 ≤ s 0 1 := by omega
  have h : s 1 1 + 2 ≤ r 1 := by omega
  have e := Nat.mul_le_mul_left m g
  have f := Nat.mul_le_mul_left m h
  rw [mul_add] at e f
  omega

/-- The size obstruction already occurs with two rivals and without ties
on any tested word. -/
theorem sharp_palette (N : ℕ) :
    ∃ g : Fin 2 → Fin 2 → ℝ,
      (∀ i, ∀ w : Word (Fin 2) N, total (g i) w.val ≠ 0) ∧
      ∀ H, Matches g N H ↔ 2*radius N ≤ H := by
  let m := if N ≤ 2 then N-1 else N-2
  have large : N ≤ 2*m+2 := by unfold m; split <;> omega
  refine ⟨blade m,?_,fun H => ⟨fun test => ?_,fun h => affordable h _ _⟩⟩
  · intro i w
    let x := w.val 0
    let y := w.val 1
    have e : 0 < x+y ∧ x+y ≤ N := by
      simpa only [cost,Fin.sum_univ_two] using w.property
    have distinct : x * (2*m+1) ≠ y * 2 := by
      rintro h
      rcases Nat.eq_zero_or_pos x with z|p
      · rw [z,zero_mul] at h; omega
      by_cases one : x = 1
      · rw [one,one_mul] at h; omega
      have := Nat.mul_le_mul_right (2*m+1) (show 2 ≤ x by omega)
      omega
    have dne : (x:ℝ)*(2*m+1) ≠ y*2 := by exact_mod_cast distinct
    unfold x y at dne
    fin_cases i <;> simp [blade,total,Fin.sum_univ_two] <;> intro h <;> apply dne <;> linarith
  by_cases hn : N = 0
  · simp [hn,radius]
  obtain ⟨small,full⟩ := floor_limit (m := m) (by unfold m; split <;> omega) test
  unfold radius
  by_cases e : N ≤ 2
  · have : m = N-1 := by simp [m,e]
    omega
  have me : m = N-2 := by simp [m,e]
  have := full (by omega)
  omega

theorem palette_iff : Palette N H ↔ 2*max N (2*N-3) ≤ H := by
  obtain ⟨g,_,sharp⟩ := sharp_palette N
  exact ⟨fun all => (sharp H).mp (all _ g),affordable⟩

end Graviterra.Scores.Binary

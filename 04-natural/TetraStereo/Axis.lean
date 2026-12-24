module
public import TetraStereo.Natural
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Graviterra · Primitive first wins and the exact stabilization budget
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

@[expose] public section
noncomputable section
namespace Graviterra.Scores.Binary
open Replication.FiniteBudget
open scoped Classical

def bid (r : Fin 2 → ℕ) (x y : ℕ) := x * r 0 + y * r 1

def Wins {I : Type} (r : Fin 2 → ℕ) (s : I → Fin 2 → ℕ) (x y : ℕ) :=
  0 < x + y ∧ ∀ i, bid (s i) x y < bid r x y

def First {I : Type} (r : Fin 2 → ℕ) (s : I → Fin 2 → ℕ) (x y : ℕ) :=
  Wins r s x y ∧ ∀ u v, Wins r s u v → x+y ≤ u+v

def Box (U V : ℕ) (r : Fin 2 → ℕ) := r 0 ≤ U ∧ r 1 ≤ V

def Stable (U V N : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (s : I → Fin 2 → ℕ), (∀ i, Box U V (s i)) →
    ∀ m ≥ N, ∀ (i : I) (A : Finset I),
      (∀ x : Word (Fin 2) m, ∃ j ∈ A, score (s i) x.val ≤ score (s j) x.val) ↔
      ∀ x : Fin 2 → ℕ, 0 < cost x → ∃ j ∈ A, score (s i) x ≤ score (s j) x

variable {I : Type} {r : Fin 2 → ℕ} {s : I → Fin 2 → ℕ}
  {x y U V N a b c d : ℕ}

private theorem chooseFirst (h : Wins r s x y) :
    ∃ u v, First r s u v := by
  let P := fun n => ∃ u v, Wins r s u v ∧ n = u+v
  have ne : ∃ n, P n := ⟨x+y,x,y,h,rfl⟩
  obtain ⟨u,v,w,e⟩ := Nat.find_spec ne
  exact ⟨u,v,w,fun m n hmn => e ▸ Nat.find_min' ne (show P (m+n) from ⟨m,n,hmn,rfl⟩)⟩

theorem primitive (h : First r s x y) : Nat.Coprime x y := by
  let k := x.gcd y
  obtain ⟨u,hu⟩ : k ∣ x := Nat.gcd_dvd_left x y
  obtain ⟨v,hv⟩ : k ∣ y := Nat.gcd_dvd_right x y
  have pos : 0 < x+y := h.1.1
  have e : x+y = k*(u+v) := by rw [mul_add,← hu,← hv]
  have uv : 0 < u+v := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le,mul_zero] at e
    omega
  have win : Wins r s u v := by
    refine ⟨uv,fun i => ?_⟩
    have scaled (z : Fin 2 → ℕ) : bid z x y = k * bid z u v := by
      unfold bid
      rw [hu,hv]
      ring
    have lt := h.1.2 i
    rw [scaled,scaled] at lt
    exact lt_of_mul_lt_mul_left lt (Nat.zero_le _)
  have le : k*(u+v) ≤ 1*(u+v) := by rw [← e,one_mul]; exact h.2 _ _ win
  have kp : 0 < k := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,zero_mul] at e
    omega
  exact le_antisymm (Nat.le_of_mul_le_mul_right le uv) kp

private theorem parents {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : Nat.Coprime x y) :
    ∃ a b c d : ℕ, x = b+d ∧ y = a+c ∧ a*d = b*c + 1 := by
  rcases lt_trichotomy x y with l|e|g
  · obtain ⟨a,b,c,d,ex,ey,det⟩ :=
      parents hx (Nat.sub_pos_of_lt l) ((Nat.coprime_sub_self_right l.le).2 h)
    refine ⟨a+b,b,c+d,d,ex,by omega,?_⟩
    rw [add_mul,det]
    ring
  · subst y
    have : x = 1 := by simpa [Nat.Coprime] using h
    exact ⟨1,0,0,1,this,this,rfl⟩
  · obtain ⟨a,b,c,d,ex,ey,det⟩ :=
      parents (Nat.sub_pos_of_lt g) hy ((Nat.coprime_sub_self_left g.le).2 h)
    refine ⟨a,b+a,c,d+c,by omega,ey,?_⟩
    rw [mul_add,det]
    ring
termination_by x+y
decreasing_by all_goals omega

private theorem axes (e : a*d = b*c+1) : 0 < a ∧ 0 < d := by
  have : 0 < a*d := by omega
  constructor
  · by_contra! h; rw [Nat.eq_zero_of_le_zero h,zero_mul] at this; omega
  · by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at this; omega

private theorem side {z : Fin 2 → ℕ} (det : a*d = b*c+1)
    (loss : bid r b a ≤ bid z b a)
    (win : bid z (b+d) (a+c) < bid r (b+d) (a+c)) :
    z 0 + a ≤ r 0 ∧ r 1 + b ≤ z 1 ∧
      ∀ u v, bid z u v < bid r u v → b*v < a*u := by
  let g : ℤ := r 0 - (z 0 : ℤ)
  let h : ℤ := r 1 - (z 1 : ℤ)
  have pos : 0 < (a : ℤ) := by exact_mod_cast (axes det).1
  have delta : (a : ℤ)*d - b*c = 1 := by exact sub_eq_of_eq_add (by simpa [add_comm] using (show (a:ℤ)*d = b*c + 1 by exact_mod_cast det))
  have below : b*g + a*h ≤ 0 := by
    have : (bid r b a : ℤ) ≤ bid z b a := by exact_mod_cast loss
    simp only [bid,Nat.cast_add,Nat.cast_mul] at this
    unfold g h
    linarith
  have above : 1 ≤ ((b:ℤ)+d)*g + ((a:ℤ)+c)*h := by
    have : (bid z (b+d) (a+c) : ℤ) < bid r (b+d) (a+c) := by exact_mod_cast win
    simp only [bid,Nat.cast_add,Nat.cast_mul] at this
    unfold g h
    linarith
  have eg : (a:ℤ) ≤ g := by
    have f := mul_le_mul_of_nonneg_left above pos.le
    have k := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (a:ℤ)+c by positivity) below
    linarith [congrArg (fun t : ℤ => t*g) delta]
  have eh : h ≤ -(b:ℤ) := by
    have f := mul_le_mul_of_nonneg_left above (Int.natCast_nonneg b)
    have k := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (b:ℤ)+d by positivity) below
    linarith [congrArg (fun t : ℤ => t*h) delta]
  unfold g at eg
  unfold h at eh
  refine ⟨by omega,by omega,?_⟩
  intro u v better
  have good : 0 < u*g + v*h := by
    have : (bid z u v : ℤ) < bid r u v := by exact_mod_cast better
    simp only [bid,Nat.cast_add,Nat.cast_mul] at this
    unfold g h
    linarith
  have r1 := mul_pos pos good
  have r2 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg v) below
  have gp : 0 < g := pos.trans_le eg
  by_contra! bad
  have neg : (a:ℤ)*u ≤ b*v := by exact_mod_cast bad
  linarith [mul_le_mul_of_nonneg_right neg gp.le]

private theorem press {u v : ℕ} (det : a*d = b*c+1)
    (hp : b*v < a*u) (hq : c*u < d*v) : b+d ≤ u ∧ a+c ≤ v := by
  have h : (a:ℤ)*d - b*c = 1 := by exact sub_eq_of_eq_add (by simpa [add_comm] using (show (a:ℤ)*d = b*c + 1 by exact_mod_cast det))
  have lp : (b:ℤ)*v+1 ≤ a*u := by exact_mod_cast hp
  have lq : (c:ℤ)*u+1 ≤ d*v := by exact_mod_cast hq
  constructor
  · suffices (b:ℤ)+d ≤ u by exact_mod_cast this
    linarith [mul_le_mul_of_nonneg_left lp (Int.natCast_nonneg d),
      mul_le_mul_of_nonneg_left lq (Int.natCast_nonneg b),
      congrArg (fun t : ℤ => t*u) h]
  · suffices (a:ℤ)+c ≤ v by exact_mod_cast this
    linarith [mul_le_mul_of_nonneg_left lp (Int.natCast_nonneg c),
      mul_le_mul_of_nonneg_left lq (Int.natCast_nonneg a),
      congrArg (fun t : ℤ => t*v) h]

private theorem swap (z : Fin 2 → ℕ) (u v : ℕ) : bid ![z 1,z 0] u v = bid z v u := by
  simp [bid,add_comm]

/-- Two rivals suffice to certify the least mixed win. The score separations
record the two parents of the winning counts in a unimodular cone. -/
theorem certificate (h : First r s x y) (hx : 0 < x) (hy : 0 < y) :
    ∃ (a b c d : ℕ) (i j : I), x = b+d ∧ y = a+c ∧ a*d = b*c+1 ∧ i ≠ j ∧
      s i 0 + a ≤ r 0 ∧ r 1 + b ≤ s i 1 ∧ s j 1 + d ≤ r 1 ∧ r 0 + c ≤ s j 0 ∧
      ∀ u v, bid (s i) u v < bid r u v → bid (s j) u v < bid r u v → x ≤ u ∧ y ≤ v := by
  obtain ⟨a,b,c,d,ex,ey,det⟩ := parents hx hy (primitive h)
  obtain ⟨pa,pd⟩ := axes det
  subst x y
  have miss (u v : ℕ) (pos : 0 < u+v) (lt : u+v < b+d+(a+c)) :
      ∃ i, bid r u v ≤ bid (s i) u v := by
    by_contra! none
    exact lt.not_ge (h.2 u v ⟨pos,none⟩)
  obtain ⟨i,hi⟩ := miss b a (by omega) (by omega)
  obtain ⟨j,hj⟩ := miss d c (by omega) (by omega)
  obtain ⟨li,ui,wi⟩ := side det hi (h.1.2 i)
  have rev : d*a = c*b+1 := by rw [mul_comm,det,mul_comm b]
  have aux := side (r := ![r 1,r 0]) (z := ![s j 1,s j 0]) rev
    (by simpa only [swap] using hj)
    (by simpa only [swap,add_comm c a,add_comm d b] using h.1.2 j)
  obtain ⟨lj,uj,wj⟩ := aux
  change s j 1 + d ≤ r 1 at lj
  change r 0 + c ≤ s j 0 at uj
  have ne : i ≠ j := by rintro rfl; omega
  refine ⟨a,b,c,d,i,j,rfl,rfl,det,ne,li,ui,lj,uj,?_⟩
  intro u v winsI winsJ
  apply press det (wi u v winsI)
  exact wj v u (by simpa only [swap] using winsJ)

theorem mixed_bounds (h : First r s x y) (hx : 0 < x) (hy : 0 < y)
    (cap : ∀ i, Box U V (s i)) : x ≤ V ∧ y ≤ U := by
  obtain ⟨a,b,c,d,i,j,ex,ey,_,_,li,u,lj,v,_⟩ := certificate h hx hy
  obtain ⟨_,xi⟩ := cap i
  obtain ⟨yj,_⟩ := cap j
  omega

theorem least_counts (h : First r s x y) (hx : 0 < x) (hy : 0 < y)
    {u v : ℕ} (w : Wins r s u v) : x ≤ u ∧ y ≤ v := by
  obtain ⟨_,_,_,_,i,j,_,_,_,_,_,_,_,_,f⟩ := certificate h hx hy
  exact f _ _ (w.2 i) (w.2 j)

private theorem axial (h : First r s x y) (hxy : x = 0 ∨ y = 0) : x + y = 1 := by
  have g := primitive h
  rcases hxy with e|e
  · subst x; simpa [Nat.Coprime] using g
  · subst y; simpa [Nat.Coprime] using g

/-- At the far corner the two obstructing rivals must occupy the two
opposite axial corners of the score rectangle. -/
theorem forced_corners (h : First r s V U) (hU : 0 < U) (hV : 0 < V)
    (cap : ∀ i, Box U V (s i)) :
    V.Coprime U ∧ V * r 0 + U * r 1 = U * V + 1 ∧
      ∃ i j : I, i ≠ j ∧ s i = ![0,V] ∧ s j = ![U,0] := by
  obtain ⟨a,b,c,d,i,j,ev,eu,det,ne,li,ui,lj,uj,_⟩ := certificate h hV hU
  obtain ⟨_,xi⟩ := cap i
  obtain ⟨yj,_⟩ := cap j
  refine ⟨primitive h,?_,i,j,ne,?_,?_⟩
  · have e₀ : r 0 = a := by omega
    have e₁ : r 1 = d := by omega
    rw [e₀,e₁,ev,eu]
    linarith
  · funext z
    fin_cases z
    · change s i 0 = 0; omega
    · change s i 1 = V; omega
  · funext z
    fin_cases z
    · change s j 0 = U; omega
    · change s j 1 = 0; omega

/-- The two axial rivals realize every primitive mixed count pair in
the transposed score box. -/
theorem axial_model (hx : 0 < x) (hy : 0 < y) (cop : x.Coprime y) :
    ∃ r : Fin 2 → ℕ, Box y x r ∧
      First r ![![0,x],![y,0]] x y ∧ x * r 0 + y * r 1 = x*y+1 := by
  obtain ⟨a,b,c,d,ex,ey,det⟩ := parents hx hy cop
  subst x y
  have e : (b+d)*a + (a+c)*d = (b+d)*(a+c)+1 := by linarith
  refine ⟨![a,d],⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩,⟨⟨by omega,?_⟩,?_⟩,e⟩
  · intro i
    fin_cases i <;> simp [bid] <;> linarith
  · intro u v hw
    have one := hw.2 0
    have two := hw.2 1
    simp only [bid,Matrix.cons_val_zero,Matrix.cons_val_one] at one two
    have hp : b*v < a*u := by linarith
    have hq : c*u < d*v := by linarith
    exact Nat.add_le_add (press det hp hq).1 (press det hp hq).2

theorem spectrum (hx : 0 < x) (hy : 0 < y) :
    (∃ (r : Fin 2 → ℕ) (s : Fin 2 → Fin 2 → ℕ),
        Box U V r ∧ (∀ i, Box U V (s i)) ∧ First r s x y) ↔
    x.Coprime y ∧ x ≤ V ∧ y ≤ U := by
  constructor
  · rintro ⟨r,s,_,cap,first⟩
    exact ⟨primitive first,mixed_bounds first hx hy cap⟩
  rintro ⟨cop,xv,yu⟩
  obtain ⟨r,hr,f,_⟩ := axial_model hx hy cop
  refine ⟨r,_,⟨hr.1.trans yu,hr.2.trans xv⟩,?_,f⟩
  intro i
  fin_cases i
  · exact ⟨Nat.zero_le _,xv⟩
  · exact ⟨yu,Nat.zero_le _⟩

private theorem word_score (s w : Fin 2 → ℕ) : score s w = bid s (w 0) (w 1) := by
  simp [score,bid,Fin.sum_univ_two]

private theorem word_cost (w : Fin 2 → ℕ) : cost w = w 0 + w 1 := by
  simp [cost,Fin.sum_univ_two]

private theorem detect {S : I → Fin 2 → ℕ} (i : I) (A : Finset I) (m : ℕ) :
    (∀ w : Word (Fin 2) m, ∃ j ∈ A, score (S i) w.val ≤ score (S j) w.val) ↔
    ¬∃ x y, Wins (S i) (fun j : A => S j) x y ∧ x + y ≤ m := by
  constructor
  · rintro block ⟨x,y,win,budget⟩
    obtain ⟨j,hj,le⟩ := block ⟨![x,y],by
      rw [word_cost]; exact ⟨win.1,budget⟩⟩
    rw [word_score,word_score] at le
    exact (win.2 ⟨j,hj⟩).not_ge le
  intro no w
  by_contra! counter
  apply no
  have h := w.property
  rw [word_cost] at h
  refine ⟨_,_,⟨h.1,fun j => ?_⟩,h.2⟩
  simpa only [word_score] using counter j j.property

private theorem budget_forced (stable : Stable U V N) (r : Fin 2 → ℕ)
    (s : I → Fin 2 → ℕ) [Fintype I] (box : Box U V r) (caps : ∀ i, Box U V (s i))
    (h : First r s x y) : x+y ≤ N := by
  let S : Option I → Fin 2 → ℕ := fun i => Option.elim i r s
  let A := Finset.univ.image (@some I)
  have cap : ∀ i, Box U V (S i) := by
    rintro (_|i)
    · exact box
    · exact caps i
  by_contra! lt
  have blocked : ∀ w : Word (Fin 2) N, ∃ j ∈ A, score (S none) w.val ≤ score (S j) w.val := by
    rw [detect]
    rintro ⟨u,v,win,le⟩
    have : Wins r s u v := ⟨win.1,fun i => win.2 ⟨some i,Finset.mem_image_of_mem _
      (Finset.mem_univ i)⟩⟩
    exact lt.not_ge ((h.2 u v this).trans le)
  have all := (stable (Option I) S cap N le_rfl none A).mp blocked
  obtain ⟨j,mem,le⟩ := all ![x,y] (by rw [word_cost]; exact h.1.1)
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp mem
  rw [word_score,word_score] at le
  exact (h.1.2 k).not_ge le

/-- A single cutoff works for every finite table, every candidate and
every set of rivals precisely when it covers all primitive mixed counts
in the transposed score rectangle, and the cost-one words. -/
theorem stable_iff :
    Stable U V N ↔
    1 ≤ N ∧ ∀ x y : ℕ, 0 < x → 0 < y → x ≤ V → y ≤ U → x.Coprime y → x+y ≤ N := by
  constructor
  · intro stable
    constructor
    · have h : First (fun _ => 0) (fun _ : Fin 0 => fun _ => 0) 1 0 :=
        ⟨⟨by decide,fun i => Fin.elim0 i⟩,fun _ _ win => win.1⟩
      exact budget_forced stable _ _ ⟨Nat.zero_le _,Nat.zero_le _⟩ (fun i => Fin.elim0 i) h
    intro x y hx hy xv yu cop
    obtain ⟨r,s,box,caps,h⟩ := (spectrum hx hy).mpr ⟨cop,xv,yu⟩
    exact budget_forced stable r s box caps h
  rintro ⟨one,bound⟩ J _ S cap m nm i A
  refine ⟨fun block w pos => ?_,fun block v => block v.val v.property.1⟩
  by_contra! fail
  have win : Wins (S i) (fun j : A => S j) (w 0) (w 1) := by
    rw [word_cost] at pos
    exact ⟨pos,fun j => by simpa only [word_score] using fail j j.property⟩
  obtain ⟨u,v,f⟩ := chooseFirst win
  apply (detect i A m).mp block
  refine ⟨u,v,f.1,le_trans ?_ nm⟩
  by_cases e : u = 0 ∨ v = 0
  · rw [axial f e]; exact one
  have pu : 0 < u := by omega
  have pv : 0 < v := by omega
  obtain ⟨xv,yu⟩ := mixed_bounds f pu pv (fun j => cap j)
  exact bound u v pu pv xv yu (primitive f)

/-- For equal height limits H ≥ 2 the decisive cost is exactly 2H−1. -/
theorem square {H : ℕ} (h : 2 ≤ H) : Stable H H N ↔ 2*H-1 ≤ N := by
  rw [stable_iff]
  constructor
  · rintro ⟨_,cut⟩
    have cop : H.Coprime (H-1) := (Nat.coprime_self_sub_right (by omega)).2 (by simp)
    have := cut H (H-1) (by omega) (by omega) le_rfl (by omega) cop
    omega
  intro n
  refine ⟨by omega,fun x y _ _ xv yu cop => ?_⟩
  by_contra! bad
  have ex : x = H := by omega
  have ey : y = H := by omega
  rw [ex,ey] at cop
  have : H = 1 := by simpa [Nat.Coprime] using cop
  omega

theorem coprime_box (hu : 0 < U) (hv : 0 < V) (cop : U.Coprime V) :
    Stable U V N ↔ U+V ≤ N := by
  rw [stable_iff]
  constructor
  · rintro ⟨_,cut⟩
    simpa [Nat.add_comm] using cut V U hv hu le_rfl le_rfl cop.symm
  intro n
  exact ⟨by omega,fun x y _ _ _ _ _ => by omega⟩


/-- The binary stabilization bound turns the permanent convex certificate into
a test using only bounded words. The rival subset is nonempty. -/
theorem finite_domination {H : ℕ} (hH : 2 ≤ H) (hN : 2*H-1 ≤ N)
    [Fintype I] (S : I → Fin 2 → ℕ) (cap : ∀ i, Box H H (S i))
    (i : I) (A : Finset I) (ha : A.Nonempty) :
    (∀ w : Word (Fin 2) N, ∃ j ∈ A, score (S i) w.val ≤ score (S j) w.val) ↔
    ∃ t : A → ℝ, (∀ j, 0 ≤ t j) ∧ ∑ j, t j = 1 ∧
      ∀ k, (S i k : ℝ) ≤ ∑ j, t j * S j k := by
  have : Nonempty A := by
    obtain ⟨j,hj⟩ := ha
    exact ⟨⟨j,hj⟩⟩
  let f := fun (i : I) (k : Fin 2) => (S i k : ℝ)
  rw [((square hH).mpr hN) I S cap N le_rfl i A]
  rw [← domination (f i) (fun j : A => f j)]
  have eq (k : I) (w : Fin 2 → ℕ) : total (f k) w = (score (S k) w : ℝ) := by
    simp [total,score,f]
  simp only [eq,Nat.cast_le]
  constructor
  · intro h w p
    obtain ⟨j,hj,le⟩ := h w p
    exact ⟨⟨j,hj⟩,le⟩
  intro h w p
  obtain ⟨j,le⟩ := h w p
  exact ⟨j,j.property,le⟩

end Graviterra.Scores.Binary

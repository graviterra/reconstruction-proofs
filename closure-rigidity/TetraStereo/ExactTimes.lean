module
public import Mathlib.Algebra.GCDMonoid.Finset
public import TetraStereo.Sections
public import TetraStereo.StrictOrders

@[expose] public section
/-!
# Graviterra · Prescribed first wins on arbitrary rival sets

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

An irredundant cover of the rivals by the target's lower sections is
converted into a table preserving every individual probe order. Through any finite horizon,
one may prescribe the unique winning frequency vector on that support.
Primitive count vectors give sharp first wins.
-/
noncomputable section
namespace Graviterra.Rigidity
open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Resolution
open Graviterra.DelaySpectrum
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D]
variable {s u : V → D → ℕ} {i a : V} {A : Set V}

/-- Give a strict comparison in the coarse table priority over every
old numerical gap on all words through the chosen budget. -/
private theorem polish (N : ℕ)
    (h : ∀ d a b, s a d ≤ s b d → u a d ≤ u b d) :
    ∃ t : V → D → ℕ, SameOrders s t ∧
      ∀ w : D → ℕ, cost w ≤ N → ∀ a b, score (u a) w < score (u b) w →
        score (t a) w < score (t b) w := by
  let R := univ.sup fun j => univ.sup (s j)
  let M := N * R + 1
  let t (a : V) (d : D) := u a d * M + s a d
  have le (d : D) (a b : V) (hs : s a d ≤ s b d) : u a d * M ≤ u b d * M :=
    Nat.mul_le_mul_right _ (h d a b hs)
  refine ⟨t,?_,?_⟩
  · intro d a b
    constructor
    · intro e
      exact Nat.add_le_add (le d a b e) e
    · intro e
      by_contra! bad
      exact (Nat.add_lt_add_of_le_of_lt (le d b a bad.le) bad).not_ge e
  intro w hw a b lt
  have eq (c : V) : score (t c) w = score (u c) w * M + score (s c) w := by
    simp only [score, t, mul_add, ← mul_assoc, sum_add_distrib, sum_mul]
  have bd : score (s a) w < M := by
    apply Nat.lt_succ_of_le
    apply le_trans _ (Nat.mul_le_mul_right _ hw)
    unfold score cost
    rw [sum_mul]
    exact sum_le_sum fun d _ => Nat.mul_le_mul_left _
      ((le_sup (f := s a) (mem_univ d)).trans
        (le_sup (f := fun j => univ.sup (s j)) (mem_univ a)))
  have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at hh
  rw [eq,eq]
  omega

omit [Fintype V] in
private theorem heavy_out {N L : ℕ} (self : ∀ d, u i d = L)
    (w : D → ℕ) (costw : cost w ≤ N) (d : D) (used : w d ≠ 0)
    (heavy : N * L < u a d) :
    score (u i) w < score (u a) w := by
  have eq : score (u i) w = cost w * L := by simp only [score, self, cost, sum_mul]
  rw [eq]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ costw)
    (lt_of_lt_of_le heavy (large_column d w used (u a)))


private theorem penalty {v : D → ℕ} {w : D → ℕ} {B G : ℕ}
    (cap : ∀ d, w d ≠ 0 → v d ≤ B) (d : D) (gap : v d + G ≤ B) :
    score v w + w d * G ≤ cost w * B := by
  have first := Nat.mul_le_mul_left (w d) gap
  rw [Nat.mul_add] at first
  have rest : (∑ e ∈ univ.erase d, w e * v e) ≤ (∑ e ∈ univ.erase d, w e) * B := by
    rw [sum_mul]
    refine sum_le_sum (fun e _ => ?_)
    by_cases hz : w e = 0
    · simp [hz]
    exact Nat.mul_le_mul_left _ (cap e hz)
  unfold score cost
  rw [← add_sum_erase _ (fun e => w e * v e) (mem_univ d),
    ← add_sum_erase _ w (mem_univ d), Nat.add_mul]
  omega


private theorem rebate {v : D → ℕ} {w : D → ℕ} {B G : ℕ}
    (d : D) (cap : ∀ e, w e ≠ 0 → e ≠ d → B ≤ v e) (gap : B ≤ v d + G) :
    cost w * B ≤ score v w + w d * G := by
  have first := Nat.mul_le_mul_left (w d) gap
  rw [Nat.mul_add] at first
  have rest : (∑ e ∈ univ.erase d, w e) * B ≤ ∑ e ∈ univ.erase d, w e * v e := by
    rw [sum_mul]
    refine sum_le_sum (fun e he => ?_)
    by_cases hz : w e = 0
    · simp [hz]
    exact Nat.mul_le_mul_left _ (cap e hz (ne_of_mem_erase he))
  unfold score cost
  rw [← add_sum_erase _ (fun e => w e * v e) (mem_univ d),
    ← add_sum_erase _ w (mem_univ d), Nat.add_mul]
  omega

private theorem deficit {x w : D → ℕ}
    (diff : ¬ ∀ d, cost x * w d = cost w * x d) :
    ∃ d, cost x * w d < cost w * x d := by
  by_contra! all
  apply diff
  intro d
  refine le_antisymm ?_ (all d)
  by_contra! bad
  have h : ∑ e, cost w * x e < ∑ e, cost x * w e :=
    sum_lt_sum (fun e _ => all e) ⟨d,mem_univ d,bad⟩
  rw [← mul_sum,← mul_sum] at h
  exact h.ne (Nat.mul_comm (cost w) (cost x))

private theorem rounding {r n a b M G : ℕ} (gap : a * G ≤ r*M + a)
    (scale : b * a < M) (low : r * b < n * a) : b * G < n * M := by
  apply Nat.lt_of_mul_lt_mul_left (a := a)
  calc
    a * (b * G) = b * (a * G) := by ring
    _ ≤ b * (r*M + a) := Nat.mul_le_mul_left b gap
    _ = r*b*M + b*a := by ring
    _ < r*b*M + M := Nat.add_lt_add_left scale _
    _ = (r*b+1)*M := by ring
    _ ≤ n*a*M := Nat.mul_le_mul_right _ low
    _ = a * (n * M) := by ring

private theorem matching {r n a b M G : ℕ} (pos : 0 < n) (gap : r*M < a * G)
    (eq : r * b = n * a) : n * M < b * G := by
  apply Nat.lt_of_mul_lt_mul_left (a := r)
  calc
    r * (n * M) = n * (r * M) := by ring
    _ < n * (a * G) := Nat.mul_lt_mul_of_pos_left gap pos
    _ = n * a * G := by ring
    _ = r * (b * G) := by rw [← eq,Nat.mul_assoc]


/-- Any prescribed rational frequency vector on an irredundant cover
can be singled out as the unique winning frequency through an arbitrary
finite horizon, preserving all the original strict probe rankings. -/
theorem winning_ray (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (S : Finset D)
    (cover : ∀ a ∈ A, ∃ d ∈ S, s a d < s i d)
    (priv : ∀ d ∈ S, ∃ a ∈ A, ∀ e ∈ S, e ≠ d → s i e < s a e)
    (x : D → ℕ) (supp : ∀ d, d ∈ S ↔ x d ≠ 0)
    (pos : 0 < cost x) (B : ℕ) (hb : cost x ≤ B) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      ∀ w : Word D B, (∀ a ∈ A, score (t a) w.val < score (t i) w.val) ↔
        ∀ d, cost x * w.val d = cost w.val * x d := by
  let M := B * B + 1
  let L := cost x * M
  let C := L + M
  let G (d : D) := L / x d + 1
  let low (d : D) := if d ∈ S then C - G d else 0
  let high (d : D) := if d ∈ S then C else B * L + 1
  let u (a : V) (d : D) :=
    if s a d < s i d then low d else if s a d = s i d then L else high d
  have component (v : D → ℕ) (d : D) : v d ≤ cost v :=
    single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ d)
  have self (d : D) : u i d = L := by simp [u]
  have under (d : D) (hd : d ∈ S) : L < x d * G d :=
    Nat.lt_mul_div_succ L (Nat.pos_of_ne_zero ((supp d).mp hd))
  have over (d : D) : x d * G d ≤ L + x d := by
    unfold G
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le L _) _
  have close (d : D) (hd : d ∈ S) : low d + G d = C := by
    have gl : G d ≤ C := Nat.add_le_add (Nat.div_le_self _ _) (Nat.succ_pos _)
    simp [low,hd,Nat.sub_add_cancel gl]
  have lo (d : D) : low d ≤ L := by
    by_cases hd : d ∈ S
    · have ok := close d hd
      have gm : M ≤ G d := by
        by_contra! bad
        exact (under d hd).not_ge ((Nat.mul_le_mul_left _ bad.le).trans
          (Nat.mul_le_mul_right _ (component x d)))
      omega
    simp [low,hd]
  have hi (d : D) : L < high d := by
    have := Nat.le_mul_of_pos_left L (pos.trans_le hb)
    unfold high
    split <;> omega
  have mono (d : D) (a b : V) (le : s a d ≤ s b d) : u a d ≤ u b d := by
    have := lo d
    have := hi d
    unfold u
    split_ifs <;> omega
  have above (a : V) (d : D) (h : s i d < s a d) : u a d = high d := by
    simp [u,h.not_gt,h.ne']
  obtain ⟨t,same,transfer⟩ := polish B mono
  refine ⟨t,same,same.strict strict,same.base,?_⟩
  intro w
  have bw := w.property.2
  have root : score (u i) w.val = cost w.val * L := by simp only [score,self,cost,sum_mul]
  have cap : cost w.val * C = score (u i) w.val + cost w.val * M := by
    rw [root]; exact Nat.mul_add _ _ _
  by_cases ext : ∃ d, d ∉ S ∧ w.val d ≠ 0
  · obtain ⟨d,hd,used⟩ := ext
    obtain ⟨a,ha,le⟩ := coordinate_of_forced hit d
    have up := lt_of_le_of_ne le (fun eq => out ((strict d eq).symm ▸ ha))
    have high' : B * L < u a d := by rw [above a d up]; simp [high,hd]
    have blocks := transfer w.val bw i a (heavy_out self w.val bw d used high')
    refine iff_of_false (fun win => (win a ha).not_ge blocks.le) ?_
    intro dir
    have zero : x d = 0 := by by_contra hz; exact hd ((supp d).mpr hz)
    exact (Nat.mul_pos pos (Nat.pos_of_ne_zero used)).ne' ((dir d).trans (by simp [zero]))
  have inside (d : D) (used : w.val d ≠ 0) : d ∈ S := by
    by_contra h
    exact ext ⟨d,h,used⟩
  constructor
  · intro win
    by_contra diff
    obtain ⟨d,lt⟩ := deficit diff
    have hd : d ∈ S := (supp d).mpr (by intro h; simp [h] at lt)
    obtain ⟨a,ha,pr⟩ := priv d hd
    have rest (e : D) (used : w.val e ≠ 0) (ne : e ≠ d) : C ≤ u a e := by
      have he := inside e used
      rw [above a e (pr e he ne)]
      simp [high,he]
    have gap : C ≤ u a d + G d := by
      have := close d hd
      have := lo d
      have := hi d
      unfold u
      split_ifs <;> omega
    have bound := rebate d rest gap
    rw [cap] at bound
    have small : w.val d * x d < M :=
      Nat.lt_succ_of_le (Nat.mul_le_mul ((component _ _).trans bw) ((component _ _).trans hb))
    have lost := rounding (over d) small lt
    exact (win a ha).not_ge (transfer w.val bw i a (by omega)).le
  · intro dir a ha
    obtain ⟨d,hd,lt⟩ := cover a ha
    have gap : u a d + G d ≤ C := by simpa [u,lt] using (close d hd).le
    have rest (e : D) (used : w.val e ≠ 0) : u a e ≤ C := by
      have he := inside e used
      have := lo e
      have heq : high e = C := by simp [high,he]
      unfold u
      split_ifs <;> omega
    have bound := penalty rest d gap
    rw [cap] at bound
    have gain := matching w.property.1 (under d hd) (dir d)
    exact transfer w.val bw a i (by omega)

private theorem primitive_iff {x w : D → ℕ} (pos : 0 < cost x) (pw : 0 < cost w)
    (prim : univ.gcd x = 1) :
    (∀ d, cost x * w d = cost w * x d) ↔ ∃ k : ℕ, 0 < k ∧ ∀ d, w d = k * x d := by
  constructor
  · intro dir
    have dv : cost x ∣ univ.gcd (fun d => cost w * x d) := by
      apply Finset.dvd_gcd
      intro d _
      exact ⟨w d,(dir d).symm⟩
    rw [Finset.gcd_mul_left,prim,mul_one,dvd_normalize_iff] at dv
    obtain ⟨k,hk⟩ := dv
    refine ⟨k,?_,?_⟩
    · by_contra! h
      simp [show k = 0 by omega] at hk
      omega
    intro d
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [dir,hk,Nat.mul_assoc]
  · rintro ⟨k,_,hk⟩ d
    have eq : cost w = k * cost x := by simp only [cost,hk,mul_sum]
    rw [eq,hk]
    ring

/-- If the chosen integer vector is primitive, all winners within the
specified horizon are exactly its positive multiples. It is the unique
first winner, with first winning cost equal to its coordinate sum. -/
theorem primitive_delay (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (S : Finset D)
    (cover : ∀ a ∈ A, ∃ d ∈ S, s a d < s i d)
    (priv : ∀ d ∈ S, ∃ a ∈ A, ∀ e ∈ S, e ≠ d → s i e < s a e)
    (x : D → ℕ) (supp : ∀ d, d ∈ S ↔ x d ≠ 0)
    (pos : 0 < cost x) (B : ℕ) (hb : cost x ≤ B) (prim : univ.gcd x = 1) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      i ∈ closedBy t (cost x - 1) A ∧ i ∉ closedBy t (cost x) A ∧
      ∀ w : Word D B, (∀ a ∈ A, score (t a) w.val < score (t i) w.val) ↔
        ∃ k : ℕ, 0 < k ∧ ∀ d, w.val d = k * x d := by
  obtain ⟨t,same,st,base,ray⟩ := winning_ray strict out hit S cover priv x supp pos B hb
  have multiples (w : Word D B) := (ray w).trans (primitive_iff pos w.property.1 prim)
  refine ⟨t,same,st,base,?_,?_,multiples⟩
  · intro w
    have bw := w.property.2
    by_contra! win
    obtain ⟨k,hk,dir⟩ := (multiples ⟨w.val,w.property.1,by omega⟩).mp win
    change ∀ d, w.val d = k * x d at dir
    have eq : cost w.val = k * cost x := by simp only [cost,dir,mul_sum]
    have := Nat.le_mul_of_pos_left (cost x) hk
    omega
  intro h
  obtain ⟨a,ha,le⟩ := h ⟨x,pos,le_rfl⟩
  exact ((ray ⟨x,pos,hb⟩).mpr (fun _ => rfl) a ha).not_ge le

/-- Convert any irredundant cover to a prescribed delay. The first
winning word contains one copy of each probe in the cover, and all
its remaining letters are copies of the distinguished probe. -/
theorem private_delay (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (S : Finset D) (Y : D) (hy : Y ∈ S) (hr : 2 ≤ S.card)
    (cover : ∀ a ∈ A, ∃ d ∈ S, s a d < s i d)
    (priv : ∀ d ∈ S, ∃ a ∈ A, ∀ e ∈ S, e ≠ d → s i e < s a e)
    (N : ℕ) (hN : S.card ≤ N) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      i ∈ closedBy t (N-1) A ∧ i ∉ closedBy t N A := by
  let k := N - S.card
  let x (d : D) := (if d ∈ S then 1 else 0) + (if d = Y then k else 0)
  have supp (d : D) : d ∈ S ↔ x d ≠ 0 := by
    by_cases e : d = Y
    · subst d
      simp [x,hy]
    simp [x,e]
  have cx : cost x = N := by
    simp [cost,x,sum_add_distrib]
    omega
  have prim : univ.gcd x = 1 := by
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (S.erase Y).card by
      rw [card_erase_of_mem hy]; omega)
    have dv : univ.gcd x ∣ x d := gcd_dvd (mem_univ d)
    rw [show x d = 1 by simp [x,mem_of_mem_erase hd,ne_of_mem_erase hd]] at dv
    exact Nat.eq_one_of_dvd_one dv
  obtain ⟨t,same,st,base,early,win,_⟩ := primitive_delay strict out hit S cover priv x supp
    (by omega) N cx.le prim
  rw [cx] at early win
  exact ⟨t,same,st,base,early,win⟩

/-- A cover by lower sections suffices for exact delay on the original
probe system. Choosing a smallest family of probes supplies one private
rival for each probe, even if the supplied cover overlaps or repeats. -/
theorem delay_of_cover [Nonempty D] (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (N : ℕ) (cov : Covers (closedBy s 1) i A N) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      i ∈ closedBy t (N-1) A ∧ i ∉ closedBy t N A := by
  obtain ⟨X,no,cover⟩ := cov
  have beat (p : Fin N) : ∃ d : D, ∀ a ∈ X p, s a d < s i d := by
    by_contra! all
    apply no p
    intro w
    obtain ⟨d, ev⟩ := sole_probe (s := s) w
    obtain ⟨a,ha,le⟩ := all d
    exact ⟨a,ha,by rw [ev,ev]; exact le⟩
  choose f hf using beat
  let wins (T : Finset D) := ∀ a ∈ A, ∃ d ∈ T, s a d < s i d
  let T := univ.image f
  have ht : wins T := by
    intro a ha
    obtain ⟨p,hp⟩ := cover a ha
    exact ⟨f p,mem_image_of_mem _ (mem_univ _),hf p a hp⟩
  have b : T.card ≤ N := card_image_le.trans (by simp)
  let P (m : ℕ) := ∃ S : Finset D, S.card = m ∧ wins S
  have someP : ∃ m, P m := ⟨_,T,rfl,ht⟩
  obtain ⟨S,size,hS⟩ := Nat.find_spec someP
  have bound : S.card ≤ N := by
    rw [size]
    exact (Nat.find_min' someP (show P T.card from ⟨T,rfl,ht⟩)).trans b
  obtain ⟨a,ha,_⟩ := coordinate_of_forced hit (Classical.arbitrary D)
  obtain ⟨Y,hy,_⟩ := hS a ha
  have hr : 2 ≤ S.card := by
    obtain ⟨j,hj,le⟩ := coordinate_of_forced hit Y
    obtain ⟨d,hd,lt⟩ := hS j hj
    exact one_lt_card.mpr ⟨Y,hy,d,hd,fun e => lt.not_ge (e ▸ le)⟩
  apply private_delay strict out hit S Y hy hr hS _ N bound
  intro d hd
  by_contra! bad
  have smaller : wins (S.erase d) := by
    intro j hj
    obtain ⟨e,he,ne,le⟩ := bad j hj
    exact ⟨e,mem_erase.mpr ⟨ne,he⟩,lt_of_le_of_ne le (fun eq => out (strict e eq ▸ hj))⟩
  exact Nat.find_min someP (show (S.erase d).card < Nat.find someP by
    rw [← size]; exact card_erase_lt_of_mem hd) ⟨_,rfl,smaller⟩

#print axioms winning_ray
#print axioms primitive_delay
#print axioms private_delay
#print axioms delay_of_cover

end Graviterra.Rigidity
end

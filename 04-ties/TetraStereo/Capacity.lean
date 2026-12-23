module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
/-!
# A determining panel of k times d integral words
Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

noncomputable section
namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def high (A : I → D → ℝ) (i : I) (p : D → ℕ) :=
  ∀ k, k ≠ i → eval (A k) p < eval (A i) p
def tilt (p : D → ℕ) (z : D → ℤ) (n : ℕ) (d : D) :=
  ((n : ℤ) * p d + z d).toNat

private lemma large {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * a + b := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-b / a)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h := (div_lt_iff₀ ha).mp (hm.trans_le (Nat.cast_le.mpr hn))
  linarith

private lemma shape (p : D → ℕ) (z : D → ℤ)
    (h : ∀ j, 0 < p j ∨ 0 < z j) :
    ∀ᶠ n : ℕ in atTop, ∀ j, 0 < tilt p z n j ∧
      (tilt p z n j : ℝ) = n * (p j : ℝ) + z j := by
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_ge_atTop ((z j).natAbs + 1)] with n hn
  have pos : 0 < (n : ℤ) * p j + z j := by
    rcases h j with hp|hz
    · have aux := Nat.mul_le_mul_left n (show 1 ≤ p j from hp)
      rw [mul_one] at aux
      have hn' : (n : ℤ) ≤ (n : ℤ) * p j := by exact_mod_cast aux
      omega
    exact add_pos_of_nonneg_of_pos (Int.mul_nonneg (by omega) (by omega)) hz
  unfold tilt
  constructor
  · omega
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg pos.le]
    push_cast
    rfl

private lemma tilted {A : I → D → ℝ} {i : I} {p : D → ℕ}
    (hp : high A i p) (z : D → ℤ) (h : ∀ j, 0 < p j ∨ 0 < z j) :
    ∀ᶠ n : ℕ in atTop, high A i (tilt p z n) := by
  apply eventually_all.mpr
  intro k
  by_cases e : k = i
  · exact Eventually.of_forall fun _ ne => (ne e).elim
  let f (t : I) := ∑ j, (z j : ℝ) * A t j
  filter_upwards [shape p z h, large (sub_pos.mpr (hp k e)) (f i - f k)] with n hn he
  have eq (t : I) : eval (A t) (tilt p z n) = n * eval (A t) p + f t := by
    unfold eval f
    simp only [fun j => (hn j).2, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  intro _
  rw [eq,eq]
  linarith

def slope (b c : D) (p : D → ℕ) : ℝ := p c / (p b : ℝ)

private lemma anchors (A : I → D → ℝ) (b c : D) (bc : b ≠ c)
    (ha : ∀ i, ∃ p, high A i p) :
    ∃ p : I → D → ℕ, (∀ i, high A i (p i)) ∧ (∀ i j, 0 < p i j) ∧
      Function.Injective (fun i => slope b c (p i)) := by
  classical
  have get (i : I) (S : Finset ℝ) : ∃ q, high A i q ∧ (∀ j, 0 < q j) ∧ slope b c q ∉ S := by
    obtain ⟨v,hv⟩ := ha i
    have hh : ∀ j, 0 < v j ∨ (0 : ℤ) < 1 := fun _ => Or.inr one_pos
    obtain ⟨m, hm, he⟩ := ((tilted hv (fun _ => 1) hh).and (shape _ _ hh)).exists
    let r := tilt v (fun _ => 1) m
    let z : D → ℤ := fun j => if j = c then 1 else 0
    have pos : ∀ j, 0 < r j ∨ 0 < z j := fun j => Or.inl (he j).1
    have avoid : ∀ᶠ n : ℕ in atTop, ∀ y ∈ S,
        (n : ℝ) * ((r c : ℝ) - y * r b) + 1 ≠ 0 := by
      apply S.eventually_all.mpr
      intro y _
      rcases lt_trichotomy (y * r b) (r c : ℝ) with lt|eq|gt
      · exact (large (sub_pos.mpr lt) 1).mono fun n hn => hn.ne'
      · exact Eventually.of_forall fun n => by rw [← eq]; simp
      · filter_upwards [large (sub_pos.mpr gt) (-1)] with n hn
        linarith
    obtain ⟨n,h₁,h₂,h₃⟩ := ((tilted hm z pos).and ((shape _ _ pos).and avoid)).exists
    refine ⟨_,h₁,fun j => (h₂ j).1,?_⟩
    intro bad
    let y := slope b c (tilt r z n)
    have yy : (tilt r z n c : ℝ) = y * tilt r z n b :=
      (div_eq_iff (ne_of_gt (by exact_mod_cast (h₂ b).1 : (0 : ℝ) < tilt r z n b))).mp rfl
    rw [(h₂ c).2,(h₂ b).2] at yy
    simp [z,bc] at yy
    apply h₃ y bad
    linarith
  have partialChoice (U : Finset I) : ∃ p : I → D → ℕ,
      (∀ i ∈ U, high A i (p i) ∧ ∀ j, 0 < p i j) ∧
      Set.InjOn (fun i => slope b c (p i)) U := by
    induction U using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0,by simp,by simp⟩
    | @insert i U hi ih =>
      obtain ⟨p,hp,inj⟩ := ih
      obtain ⟨q,hq,hpos,avoid⟩ := get i (U.image fun t => slope b c (p t))
      refine ⟨Function.update p i q, ?_, ?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · simpa using And.intro hq hpos
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
          exact hp k hk
      · intro k hk l hl eq
        change slope b c (Function.update p i q k) = slope b c (Function.update p i q l) at eq
        rcases mem_insert.mp hk with rfl|hku
        · rcases mem_insert.mp hl with rfl|hlu
          · rfl
          rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hlu hi)] at eq
          exact (avoid (mem_image.mpr ⟨_,hlu,eq.symm⟩)).elim
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hku hi)] at eq
        rcases mem_insert.mp hl with rfl|hlu
        · rw [Function.update_self] at eq
          exact (avoid (mem_image.mpr ⟨_,hku,eq⟩)).elim
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hlu hi)] at eq
        exact inj hku hlu eq
  obtain ⟨p,hp,inj⟩ := partialChoice univ
  exact ⟨p,fun i => (hp i (mem_univ _)).1,fun i => (hp i (mem_univ _)).2,
    fun _ _ e => inj (mem_univ _) (mem_univ _) e⟩

section
variable [DecidableEq D]
def U (b c : D) : Finset D := (univ.erase b).erase c

def gap (b : D) (p w : D → ℕ) (r : D) : ℝ :=
  (p b : ℝ) * w r - (w b : ℝ) * p r

def cone (b c : D) (M : ℕ) (p w : D → ℕ) :=
  0 < gap b p w c ∧ ∀ j ∈ U b c, 0 < (M : ℝ) * gap b p w c + gap b p w j

private lemma tilted_cone {b c : D} {p w : D → ℕ} (M : ℕ)
    (pos : ∀ j, 0 < w j) (incone : cone b c M p w) (z : D → ℤ) :
    ∀ᶠ n : ℕ in atTop, cone b c M p (tilt w z n) := by
  let e (r : D) := (p b : ℝ) * z r - (z b : ℝ) * p r
  have id : ∀ᶠ n : ℕ in atTop, ∀ r, gap b p (tilt w z n) r = n * gap b p w r + e r := by
    filter_upwards [shape w z (fun j => Or.inl (pos j))] with n hn r
    unfold gap e
    rw [(hn r).2,(hn b).2]
    ring
  have all : ∀ᶠ n : ℕ in atTop, ∀ j ∈ U b c,
      0 < (n : ℝ) * ((M : ℝ) * gap b p w c + gap b p w j) + (M * e c + e j) :=
    (U b c).eventually_all.mpr fun j hj => large (incone.2 j hj) _
  filter_upwards [id, large incone.1 (e c),all] with n hn hc hall
  refine ⟨by rw [hn]; exact hc, fun j hj => ?_⟩
  rw [hn,hn]
  linarith [hall j hj]

def changeWord (b c : D) (M : ℕ) (r j : D) : ℤ :=
  (if j = r then 1 else 0) - (if r = c ∧ j ∈ U b c then M else 0)

private lemma shift_eval (b c : D) (M n : ℕ) (r : D) (p q : D → ℕ)
    (hq : ∀ j, (q j : ℝ) = n * (p j : ℝ) + changeWord b c M r j)
    (x : D → ℝ) :
    eval x q = n * eval x p + x r - if r = c then (M : ℝ) * ∑ j ∈ U b c, x j else 0 := by
  have h (j : D) : (q j : ℝ) * x j = n * ((p j : ℝ) * x j) +
      (if j = r then x j else 0) -
      (if r = c then (if j ∈ U b c then (M : ℝ) * x j else 0) else 0) := by
    rw [hq j]
    unfold changeWord
    split_ifs <;> simp_all only [and_self, and_false, false_and, Int.cast_sub,
      Int.cast_natCast, Int.cast_one, Int.cast_zero] <;> first | contradiction | ring
  unfold eval
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  by_cases e : r = c <;> simp [e, ← mul_sum]

private lemma gain_gap (b c : D) (bc : b ≠ c) (p w : D → ℕ) (x : D → ℝ) :
    (p b : ℝ) * eval x w - (w b : ℝ) * eval x p =
    gap b p w c * x c + ∑ j ∈ U b c, gap b p w j * x j := by
  have h : (p b : ℝ) * eval x w - (w b : ℝ) * eval x p =
      ∑ j, gap b p w j * x j := by
    simp only [eval, gap, sub_mul, sum_sub_distrib, mul_assoc, mul_sum]
  rw [h, ← add_sum_erase _ _ (mem_univ b),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨bc.symm,mem_univ c⟩)]
  simp only [U,gap,mul_comm (p b : ℝ) (w b : ℝ),sub_self,zero_mul,zero_add]

private lemma propagation (b c : D) (bc : b ≠ c) (p w : D → ℕ) (x : D → ℝ)
    (pos : 0 < p b) (eq : eval x p = 0) (M : ℕ) (inside : cone b c M p w)
    (neg : ∀ j ∈ U b c, x j ≤ 0) (slopeCost : x c ≤ (M : ℝ) * ∑ j ∈ U b c, x j) :
    eval x w ≤ 0 := by
  have hn : ∑ j ∈ U b c, ((M : ℝ) * gap b p w c + gap b p w j) * x j ≤ 0 := by
    apply sum_nonpos
    exact fun j hj => mul_nonpos_of_nonneg_of_nonpos (inside.2 j hj).le (neg j hj)
  simp only [add_mul,sum_add_distrib, ← mul_sum] at hn
  have hi := mul_le_mul_of_nonneg_left slopeCost inside.1.le
  have h := gain_gap b c bc p w x
  rw [eq,mul_zero,sub_zero] at h
  apply nonpos_of_mul_nonpos_right _ (by exact_mod_cast pos : (0 : ℝ) < p b)
  rw [h]
  linarith

private lemma select {A : I → D → ℝ} (b c : D) (p : I → D → ℕ)
    (hw : ∀ i, high A i (p i)) (hp : ∀ i j, 0 < p i j) :
    ∃ (M : ℕ) (Q : I → D → D → ℕ),
      (∀ k, Q k b = p k) ∧
      (∀ k r, high A k (Q k r) ∧ ∀ j, 0 < Q k r j) ∧
      (∀ i k, slope b c (p i) < slope b c (p k) → ∀ r, cone b c M (p i) (Q k r)) ∧
      ∀ k r, r ≠ b → ∀ x, eval x (p k) = 0 →
        eval x (Q k r) = x r - if r = c then (M : ℝ) * ∑ j ∈ U b c, x j else 0 := by
  have evt : ∀ᶠ M : ℕ in atTop, ∀ i k, slope b c (p i) < slope b c (p k) →
      cone b c M (p i) (p k) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro k
    by_cases lt : slope b c (p i) < slope b c (p k)
    · have hg : 0 < gap b (p i) (p k) c := by
        have h := (div_lt_div_iff₀ (by exact_mod_cast hp i b : 0 < (p i b : ℝ))
          (by exact_mod_cast hp k b : 0 < (p k b : ℝ))).mp lt
        unfold gap
        linarith
      have hh : ∀ᶠ M : ℕ in atTop, ∀ j ∈ U b c,
          0 < (M : ℝ) * gap b (p i) (p k) c + gap b (p i) (p k) j :=
        (U b c).eventually_all.mpr fun j _ => large hg _
      exact hh.mono fun _ h _ => ⟨hg,h⟩
    exact Eventually.of_forall fun _ h => (lt h).elim
  obtain ⟨M,hm⟩ := evt.exists
  have get (k : I) (r : D) : ∃ q : D → ℕ, (r = b → q = p k) ∧
      (high A k q ∧ ∀ j, 0 < q j) ∧
      (∀ i, slope b c (p i) < slope b c (p k) → cone b c M (p i) q) ∧
      (r ≠ b → ∀ x, eval x (p k) = 0 →
        eval x q = x r - if r = c then (M : ℝ) * ∑ j ∈ U b c, x j else 0) := by
    by_cases eq : r = b
    · exact ⟨p k,fun _ => rfl,⟨hw k,hp k⟩,fun i => hm i k,fun h => (h eq).elim⟩
    let z := changeWord b c M r
    have pos : ∀ j, 0 < p k j ∨ 0 < z j := fun j => Or.inl (hp k j)
    have ev : ∀ᶠ n : ℕ in atTop, ∀ i, slope b c (p i) < slope b c (p k) →
        cone b c M (p i) (tilt (p k) z n) := by
      apply eventually_all.mpr
      intro i
      by_cases h : slope b c (p i) < slope b c (p k)
      · exact (tilted_cone M (hp k) (hm i k h) z).mono fun _ hc _ => hc
      exact Eventually.of_forall fun _ h' => (h h').elim
    obtain ⟨n,hh,hs,hc⟩ := ((tilted (hw k) z pos).and ((shape _ _ pos).and ev)).exists
    refine ⟨_,fun e => (eq e).elim,⟨hh,fun j => (hs j).1⟩,hc,?_⟩
    intro _ x hx
    rw [shift_eval b c M n r (p k) _ (fun j => (hs j).2) x,hx,mul_zero,zero_add]
  choose Q hq using get
  exact ⟨M,Q,fun k => (hq k b).1 rfl,fun k r => (hq k r).2.1,
    fun i k l r => (hq k r).2.2.1 i l,fun k r => (hq k r).2.2.2⟩
end

def samePanel {J : Type*} (A : I → D → ℝ) (Q : I → D → D → ℕ) (B : J → D → ℝ) :=
  ∀ i r, (∀ l, eval (B l) (Q i r) ≤ eval (A i) (Q i r)) ∧
    ∃ l, eval (B l) (Q i r) = eval (A i) (Q i r)

private lemma decode {J : Type*} [Fintype J] (A : I → D → ℝ)
    (Q : I → D → D → ℕ) (u : I → ℝ) (inj : Function.Injective u)
    (b : D) (wins : ∀ k r, high A k (Q k r))
    (det : ∀ i x, (∀ r, eval x (Q i r) = eval (A i) (Q i r)) → x = A i)
    (avoid : ∀ i k, u i < u k → ∀ x,
      eval x (Q i b) = eval (A i) (Q i b) →
      (∀ r, eval x (Q i r) ≤ eval (A i) (Q i r)) →
      ∀ r, eval x (Q k r) < eval (A k) (Q k r))
    (B : J → D → ℝ) (size : Fintype.card J ≤ Fintype.card I) (data : samePanel A Q B) :
    ∃ e : I ≃ J, ∀ i, B (e i) = A i := by
  classical
  choose e he using (fun i => (data i b).2)
  have strict (i k : I) (lt : u i < u k) (r : D) :=
    avoid i k lt (B (e i)) (he i) (fun s => (data i s).1 _) r
  have ne (i k : I) (lt : u i < u k) (eq : e i = e k) : False := by
    have h := strict i k lt b
    rw [eq,he k] at h
    exact lt_irrefl _ h
  have one : Function.Injective e := by
    intro i k eq
    rcases lt_trichotomy (u i) (u k) with l|l|l
    · exact (ne i k l eq).elim
    · exact inj l
    · exact (ne k i l eq.symm).elim
  have onto := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨one,le_antisymm (Fintype.card_le_of_injective e one) size⟩
  refine ⟨Equiv.ofBijective e onto,?_⟩
  change ∀ i, B (e i) = A i
  by_contra! bad
  let S := univ.filter fun i => B (e i) ≠ A i
  obtain ⟨k,hk⟩ := bad
  obtain ⟨i,hi,max⟩ := S.exists_max_image u ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  apply (mem_filter.mp hi).2
  apply det
  intro r
  obtain ⟨l,hl⟩ := (data i r).2
  obtain ⟨j,rfl⟩ := onto.2 l
  rcases lt_trichotomy (u j) (u i) with lt|eq|gt
  · exact ((strict j i lt r).ne hl).elim
  · rwa [inj eq] at hl
  · have e' : B (e j) = A j :=
      Classical.byContradiction fun h => (not_le.mpr gt) (max j (mem_filter.mpr ⟨mem_univ _,h⟩))
    rw [e'] at hl
    exact ((wins i r j (fun h => gt.ne (congrArg u h.symm))).ne hl).elim

private lemma eval_sub (x y : D → ℝ) (w : D → ℕ) :
    eval (x - y) w = eval x w - eval y w := by
  simp [eval,mul_sub,sum_sub_distrib]

omit [Fintype I] in
/-- The triangular decoder can be restricted to any subfamily while
keeping every exposure strict against the original family. -/
private lemma slicedDecode (A : I → D → ℝ)
    (Q : I → D → D → ℕ) (u : I → ℝ) (inj : Function.Injective u)
    (b : D) (wins : ∀ k r, high A k (Q k r))
    (det : ∀ i x, (∀ r, eval x (Q i r) = eval (A i) (Q i r)) → x = A i)
    (avoid : ∀ i k, u i < u k → ∀ x,
      eval x (Q i b) = eval (A i) (Q i b) →
      (∀ r, eval x (Q i r) ≤ eval (A i) (Q i r)) →
      ∀ r, eval x (Q k r) < eval (A k) (Q k r)) :
    (∀ i x, (∀ r, eval x (Q i r) = eval (A i) (Q i r)) → x = A i) ∧
    ∀ (K : Finset I) {J : Type} [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ K.card →
      samePanel (fun i : K => A i) (fun i : K => Q i) B →
      ∃ e : K ≃ J, ∀ i : K, B (e i) = A i := by
  refine ⟨det,?_⟩
  intro K J _ B size data
  refine decode (fun i : K => A i) (fun i : K => Q i) (fun i : K => u i)
    (fun _ _ h => Subtype.ext (inj h)) b ?_ (fun i => det i) (fun i k => avoid i k)
    B (by simpa using size) data
  intro i r k ne
  exact wins i r k (fun e => ne (Subtype.ext e))

/-- Strict word groups for the whole family, with simultaneous decoding
of every selected subfamily. -/
theorem subcapacity [Nontrivial D] (A : I → D → ℝ)
    (ha : ∀ i, ∃ p, high A i p) :
    ∃ Q : I → D → D → ℕ, (∀ i r, high A i (Q i r) ∧ ∀ j, 0 < Q i r j) ∧
    (∀ i x, (∀ r, eval x (Q i r) = eval (A i) (Q i r)) → x = A i) ∧
    ∀ (K : Finset I) {J : Type} [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ K.card →
      samePanel (fun i : K => A i) (fun i : K => Q i) B →
      ∃ e : K ≃ J, ∀ i : K, B (e i) = A i := by
  classical
  obtain ⟨b,c,bc⟩ := exists_pair_ne D
  obtain ⟨p,hw,hp,inj⟩ := anchors A b c bc ha
  obtain ⟨M,Q,base,wins,later,charge⟩ := select b c p hw hp
  have out {j : D} (hj : j ∈ U b c) := (mem_erase.mp (mem_erase.mp hj).2).1
  refine ⟨Q,wins,?_⟩
  refine slicedDecode A Q (fun i => slope b c (p i)) inj b (fun i r => (wins i r).1) ?_ ?_
  · intro i x all
    let y := x - A i
    have zeros (j : D) : eval y (Q i j) = 0 := by
      rw [eval_sub,all,sub_self]
    have eq := zeros b
    rw [base] at eq
    have yz (j : D) (hj : j ∈ U b c) : y j = 0 := by
      have h := charge i j (out hj) y eq
      rw [zeros,ite_eq_right (mem_erase.mp hj).1,sub_zero] at h
      exact h.symm
    have hc := charge i c bc.symm y eq
    rw [zeros,ite_eq_left rfl,sum_eq_zero yz,mul_zero,sub_zero] at hc
    have nonb (j : D) (ne : j ≠ b) : y j = 0 := by
      by_cases e : j = c
      · exact e.symm ▸ hc.symm
      exact yz j (mem_erase.mpr ⟨e,mem_erase.mpr ⟨ne,mem_univ _⟩⟩)
    have hb : y b = 0 := by
      rw [eval,sum_eq_single b] at eq
      · exact (mul_eq_zero.mp eq).resolve_left
          (ne_of_gt (by exact_mod_cast hp i b : (0 : ℝ) < p i b))
      · exact fun j _ ne => by rw [nonb j ne,mul_zero]
      · simp
    apply sub_eq_zero.mp
    funext j
    by_cases e : j = b
    · exact e.symm ▸ hb
    exact nonb j e
  · intro i k lt x hx below r
    let y := x - A i
    have eq : eval y (p i) = 0 := by
      rw [← base,eval_sub,hx,sub_self]
    have neg (j : D) : eval y (Q i j) ≤ 0 := by
      rw [eval_sub]
      exact sub_nonpos.mpr (below j)
    have h₁ (j : D) (hj : j ∈ U b c) : y j ≤ 0 := by
      have h := neg j
      rw [charge i j (out hj) y eq,ite_eq_right (mem_erase.mp hj).1,sub_zero] at h
      exact h
    have h₂ := neg c
    rw [charge i c bc.symm y eq,ite_eq_left rfl,sub_nonpos] at h₂
    have h := propagation b c bc (p i) (Q k r) y (hp i b) eq M (later i k lt r) h₁ h₂
    rw [eval_sub,sub_nonpos] at h
    exact h.trans_lt ((wins k r).1 i (fun he => lt.ne (congrArg (fun j => slope b c (p j)) he)))

private lemma plus_eval (x v : D → ℝ) (p : D → ℕ) (n : ℕ) :
    eval (fun j => x j + v j / (n : ℝ)) p = eval x p + eval v p / n := by
  simp only [eval,mul_add,sum_add_distrib,div_eq_mul_inv,sum_mul,mul_assoc]

/-- Even if a competing list must have the same length as the original,
a determining panel with unique winners has at least k times d entries. -/
theorem no_ties_lower {L : Type*} [Fintype L] (A : I → D → ℝ)
    (ha : ∀ i, ∃ p, high A i p) (P : L → D → ℕ) (w : L → I)
    (h : ∀ l, high A (w l) (P l))
    (det : ∀ B : I → D → ℝ, (∀ l, (∀ i, eval (B i) (P l) ≤ eval (A (w l)) (P l)) ∧
      ∃ i, eval (B i) (P l) = eval (A (w l)) (P l)) → ∀ i, ∃ j, B i = A j) :
    Fintype.card I * Fintype.card D ≤ Fintype.card L := by
  classical
  choose p hp using ha
  let T : (I → D → ℝ) →ₗ[ℝ] (L → ℝ) :=
    { toFun := fun X l => eval (X (w l)) (P l)
      map_add' := by intros; funext l; simp [eval,mul_add,sum_add_distrib]
      map_smul' := by
        intro a x
        funext l
        simp only [eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
        exact sum_congr rfl fun j _ => by ring }
  have ker (v : I → D → ℝ) (ht : T v = 0) : v = 0 := by
    have invisible (l : L) : eval (v (w l)) (P l) = 0 := congrFun ht l
    let B (n : ℕ) (i : I) (j : D) := A i j + v i j / (n : ℝ)
    have pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
      (eventually_ge_atTop 1).mono fun n hn => by exact_mod_cast (show 0 < n from hn)
    have event : ∀ᶠ n : ℕ in atTop, ∀ l i, eval (B n i) (P l) ≤ eval (A (w l)) (P l) := by
      refine eventually_all.mpr fun l => eventually_all.mpr fun i => ?_
      by_cases e : i = w l
      · subst i
        exact Eventually.of_forall fun n => by simp [B,plus_eval,invisible]
      filter_upwards [pos,large (sub_pos.mpr (h l i e)) (-eval (v i) (P l))] with n hn hv
      rw [show eval (B n i) (P l) = _ from plus_eval _ _ _ n,← le_sub_iff_add_le',div_le_iff₀ hn]
      linarith
    have distinct : ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → B n i ≠ A j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases e : i = j
      · exact Eventually.of_forall fun _ he => (he e).elim
      filter_upwards [pos,large (sub_pos.mpr (hp i j (Ne.symm e))) (eval (v i) (p i))] with n hn hv _ eq
      have hl := congrArg (fun x => eval x (p i)) eq
      change eval (B n i) (p i) = _ at hl
      rw [show eval (B n i) (p i) = _ from plus_eval _ _ _ n,← eq_sub_iff_add_eq',div_eq_iff hn.ne'] at hl
      linarith
    obtain ⟨n,hn,below,avoid⟩ := (pos.and (event.and distinct)).exists
    have data (l : L) : ∃ i, eval (B n i) (P l) = eval (A (w l)) (P l) :=
      ⟨w l,by simp [B,plus_eval,invisible]⟩
    funext i j
    obtain ⟨k,hk⟩ := det (B n) (fun l => ⟨below l,data l⟩) i
    have e : i = k := Classical.byContradiction fun ne => avoid i k ne hk
    subst k
    have hz : A i j + v i j / (n : ℝ) = A i j := congrFun hk j
    have zero : v i j / (n : ℝ) = 0 := by linarith
    exact (div_eq_zero_iff.mp zero).resolve_right hn.ne'
  have one : Function.Injective T := by
    intro x y hxy
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,hxy,sub_self]))
  have bound := LinearMap.finrank_le_finrank_of_injective one
  rw [Module.finrank_pi_fintype,Module.finrank_pi] at bound
  simpa [Module.finrank_pi] using bound

def covers (H : (D → ℕ) → ℝ) (E : Set (D → ℕ)) (B : Finset (D → ℝ)) :=
  (∀ x ∈ B, ∀ w ∈ E, eval x w ≤ H w) ∧ (∀ w ∈ E, ∃ x ∈ B, eval x w = H w)

def strictAt (A : Finset (D → ℝ)) (a : D → ℝ) (w : D → ℕ) :=
  ∀ x ∈ A, x ≠ a → eval x w < eval a w

private lemma dominated {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ}
    (data : covers H Set.univ A) {a x : D → ℝ} {w : D → ℕ}
    (cap : ∀ v, eval x v ≤ H v)
    (win : strictAt A a w) (hit : eval x w = eval a w) :
    ∀ j, x j ≤ a j := by
  classical
  intro j
  let v (n : ℕ) (k : D) := n * w k + if k = j then 1 else 0
  have eq (y : D → ℝ) (n : ℕ) : eval y (v n) = n * eval y w + y j := by
    simp [eval,v,add_mul,ite_mul,mul_assoc,sum_add_distrib,mul_sum]
  have lh : ∀ᶠ n : ℕ in atTop, ∀ b ∈ A, eval b (v n) ≤ eval a (v n) := by
    apply A.eventually_all.mpr
    intro b hb
    by_cases e : b = a
    · exact Eventually.of_forall fun _ => le_of_eq (congrArg (fun t => eval t _) e)
    filter_upwards [large (sub_pos.mpr (win b hb e)) (a j - b j)] with n hn
    rw [eq,eq]
    linarith
  obtain ⟨n,hn⟩ := lh.exists
  obtain ⟨b,hb,h⟩ := data.2 (v n) trivial
  have t := (cap (v n)).trans (h.symm.trans_le (hn b hb))
  rw [eq,eq,hit] at t
  exact le_of_add_le_add_left t

private lemma ev_mono {x a : D → ℝ} (h : ∀ j, x j ≤ a j) (w : D → ℕ) :
    eval x w ≤ eval a w :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _)

private lemma ev_strict {x a : D → ℝ} (h : ∀ j, x j ≤ a j) {w : D → ℕ}
    {j : D} (hj : x j < a j) (hw : 0 < w j) : eval x w < eval a w := by
  apply sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (h k) (Nat.cast_nonneg _))
  exact ⟨j,mem_univ _,mul_lt_mul_of_pos_left hj (by exact_mod_cast hw)⟩

/-- Exact test at spare capacity for integral observations. The first condition
is equality of the halfspace intersections over the panel and all words.
The second requires all affordable coordinate subsets to be seen at strict wins. -/
theorem spare_iff (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ)
    (E : Finset (D → ℕ)) (m : ℕ) (room : A.card < m)
    (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) :
    (∀ B : Finset (D → ℝ), B.card ≤ m → covers H E B → covers H Set.univ B) ↔
    (∀ x, (∀ w ∈ E, eval x w ≤ H w) → ∀ v, eval x v ≤ H v) ∧
    (∀ a ∈ A, ∀ T : Finset D, T.card + A.card ≤ m+1 →
      ∃ w ∈ E, strictAt A a w ∧ ∀ j ∈ T, 0 < w j) := by
  classical
  have top (a) (ha : a ∈ A) (w) (h : strictAt A a w) : eval a w = H w := by
    obtain ⟨x,hx,e⟩ := data.2 w trivial
    by_cases he : x = a
    · exact he ▸ e
    exact ((h x hx he).not_ge ((data.1 a ha w trivial).trans_eq e.symm)).elim
  constructor
  · intro det
    constructor
    · intro x hx v
      have le := card_insert_le x A
      have t : covers H E (insert x A) := by
        constructor
        · intro y hy w hw
          rcases mem_insert.mp hy with rfl|h
          · exact hx w hw
          exact data.1 y h w trivial
        intro w _
        obtain ⟨y,h,e⟩ := data.2 w trivial
        exact ⟨y,mem_insert_of_mem h,e⟩
      exact (det _ (by omega) t).1 x (mem_insert_self _ _) v trivial
    intro a hA T hT
    by_contra! miss
    let y (j k : D) := a k - if k = j then 1 else 0
    have weak (j k : D) : y j k ≤ a k := by unfold y; split <;> linarith
    have cost (j) (w : D → ℕ) : eval (y j) w = eval a w - (w j : ℝ) := by
      simp [eval,y,mul_sub,mul_ite,sum_sub_distrib]
    let B := A.erase a ∪ T.image y
    have size : B.card ≤ m := by
      have h := card_union_le (A.erase a) (T.image y)
      have h' := card_image_le (s:=T) (f:=y)
      rw [card_erase_of_mem hA] at h
      have := card_pos.mpr (show A.Nonempty from ⟨a,hA⟩)
      unfold B
      omega
    have ok : covers H E B := by
      constructor
      · intro x hx w _
        rcases mem_union.mp hx with h|h
        · exact data.1 _ (mem_erase.mp h).2 w trivial
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact (ev_mono (weak j) w).trans (data.1 _ hA w trivial)
      intro w hw
      by_cases h : strictAt A a w
      · obtain ⟨j,hj,hzero⟩ := miss w hw h
        refine ⟨y j,mem_union_right _ (mem_image_of_mem _ hj),?_⟩
        rw [cost,show w j = 0 by omega,Nat.cast_zero,sub_zero,top a hA w h]
      unfold strictAt at h
      push Not at h
      obtain ⟨b,hb,ne,ab⟩ := h
      obtain ⟨c,hc,eq⟩ := data.2 w trivial
      by_cases e : c = a
      · subst c
        exact ⟨b,mem_union_left _ (mem_erase.mpr ⟨ne,hb⟩),le_antisymm
          (data.1 _ hb w trivial) (eq.symm.trans_le ab)⟩
      exact ⟨c,mem_union_left _ (mem_erase.mpr ⟨e,hc⟩),eq⟩
    obtain ⟨w,win,pos⟩ := ha a hA
    obtain ⟨x,hx,ex⟩ := (det B size ok).2 w trivial
    rw [← top a hA w win] at ex
    rcases mem_union.mp hx with h|h
    · exact (win _ (mem_erase.mp h).2 (mem_erase.mp h).1).ne ex
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    rw [cost] at ex
    have : (0 : ℝ) < w j := by exact_mod_cast pos j
    linarith
  rintro ⟨restr,inc⟩ B size agree
  have feasible (x) (hx : x ∈ B) : ∀ w, eval x w ≤ H w := restr x (agree.1 _ hx)
  let serves (a x : D → ℝ) := ∃ w ∈ E, strictAt A a w ∧ eval x w = eval a w
  have unique {a b x} (hA : a ∈ A) (hB : b ∈ A) (hx : x ∈ B)
      (sa : serves a x) (sb : serves b x) : a = b := by
    obtain ⟨w,_,win,h⟩ := sa
    obtain ⟨v,_,win',h'⟩ := sb
    by_contra ne
    exact (win' a hA ne).not_ge (h'.symm.trans_le (ev_mono
      (dominated data (feasible x hx) win h) v))
  have group (a) (h : a ∈ A) : ∃ x ∈ B, serves a x := by
    obtain ⟨w,hw,win,_⟩ := inc a h ∅ (by simp; omega)
    obtain ⟨x,hx,eq⟩ := agree.2 _ hw
    exact ⟨x,hx,w,hw,win,eq.trans (top a h w win).symm⟩
  have subset (a) (h : a ∈ A) : a ∈ B := by
    by_contra missing
    let G := B.filter (serves a)
    choose! f hf using group
    have lower : (A.erase a).card ≤ (B \ G).card := by
      apply card_le_card_of_injOn f
      · intro b hb
        obtain ⟨ne,ha'⟩ := mem_erase.mp hb
        refine mem_sdiff.mpr ⟨(hf b ha').1,fun h' => ?_⟩
        exact ne (unique ha' h (hf b ha').1 (hf b ha').2 (mem_filter.mp h').2)
      intro b hb c hc e
      have p := hf b (mem_erase.mp hb).2
      have t := hf c (mem_erase.mp hc).2
      rw [e] at p
      exact unique (mem_erase.mp hb).2 (mem_erase.mp hc).2 p.1 p.2 t.2
    have card : G.card + A.card ≤ m+1 := by
      rw [card_erase_of_mem h] at lower
      have := card_sdiff_add_card_eq_card (show G ⊆ B from filter_subset _ _)
      omega
    have deficit (x) (hx : x ∈ G) : ∃ j, x j < a j := by
      obtain ⟨hb,w,_,win,hit⟩ := mem_filter.mp hx
      have le := dominated data (feasible x hb) win hit
      by_contra! bad
      exact missing ((show x = a from funext fun j => le_antisymm (le j) (bad j)) ▸ hb)
    let pick (x : G) := (deficit x.val x.property).choose
    have small : (univ.image pick).card + A.card ≤ m+1 := by
      have lk : (univ.image pick).card ≤ G.card := by
        simpa using (card_image_le (f:=pick) (s:=univ))
      omega
    obtain ⟨w,hw,win,hit⟩ := inc a h _ small
    obtain ⟨x,hx,eq⟩ := agree.2 w hw
    have val := eq.trans (top a h w win).symm
    have hg : x ∈ G := mem_filter.mpr ⟨hx,w,hw,win,val⟩
    have j := hit (pick ⟨x,hg⟩) (mem_image_of_mem _ (mem_univ _))
    exact (ev_strict (dominated data (feasible x hx) win val)
      (deficit x hg).choose_spec j).ne val
  refine ⟨fun x hx w _ => feasible x hx w,?_⟩
  intro w _
  obtain ⟨a,h,e⟩ := data.2 w trivial
  exact ⟨a,subset a h,e⟩

private theorem root_two (i j : ℕ) (hj : 0 < j) : (i : ℝ) ≠ j * Real.sqrt 2 := by
  let a := Real.sqrt 2
  have sq : a ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have non : 0 ≤ a := Real.sqrt_nonneg _
  have lo : 1 < a := by nlinarith
  have hi : a < 2 := by nlinarith
  change (i : ℝ) ≠ j * a
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    intro eq
    have jp : (0 : ℝ) < j := by exact_mod_cast hj
    have lower : (j : ℝ) < i := by rw [eq]; nlinarith
    have upper : (i : ℝ) < 2*j := by rw [eq]; nlinarith
    have ji : j < i := by exact_mod_cast lower
    have ij : i < 2*j := by exact_mod_cast upper
    apply ih (i-j) (by omega) (2*j-i) (by omega)
    rw [Nat.cast_sub ij.le,Nat.cast_sub ji.le]
    push_cast
    rw [eq]
    linear_combination -(j : ℝ) * sq

/-- One spare profile destroys finite determination even for the
two-dimensional family (1,0), (0,√2). Each finite panel can be matched
by a third point that exceeds both original values on a future word. -/
theorem spare_root_two (E : Finset (ℕ × ℕ)) :
    ∃ a b : ℝ, (∀ w ∈ E, (w.1:ℝ)*a + w.2*b ≤ max (w.1:ℝ) (w.2 * Real.sqrt 2)) ∧
      ∃ i j : ℕ, 0 < j ∧ max (i:ℝ) (j * Real.sqrt 2) < (i:ℝ)*a + j*b := by
  let t := Real.sqrt 2
  have ok : ∀ᶠ n : ℕ in atTop, ∀ w ∈ E,
      (w.1:ℝ)*(1/2) + w.2*(t/2+1/n) ≤ max (w.1:ℝ) (w.2 * t) := by
    apply E.eventually_all.mpr
    rintro ⟨i,j⟩ _
    change ∀ᶠ n : ℕ in atTop, (i:ℝ)*(1/2) + j*(t/2+1/n) ≤ max (i:ℝ) (j*t)
    by_cases z : j = 0
    · subst j
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact Eventually.of_forall fun _ => le_trans (by linarith : (i:ℝ)*(1/2) ≤ i) (le_max_left _ _)
    have gap : 0 < max (i:ℝ) (j*t) - ((i:ℝ) + j*t)/2 := by
      rcases lt_or_gt_of_ne (root_two i j (Nat.pos_of_ne_zero z)) with h|h
      · rw [max_eq_right h.le]
        change (i:ℝ) < j*t at h
        linarith
      · rw [max_eq_left h.le]
        change (j:ℝ)*t < i at h
        linarith
    filter_upwards [large gap (-(j:ℝ)),eventually_ge_atTop 1] with n hn hp
    have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hp)
    rw [mul_add,show (j:ℝ)*(1/n) = j/n by ring,← add_assoc,← le_sub_iff_add_le',div_le_iff₀ np]
    linarith
  obtain ⟨n,hn,hp⟩ := (ok.and (eventually_ge_atTop 1)).exists
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hp)
  have pos : (0:ℝ) ≤ n*t := mul_nonneg np.le (Real.sqrt_nonneg _)
  refine ⟨1/2,t/2+1/n,hn,⌊(n:ℝ)*t⌋₊,n,hp,?_⟩
  change max _ ((n:ℝ)*t) < _
  rw [max_eq_right (Nat.floor_le pos),mul_add,show (n:ℝ)*(1/n) = 1 by rw [mul_one_div,div_self np.ne']]
  linarith [Nat.lt_floor_add_one ((n:ℝ)*t)]

/-- At capacity a profile cannot move weakly inward at all its ties and
remain fixed at all its strict measurements. This is the local obstruction
needed for the lower bound on the determining budget. -/
theorem tangent (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ))
    (attain : ∀ w ∈ E, ∃ i, eval (A i) w = H w)
    (bound : ∀ i w, w ∈ E → eval (A i) w ≤ H w)
    (ha : ∀ i, ∃ p, high A i p)
    (det : ∀ B : I → D → ℝ, (∀ w ∈ E, (∀ i, eval (B i) w ≤ H w) ∧
      ∃ i, eval (B i) w = H w) → ∀ i, ∃ j, B i = A j)
    (i : I) (v : D → ℝ)
    (active : ∀ w ∈ E, eval (A i) w = H w → eval v w ≤ 0)
    (fixed : ∀ w ∈ E, high A i w → eval v w = 0) : v = 0 := by
  classical
  let y (n : ℕ) (j : D) := A i j + v j / (n : ℝ)
  obtain ⟨p,hp⟩ := ha i
  have pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    (eventually_ge_atTop 1).mono fun n hn => by exact_mod_cast (show 0 < n from hn)
  have keep : ∀ᶠ n : ℕ in atTop, ∀ w ∈ E, eval (y n) w ≤ H w := by
    refine E.eventually_all.mpr fun w hw => ?_
    rcases (bound i w hw).eq_or_lt with eq|lt
    · filter_upwards [pos] with n hn
      rw [show eval (y n) w = _ from plus_eval _ _ _ n,eq]
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (active w hw eq) hn.le)
    filter_upwards [pos,large (sub_pos.mpr lt) (-eval v w)] with n hn aux
    rw [show eval (y n) w = _ from plus_eval _ _ _ n,← le_sub_iff_add_le',div_le_iff₀ hn]
    linarith
  have avoid : ∀ᶠ n : ℕ in atTop, ∀ k, k ≠ i → y n ≠ A k := by
    apply eventually_all.mpr
    intro k
    by_cases e : k = i
    · exact Eventually.of_forall fun _ h => (h e).elim
    filter_upwards [pos,large (sub_pos.mpr (hp k e)) (eval v p)] with n hn hv _ eq
    have hl := congrArg (fun x => eval x p) eq
    change eval (y n) p = _ at hl
    rw [show eval (y n) p = _ from plus_eval _ _ _ n,← eq_sub_iff_add_eq',div_eq_iff hn.ne'] at hl
    linarith
  obtain ⟨n,hn,ok,ne⟩ := (pos.and (keep.and avoid)).exists
  let B := Function.update A i (y n)
  have same (w) (hw : w ∈ E) : (∀ k, eval (B k) w ≤ H w) ∧ ∃ k, eval (B k) w = H w := by
    constructor
    · intro k
      by_cases h : k = i
      · simpa [B,h] using ok w hw
      simpa [B,h] using bound k w hw
    by_cases u : ∃ k, k ≠ i ∧ eval (A k) w = H w
    · obtain ⟨k,h,eq⟩ := u
      exact ⟨k,by simpa [B,h] using eq⟩
    obtain ⟨k,h⟩ := attain w hw
    have ki : k = i := Classical.byContradiction fun he => u ⟨k,he,h⟩
    subst k
    have win : high A i w := fun k neq => by
      rw [h]
      exact lt_of_le_of_ne (bound k w hw) (fun e => u ⟨k,neq,e⟩)
    refine ⟨i,?_⟩
    rw [show B i = y n from Function.update_self ..,show eval (y n) w = _ from plus_eval _ _ _ n,
      fixed w hw win,zero_div,add_zero,h]
  obtain ⟨k,h⟩ := det B same i
  rw [show B i = y n from Function.update_self ..] at h
  have e : k = i := Classical.byContradiction fun bad => ne k bad h
  subst k
  funext j
  have hz : A i j + v j / (n : ℝ) = A i j := congrFun h j
  have zero : v j / (n : ℝ) = 0 := by linarith
  exact (div_eq_zero_iff.mp zero).resolve_right hn.ne'

/-- A determining panel includes a strict win per row. Its tight words
separate arbitrary linear profiles at that row, i.e. have full rank. -/
theorem needed [Nonempty D] (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ))
    (attain : ∀ w ∈ E, ∃ i, eval (A i) w = H w)
    (bound : ∀ i w, w ∈ E → eval (A i) w ≤ H w)
    (ha : ∀ i, ∃ p, high A i p)
    (det : ∀ B : I → D → ℝ, (∀ w ∈ E, (∀ i, eval (B i) w ≤ H w) ∧
      ∃ i, eval (B i) w = H w) → ∀ i, ∃ j, B i = A j)
    (i : I) : (∃ w ∈ E, high A i w) ∧
      ∀ x : D → ℝ, (∀ w ∈ E, eval (A i) w = H w → eval x w = H w) → x = A i := by
  have key := tangent A H E attain bound ha det i
  constructor
  · by_contra! lose
    have h := key (fun _ => -1) (fun w _ _ => sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by norm_num))
      (fun w hw hh => (lose w hw hh).elim)
    have z : (-1 : ℝ) = 0 := congrFun h (Classical.arbitrary D)
    norm_num at z
  intro x hx
  apply sub_eq_zero.mp
  refine key _ ?_ ?_
  · intro w hw h
    rw [eval_sub,hx w hw h,h,sub_self]
  intro w hw h
  obtain ⟨k,hk⟩ := attain w hw
  have ki : k = i := Classical.byContradiction fun ne =>
    (h k ne).not_ge ((bound i w hw).trans_eq hk.symm)
  subst k
  rw [eval_sub,hx w hw hk,hk,sub_self]

end Graviterra.Capacity

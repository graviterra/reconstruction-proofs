module
public import TetraStereo.Random
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Graviterra · Variable-width bands from biased independent blocks
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

One block is the zero fibre of a uniformly random colouring with L+1
colours. Repeating an independent colouring M times realizes the full
biased block distribution by finite counting.
-/

noncomputable section
namespace Graviterra.Uniform
namespace Biased
open Fair (Sub ratio ratio_le_one extensions)
open Finset
open scoped Classical
variable {d N L M : ℕ}

abbrev Color (d L : ℕ) := Fin d → Fin (L+1)
abbrev Draw (d L M : ℕ) := Fin M → Color d L

def block (x : Color d L) := univ.filter fun j => x j = 0

def miss (L : ℕ) (A : Sub d) : Finset (Color d L) :=
  Fintype.piFinset fun i => if i ∈ A then univ.erase 0 else univ

def single (L : ℕ) (A : Sub d) (i : Fin d) : Finset (Color d L) :=
  Fintype.piFinset fun j => if j = i then {0} else if j ∈ A then univ.erase 0 else univ

def singles (L : ℕ) (A : Sub d) := A.biUnion (single L A)

lemma miss_card (A : Sub d) :
    (miss L A).card = L^A.card * (L+1)^(d-A.card) := by
  simp only [miss,Fintype.card_piFinset,apply_ite Finset.card,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,Nat.add_sub_cancel]
  rw [prod_ite]
  have x : univ.filter (fun i => i ∈ A) = A := by ext; simp
  have y : univ.filter (fun i => i ∉ A) = univ \ A := by ext; simp
  rw [x,y,prod_const,prod_const,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

lemma single_card (A : Sub d) (i) (hi : i ∈ A) :
    (single L A i).card = L^(A.card-1) * (L+1)^(d-A.card) := by
  simp only [single,Fintype.card_piFinset,apply_ite Finset.card,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,Nat.add_sub_cancel,card_singleton]
  rw [prod_ite,prod_ite,prod_const,one_pow,one_mul]
  have x : (univ.filter (fun j => ¬ j = i)).filter (fun j => j ∈ A) = A.erase i := by
    ext; simp
  have y : (univ.filter (fun j => ¬ j = i)).filter (fun j => j ∉ A) = univ \ A := by
    ext; simp; grind
  rw [x,y,prod_const,prod_const,card_erase_of_mem hi,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

lemma alone {A : Sub d} {i} (hi : i ∈ A) {x : Color d L} (h : x ∈ single L A i) :
    block x ∩ A = {i} := by
  have mem := Fintype.mem_piFinset.mp h
  ext j
  simp only [block,mem_inter,mem_filter,mem_univ,true_and,mem_singleton]
  by_cases jh : j = i
  · subst j
    have e : x i = 0 := by simpa using mem i
    simp [hi,e]
  simp only [jh,iff_false,not_and]
  intro e a
  have ne : x j ≠ 0 := by simpa [jh,a] using mem j
  exact ne e

lemma singles_card (A : Sub d) :
    (singles L A).card = A.card * (L^(A.card-1) * (L+1)^(d-A.card)) := by
  unfold singles
  rw [card_biUnion]
  · exact (sum_congr rfl (fun i hi => single_card A i hi)).trans (by simp)
  intro i hi j hj ne
  exact disjoint_left.mpr fun x hx hy =>
    ne (singleton_injective ((alone hi hx).symm.trans (alone hj hy)))

def q (L : ℕ) : ℝ := (L:ℝ) / (L+1)

lemma q_pos (p : 0 < L) : 0 < q L := by unfold q; positivity

lemma q_small (L : ℕ) : q L ≤ 1 := by
  unfold q
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem miss_ratio (L : ℕ) (A : Sub d) : ratio (miss L A) = q L ^ A.card := by
  have le : A.card ≤ d := by simpa using card_le_univ A
  simp only [ratio,miss_card,Color,Fintype.card_fun,Fintype.card_fin,q,div_pow]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,← pow_add,Nat.sub_add_cancel le]

theorem single_ratio (A : Sub d) (p : 0 < L) (n : 0 < A.card) :
    ratio (singles L A) = (A.card : ℝ) / L * q L ^ A.card := by
  have base : (singles L A).card * L = A.card * (miss L A).card := by
    rw [singles_card,miss_card,mul_assoc,mul_right_comm _ _ L,← pow_succ,Nat.sub_add_cancel n]
  rw [← miss_ratio]
  unfold ratio
  rw [div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity),← mul_assoc,
    show ((singles L A).card : ℝ)*L = A.card*(miss L A).card by exact_mod_cast base]


def avoid (M : ℕ) (E : Finset (Color d L)) : Finset (Draw d L M) :=
  Fintype.piFinset (fun _ => univ \ E)

lemma avoid_ratio (M : ℕ) (E : Finset (Color d L)) :
    ratio (avoid M E) = (1 - ratio E)^M := by
  have le : E.card ≤ (L+1)^d := by simpa [Color] using card_le_univ E
  simp only [ratio,avoid,Fintype.card_piFinset_const,Fintype.card_pi_const,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_sub le]
  rw [← div_pow,sub_div,div_self (by positivity)]

theorem exclusion (A : Sub d) (L M : ℕ) :
    ratio (univ \ avoid M (miss L A)) ≤ (M:ℝ) * q L ^ A.card := by
  have r : ratio (univ \ avoid M (miss L A)) = 1 - ratio (avoid M (miss L A)) := by
    generalize avoid M (miss L A) = S
    have nn : ((Fintype.card (Draw d L M)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [ratio,ratio,card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ S),
      sub_div,div_self nn]
  rw [r,avoid_ratio]
  have l := one_add_mul_le_pow (show -2 ≤ -ratio (miss L A) by linarith [ratio_le_one (miss L A)]) M
  rw [miss_ratio,← sub_eq_add_neg,mul_neg] at l
  rw [miss_ratio]
  linarith

theorem no_single (S : Sub d) (M : ℕ) (pos : 0 < L) (le : L < N)
    (lo : N-L ≤ S.card) (hi : S.card ≤ N) :
    ratio (avoid M (singles L S)) ≤ Real.exp (-((M:ℝ) * (((N-L:ℕ):ℝ) / L * q L ^ N))) := by
  rw [avoid_ratio]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (ratio_le_one _)) (Real.one_sub_le_exp_neg _) _).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp,single_ratio S pos (by omega),mul_neg,neg_le_neg_iff]
  have pq := q_pos pos
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (div_le_div_of_nonneg_right (Nat.cast_le.mpr lo) (Nat.cast_nonneg _))
      (pow_le_pow_of_le_one pq.le (q_small _) hi) (by positivity) (by positivity)) (Nat.cast_nonneg _)

theorem binomial (d L : ℕ) : B d L ≤ (d+1)^L := by
  have bound : ∑ i ∈ range (L+1), d^i ≤ (d+1)^L := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ,pow_succ,pow_succ,mul_add,mul_one,add_comm]
      exact Nat.add_le_add (Nat.mul_le_mul_right d (Nat.pow_le_pow_left (by omega) _)) ih
  refine le_trans ?_ bound
  refine (sum_le_sum (s := range (min d L+1)) (fun i _ => Nat.choose_le_pow d i)).trans ?_
  exact sum_le_sum_of_subset (range_mono (by omega))


def count (d N L : ℕ) : ℕ :=
  ⌈(q L ^ N)⁻¹ * (L / ((N-L:ℕ):ℝ)) * (((L+3:ℕ):ℝ) * Real.log (d+1))⌉₊

lemma q_inv (pos : 0 < L) : (q L)⁻¹ = 1 + (L : ℝ)⁻¹ := by
  unfold q
  field_simp

lemma q_inv_pow (pos : 0 < L) : (q L ^ L)⁻¹ ≤ Real.exp 1 := by
  have p : (0:ℝ) < L := Nat.cast_pos.mpr pos
  rw [← inv_pow,q_inv pos,add_comm]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
  rw [← Real.exp_natCast_mul,mul_inv_cancel₀ p.ne']

theorem cost (d : ℕ) (pos : 0 < L) (le : L < N) :
    (count d N L : ℝ) * q L ^ (N-L) ≤
      Real.exp 1 * (L / ((N-L:ℕ):ℝ)) * (((L+3:ℕ):ℝ) * Real.log (d+1)) + q L ^ (N-L) := by
  have p := q_pos pos
  have log : 0 ≤ Real.log (d+1) := Real.log_nonneg (by simp)
  unfold count
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity)).trans ?_
  rw [add_mul,one_mul,mul_right_comm _ _ (q L ^ (N-L)),mul_right_comm _ _ (q L ^ (N-L))]
  have t : (q L ^ N)⁻¹ * q L ^ (N-L) = (q L ^ L)⁻¹ := by
    rw [show q L ^ N = q L ^ (N-L) * q L ^ L by
      rw [← pow_add,Nat.sub_add_cancel le.le]]
    field_simp
  rw [t]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (q_inv_pow pos) (by positivity)) (by positivity)) _

theorem escape (d : ℕ) (pos : 0 < L) (le : L < N) :
    Real.exp (-((count d N L:ℝ) * (((N-L:ℕ):ℝ) / L * q L ^ N))) ≤
      ((d+1:ℝ) ^ (L+3))⁻¹ := by
  have p := q_pos pos
  have h : 0 < N-L := Nat.sub_pos_of_lt le
  rw [Real.exp_neg,← Real.exp_log (show 0 < (d+1:ℝ) ^ (L+3) by positivity),Real.log_pow]
  apply inv_anti₀ (Real.exp_pos _)
  rw [Real.exp_le_exp]
  unfold count
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  apply le_of_eq
  field_simp

theorem power (pos : 0 < L) (le : L ≤ N) : q L ^ (N-L) ≤ (L : ℝ) / N := by
  have p := q_pos pos
  have n := pos.trans_le le
  have t := one_add_mul_le_pow (show (-2:ℝ) ≤ (L:ℝ)⁻¹ by
    linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) L)]) (N-L)
  rw [← q_inv pos,inv_pow,Nat.cast_sub le] at t
  have one : (1:ℝ) + (N-L:ℝ) * (L:ℝ)⁻¹ = N / (L:ℝ) := by field_simp; ring
  rw [one] at t
  simpa only [inv_inv,inv_div] using inv_anti₀ (by positivity) t

theorem power_exp (N L : ℕ) :
    q L ^ (N-L) ≤ Real.exp (-(((N-L:ℕ):ℝ) / ((L:ℝ)+1))) := by
  have id : q L = 1 - ((L:ℝ)+1)⁻¹ := by unfold q; field_simp; ring
  rw [div_eq_mul_inv,← mul_neg,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by unfold q; positivity) (id.trans_le (Real.one_sub_le_exp_neg _)) _


def bad (N L M : ℕ) (A : Sub d) :=
  (univ \ avoid M (miss L A)) ∪ (extensions N A).biUnion (fun S => avoid M (singles L S))

def loss (d N L : ℕ) : ℝ :=
  Real.exp 1 * (L / ((N-L:ℕ):ℝ)) * (((L+3:ℕ):ℝ) * Real.log (d+1)) +
    q L ^ (N-L) + ((d+1:ℝ)^3)⁻¹

set_option maxHeartbeats 600000 in
theorem loss_bound (A : Sub d) (pos : 0 < L) (le : L < N) (lo : N-L ≤ A.card) :
    ratio (bad N L (count d N L) A) ≤ loss d N L := by
  let M := count d N L
  let r := ((d+1:ℝ) ^ (L+3))⁻¹
  have part (U V : Finset (Draw d L M)) : ratio (U ∪ V) ≤ ratio U + ratio V := by
    simp only [ratio,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le U V) (Nat.cast_nonneg _)
  unfold bad loss
  refine (part (univ \ avoid M (miss L A))
    ((extensions N A).biUnion (fun S => avoid M (singles L S)))).trans (add_le_add ?_ ?_)
  · refine (exclusion A L M).trans (le_trans ?_ (cost d pos le))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (q_pos pos).le (q_small _) lo)
      (Nat.cast_nonneg _)
  have bd : ((extensions N A).card:ℝ) ≤ (d+1:ℝ)^L := by
    exact_mod_cast (Fair.ext_bound A lo).trans (binomial d L)
  refine le_trans (Fair.union_bound (extensions N A) (fun S => avoid M (singles L S)) r ?_) ?_
  · intro S hs
    obtain ⟨sub,hi⟩ := (mem_filter.mp hs).2
    exact (no_single S M pos le (lo.trans (card_le_card sub)) hi).trans (escape d pos le)
  refine (mul_le_mul_of_nonneg_right bd (show 0 ≤ r by unfold r; positivity)).trans_eq ?_
  unfold r
  rw [pow_add]
  field_simp

set_option maxHeartbeats 600000 in
theorem explicit (pos : 0 < L) (small : 2*L < N) (early : N < d) :
    loss d N L ≤ 26 * (L:ℝ)^2 * Real.log (d+1) / N := by
  have lp : (1:ℝ) ≤ L := by exact_mod_cast pos
  have np : 0 < N := by omega
  have hs : 2*(L:ℝ) < N := by exact_mod_cast small
  have d3 : (3:ℝ) ≤ d+1 := by exact_mod_cast (show 3 ≤ d+1 by omega)
  have lg : 1 ≤ Real.log (d+1) := by
    rw [← Real.exp_le_exp,Real.exp_log (by positivity)]
    exact Real.exp_one_lt_three.le.trans d3
  have lg0 : 0 ≤ Real.log (d+1) := by linarith
  have term : (L:ℝ) ≤ (L:ℝ)^2 * Real.log (d+1) := by
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) lg)
    nlinarith
  have first : Real.exp 1 * (L / ((N-L:ℕ):ℝ)) * (((L+3:ℕ):ℝ) * Real.log (d+1)) ≤
      24 * (L:ℝ)^2 * Real.log (d+1) / N := by
    have gap : 0 < (N-L:ℝ) := by linarith
    have lf : (L:ℝ) / (N-L:ℝ) ≤ 2 * L / (N:ℝ) := by
      rw [div_le_div_iff₀ gap (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg (α := ℝ) L)]
    have big : ((L+3:ℕ):ℝ) ≤ 4*(L:ℝ) := by push_cast; linarith
    rw [Nat.cast_sub (show L ≤ N by omega)]
    refine le_trans (mul_le_mul (mul_le_mul Real.exp_one_lt_three.le lf
      (by positivity) (by norm_num)) (mul_le_mul_of_nonneg_right big lg0) (by positivity)
      (by positivity)) ?_
    exact le_of_eq (by ring)
  have last : ((d+1:ℝ)^3)⁻¹ ≤ (L:ℝ) / N := by
    rw [← one_div]
    refine div_le_div₀ (by positivity) lp (by positivity) ?_
    exact le_trans (show (N:ℝ) ≤ d+1 by exact_mod_cast (show N ≤ d+1 by omega))
      (le_self_pow₀ (by linarith) (by decide))
  have each := div_le_div_of_nonneg_right term (Nat.cast_nonneg (α := ℝ) N)
  unfold loss
  refine le_trans (add_le_add (add_le_add first ((power pos (by omega)).trans each)) (last.trans each)) ?_
  exact le_of_eq (by ring)


/-- One collection of at most the prescribed number of blocks works
simultaneously for all retained supports and their affordable extensions. -/
theorem retain (F : Finset (Sub d)) (band : ∀ A ∈ F, N-L ≤ A.card ∧ A.card ≤ N)
    (pos : 0 < L) (small : 2*L < N) (early : N < d) :
    ∃ G ⊆ F, ∃ U : Finset (Sub d), U.card ≤ count d N L ∧
      (∀ A ∈ G, ∀ b ∈ U, (b ∩ A).Nonempty) ∧
      (∀ A ∈ G, ∀ S, A ⊆ S → S.card ≤ N → ∃ b ∈ U, (b ∩ S).card = 1) ∧
      (1-loss d N L) * F.card ≤ (G.card : ℝ) ∧
      (1 - 26 * (L:ℝ)^2 * Real.log (d+1) / N) * F.card ≤ (G.card : ℝ) := by
  let M := count d N L
  obtain ⟨f,h⟩ := Fair.averaging F (bad N L M) (loss d N L)
    (fun A hA => loss_bound A pos (by omega) (band A hA).1)
  let G := F.filter fun A => f ∉ bad N L M A
  let U := univ.image (fun i => block (f i))
  refine ⟨G,filter_subset _ _,U,card_image_le.trans (by simp [M]),?_,?_,h,?_⟩
  · intro A hA b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    have safe : f ∈ avoid M (miss L A) := by
      by_contra out
      exact (mem_filter.mp hA).2 (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,out⟩))
    have req := (mem_sdiff.mp (Fintype.mem_piFinset.mp safe i)).2
    by_contra empty
    apply req
    refine Fintype.mem_piFinset.mpr ?_
    intro j
    by_cases mem : j ∈ A
    · rw [ite_eq_left mem]
      exact mem_erase.mpr ⟨fun e => empty
        ⟨j,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,mem⟩⟩,mem_univ _⟩
    exact (ite_eq_right mem).symm ▸ mem_univ _
  · intro A hA S sub sz
    have denied : f ∉ avoid M (singles L S) := by
      intro mem
      exact (mem_filter.mp hA).2 (mem_union_right _ (mem_biUnion.mpr
        ⟨S,mem_filter.mpr ⟨mem_univ _,sub,sz⟩,mem⟩))
    by_contra! fail
    apply denied
    refine Fintype.mem_piFinset.mpr fun i => mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro u
    obtain ⟨j,hj,t⟩ := mem_biUnion.mp u
    exact fail (block (f i)) (mem_image_of_mem _ (mem_univ i))
      (card_eq_one.mpr ⟨j,alone hj t⟩)
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (explicit pos small early) _) (Nat.cast_nonneg _)) h

theorem lower (F : Finset (Sub d)) (band : ∀ A ∈ F, N-L ≤ A.card ∧ A.card ≤ N)
    (pos : 0 < L) (small : 2*L < N) (lt : N < d) :
    (1-loss d N L) * F.card ≤ J d N ∧
    (1 - 26 * (L:ℝ)^2 * Real.log (d+1) / N) * F.card ≤ J d N := by
  obtain ⟨G,sub,U,_,hit,single,h,h'⟩ := retain F band pos small lt
  have res := blocks (F := G) L small (fun A hA => band A (sub hA)) U hit single
  rw [Fintype.card_fin,← early d N lt] at res
  exact ⟨h.trans (Nat.cast_le.mpr res),h'.trans (Nat.cast_le.mpr res)⟩

theorem full_band (pos : 0 < L) (small : 2*L < N) (lt : N < d) :
    (1 - 26 * (L:ℝ)^2 * Real.log (d+1) / N) *
      ((B d N : ℝ) - B d (N-L-1)) ≤ J d N := by
  let F := Cube.layers d N \ Cube.layers d (N-L-1)
  have band : ∀ A ∈ F, N-L ≤ A.card ∧ A.card ≤ N := by
    intro A hA
    simp only [F,mem_sdiff,Cube.mem_layers] at hA
    omega
  have sub : Cube.layers d (N-L-1) ⊆ Cube.layers d N := by
    intro A hA
    exact (Cube.mem_layers _).mpr (((Cube.mem_layers _).mp hA).trans (by omega))
  have size : (F.card : ℝ) = (B d N : ℝ) - B d (N-L-1) := by
    unfold F
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),Cube.size_layers,Cube.size_layers]
  rw [← size]
  exact (lower F band pos small lt).2

theorem miss_iff (A : Sub d) (x : Color d L) :
    x ∈ miss L A ↔ ¬ (block x ∩ A).Nonempty := by
  constructor
  · intro h
    rintro ⟨j,hj⟩
    obtain ⟨e,a⟩ := mem_inter.mp hj
    have ne : x j ≠ 0 := by simpa [a] using Fintype.mem_piFinset.mp h j
    exact ne (mem_filter.mp e).2
  intro empty
  refine Fintype.mem_piFinset.mpr ?_
  intro j
  by_cases mem : j ∈ A
  · rw [ite_eq_left mem]
    exact mem_erase.mpr ⟨fun e => empty
      ⟨j,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,mem⟩⟩,mem_univ _⟩
  exact (ite_eq_right mem).symm ▸ mem_univ _

theorem singles_iff (A : Sub d) (x : Color d L) :
    x ∈ singles L A ↔ (block x ∩ A).card = 1 := by
  constructor
  · intro h
    obtain ⟨j,hj,t⟩ := mem_biUnion.mp h
    exact card_eq_one.mpr ⟨j,alone hj t⟩
  intro h
  obtain ⟨i,he⟩ := card_eq_one.mp h
  have t : i ∈ block x ∩ A := by rw [he]; simp
  obtain ⟨b,a⟩ := mem_inter.mp t
  refine mem_biUnion.mpr ⟨i,a,Fintype.mem_piFinset.mpr ?_⟩
  intro j
  by_cases ji : j = i
  · subst j
    simp [(mem_filter.mp b).2]
  rw [ite_eq_right ji]
  by_cases mem : j ∈ A
  · rw [ite_eq_left mem]
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro e
    have z : j ∈ block x ∩ A := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,mem⟩
    rw [he] at z
    exact ji (mem_singleton.mp z)
  exact (ite_eq_right mem).symm ▸ mem_univ _

theorem singleton_probability (A : Sub d) (p : 0 < L) (n : 0 < A.card) :
    ratio (singles L A) = (A.card : ℝ) * (1 / (L+1:ℝ)) * q L ^ (A.card-1) := by
  rw [single_ratio A p n,show q L ^ A.card = q L ^ (A.card-1) * q L by
    rw [← pow_succ,Nat.sub_add_cancel n]]
  unfold q
  field_simp

end Biased
end Graviterra.Uniform

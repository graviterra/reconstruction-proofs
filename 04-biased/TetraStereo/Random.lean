module
public import TetraStereo.Band
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-!
# Graviterra · Selecting supports by independent fair blocks
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A fixed-width band suffices for each fixed relative error away from
the middle layer. Equally likely subsets make the finite counts exact.
-/

noncomputable section
namespace Graviterra.Uniform
namespace Fair
open Finset
open scoped Classical

variable {d N L M : ℕ}

abbrev Sub (d : ℕ) := Finset (Fin d)
abbrev Draw (d M : ℕ) := Fin M → Sub d

def miss (A : Sub d) := (univ \ A).powerset

def singles (A : Sub d) : Finset (Sub d) :=
  (A ×ˢ miss A).image (fun p => insert p.1 p.2)

def avoid (M : ℕ) (E : Finset (Sub d)) : Finset (Draw d M) :=
  Fintype.piFinset (fun _ => univ \ E)

def ratio {X : Type} [Fintype X] (S : Finset X) : ℝ :=
  (S.card : ℝ) / Fintype.card X

lemma ratio_card {X : Type} [Fintype X] [Nonempty X] (S : Finset X) :
    ratio S * Fintype.card X = S.card :=
  div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_pos.ne')

lemma miss_card (A : Sub d) : (miss A).card = 2^(d-A.card) := by
  simp [miss,card_sdiff_of_subset (subset_univ _)]

lemma trim {A W : Sub d} (h : W ∈ miss A) {i : Fin d} (hi : i ∈ A) :
    insert i W ∩ A = {i} := by
  ext j
  rw [mem_inter,mem_insert,mem_singleton]
  exact ⟨fun ⟨u,v⟩ => u.resolve_right (fun t => (mem_sdiff.mp (mem_powerset.mp h t)).2 v),
    fun e => ⟨Or.inl e,e.symm ▸ hi⟩⟩

lemma unique (A W : Sub d) (h : W ∈ singles A) : (W ∩ A).card = 1 := by
  obtain ⟨⟨i,U⟩,mem,rfl⟩ := mem_image.mp h
  obtain ⟨hi,hU⟩ := mem_product.mp mem
  exact card_eq_one.mpr ⟨i,trim hU hi⟩

lemma singles_card (A : Sub d) : (singles A).card = A.card * 2^(d-A.card) := by
  unfold singles
  rw [card_image_of_injOn,card_product,miss_card]
  rintro ⟨i,S⟩ hi ⟨j,T⟩ hj e
  obtain ⟨ia,sm⟩ := mem_product.mp hi
  obtain ⟨ja,tm⟩ := mem_product.mp hj
  change insert i S = insert j T at e
  have ij : i = j := by
    have x : ({i} : Sub d) = {j} := (trim sm ia).symm.trans
      ((congrArg (fun z => z ∩ A) e).trans (trim tm ja))
    exact singleton_injective x
  subst j
  have ns : i ∉ S := fun h => (mem_sdiff.mp (mem_powerset.mp sm h)).2 ia
  have nt : i ∉ T := fun h => (mem_sdiff.mp (mem_powerset.mp tm h)).2 ia
  exact Prod.ext rfl (by simpa [ns,nt] using congrArg (fun z => z.erase i) e)

lemma avoid_ratio (M : ℕ) (E : Finset (Sub d)) :
    ratio (avoid M E) = (1 - ratio E)^M := by
  have sub : E.card ≤ 2^d := by simpa [Sub] using card_le_univ E
  have p : (0:ℝ) < 2^d := by positivity
  simp only [ratio,avoid,Fintype.card_piFinset_const,Fintype.card_pi_const,
    card_sdiff_of_subset (subset_univ _),card_univ]
  simp only [Sub,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_sub sub]
  rw [← div_pow,sub_div,div_self p.ne']

lemma ratio_le_one {X : Type} [Fintype X] [Nonempty X] (S : Finset X) : ratio S ≤ 1 := by
  exact (div_le_one (by exact_mod_cast Fintype.card_pos (α := X))).mpr
    (by exact_mod_cast card_le_univ S)

lemma miss_ratio (A : Sub d) : ratio (miss A) = 1 / (2:ℝ)^A.card := by
  have le : A.card ≤ d := by simpa using card_le_univ A
  rw [ratio,miss_card,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel le,one_mul]

lemma single_ratio (A : Sub d) : ratio (singles A) = (A.card : ℝ) / (2:ℝ)^A.card := by
  rw [ratio,singles_card,Nat.cast_mul,mul_div_assoc,
    show ((2^(d-A.card) : ℕ) : ℝ) / Fintype.card (Sub d) = 1 / (2:ℝ)^A.card by
      rw [← miss_card]; exact miss_ratio A]
  ring

lemma exclusion (A : Sub d) (M : ℕ) :
    ratio (univ \ avoid M (miss A)) ≤ (M:ℝ) / (2:ℝ)^A.card := by
  have r : ratio (univ \ avoid M (miss A)) = 1 - ratio (avoid M (miss A)) := by
    generalize avoid M (miss A) = S
    have nn : ((Fintype.card (Draw d M)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [ratio,ratio,card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ S),
      sub_div,div_self nn]
  rw [r,avoid_ratio]
  have l := one_add_mul_le_pow (show -2 ≤ -ratio (miss A) by linarith [ratio_le_one (miss A)]) M
  rw [miss_ratio,← sub_eq_add_neg] at l
  rw [miss_ratio]
  rw [mul_neg,← mul_div_assoc,mul_one] at l
  linarith

lemma no_single (S : Sub d) (M : ℕ) (lo : N-L ≤ S.card) (hi : S.card ≤ N) :
    ratio (avoid M (singles S)) ≤ Real.exp (-((M:ℝ) * (N-L:ℕ) / (2:ℝ)^N)) := by
  rw [avoid_ratio]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (ratio_le_one _)) (Real.one_sub_le_exp_neg _) _).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp,single_ratio]
  have l := div_le_div₀ (Nat.cast_nonneg S.card) (show ((N-L : ℕ) : ℝ) ≤ S.card by exact_mod_cast lo)
    (by positivity) (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hi)
  rw [mul_neg,neg_le_neg_iff,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)

def extensions (N : ℕ) (A : Sub d) := univ.filter (fun S : Sub d => A ⊆ S ∧ S.card ≤ N)

lemma ext_bound (A : Sub d) (lo : N-L ≤ A.card) : (extensions N A).card ≤ B d L := by
  rw [← Cube.size_layers]
  refine (card_le_card (t := (Cube.layers d L).image (fun z => A ∪ z)) ?_).trans card_image_le
  intro S h
  obtain ⟨sub,hi⟩ := (mem_filter.mp h).2
  refine mem_image.mpr ⟨S \ A,(Cube.mem_layers _).mpr ?_,?_⟩
  · rw [card_sdiff_of_subset sub]; omega
  exact union_sdiff_of_subset sub

lemma union_bound {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq X] (s : Finset Y)
    (f : Y → Finset X) (r : ℝ) (bound : ∀ y ∈ s, ratio (f y) ≤ r) :
    ratio (s.biUnion f) ≤ s.card * r := by
  have n : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_right _ n
  rw [ratio_card,mul_assoc]
  calc
    _ ≤ ∑ y ∈ s, ((f y).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _y ∈ s, r * (Fintype.card X : ℝ) := by
      apply sum_le_sum
      intro y hy
      rw [← ratio_card]
      exact mul_le_mul_of_nonneg_right (bound y hy) n.le
    _ = _ := by simp

def bad (N M : ℕ) (A : Sub d) :=
  (univ \ avoid M (miss A)) ∪ (extensions N A).biUnion (fun S => avoid M (singles S))

def loss (d N L M : ℕ) : ℝ :=
  (M:ℝ) / 2^(N-L) + (B d L : ℝ) * Real.exp (-((M:ℝ) * (N-L:ℕ) / 2^N))

set_option maxHeartbeats 600000 in
theorem loss_bound (A : Sub d) (lo : N-L ≤ A.card) :
    ratio (bad N M A) ≤ loss d N L M := by
  have part (U V : Finset (Draw d M)) : ratio (U ∪ V) ≤ ratio U + ratio V := by
    simp only [ratio,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le U V) (Nat.cast_nonneg _)
  unfold bad loss
  refine (part (univ \ avoid M (miss A)) ((extensions N A).biUnion (fun S => avoid M (singles S)))).trans (add_le_add ((exclusion A M).trans ?_) ?_)
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) lo)
  refine le_trans (union_bound (extensions N A) (fun S => avoid M (singles S)) (Real.exp (-((M:ℝ) * (N-L:ℕ) / 2^N))) ?_) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (ext_bound A lo)) (Real.exp_pos _).le)
  intro S hs
  obtain ⟨sub,hi⟩ := (mem_filter.mp hs).2
  exact no_single S M (lo.trans (card_le_card sub)) hi

lemma averaging {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq X] (F : Finset Y)
    (E : Y → Finset X) (r : ℝ) (h : ∀ y ∈ F, ratio (E y) ≤ r) :
    ∃ x, (1-r) * F.card ≤ ((F.filter (fun y => x ∉ E y)).card : ℝ) := by
  let n : ℝ := Fintype.card X
  have pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have le (y) (hy : y ∈ F) :
      (1-r) * n ≤ ∑ x : X, (if x ∉ E y then (1 : ℝ) else 0) := by
    have h1 : (E y).card ≤ Fintype.card X := card_le_univ _
    have h2 : ((E y).card : ℝ) ≤ r*n := (ratio_card _).symm.trans_le
      (mul_le_mul_of_nonneg_right (h y hy) pos.le)
    rw [sum_boole,show univ.filter (fun x => x ∉ E y) = univ \ E y by ext x; simp,
      card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub h1]
    unfold n at *
    linarith
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty (univ_nonempty (α := X)) (fun x _ => bad x)
  have weak := sum_le_sum le
  rw [sum_comm] at weak
  simp only [sum_boole] at weak
  have chain := weak.trans_lt strict
  simp only [sum_const,card_univ,nsmul_eq_mul,n] at chain
  linarith

theorem retain (F : Finset (Sub d)) (band : ∀ A ∈ F, N-L ≤ A.card ∧ A.card ≤ N)
    (small : 2*L < N) (M : ℕ) :
    (1-loss d N L M) * F.card ≤ H d N := by
  obtain ⟨f,h⟩ := averaging F (bad N M) (loss d N L M)
    (fun A hA => loss_bound A (band A hA).1)
  let G := F.filter fun A => f ∉ bad N M A
  let U := univ.image f
  have bw (A) (hA : A ∈ G) := band A (mem_filter.mp hA).1
  have touch (A) (hA : A ∈ G) (b) (hb : b ∈ U) : (b ∩ A).Nonempty := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    have safe : f ∈ avoid M (miss A) := by
      by_contra out
      exact (mem_filter.mp hA).2 (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,out⟩))
    have req := (mem_sdiff.mp (Fintype.mem_piFinset.mp safe i)).2
    by_contra empty
    apply req
    exact mem_powerset.mpr fun x hx => mem_sdiff.mpr
      ⟨mem_univ _,fun hy => empty ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩⟩
  have single (A) (hA : A ∈ G) (S : Sub d) (sub : A ⊆ S) (sz : S.card ≤ N) :
      ∃ b ∈ U, (b ∩ S).card = 1 := by
    have denied : f ∉ avoid M (singles S) := by
      intro mem
      exact (mem_filter.mp hA).2 (mem_union_right _ (mem_biUnion.mpr
        ⟨S,mem_filter.mpr ⟨mem_univ _,sub,sz⟩,mem⟩))
    by_contra! fail
    apply denied
    exact Fintype.mem_piFinset.mpr fun i => mem_sdiff.mpr
      ⟨mem_univ _,fun u => fail (f i) (mem_image_of_mem _ (mem_univ i)) (unique S _ u)⟩
  have res := blocks L small bw U touch single
  rw [Fintype.card_fin] at res
  exact h.trans (Nat.cast_le.mpr res)

lemma size_bound (d L : ℕ) (pos : 1 ≤ d) : B d L ≤ (L+1)*d^L := by
  calc
    _ ≤ ∑ _i ∈ range (min d L + 1), d^L := by
      apply sum_le_sum
      intro i hi
      have le : i ≤ L := (Nat.le_of_lt_succ (mem_range.mp hi)).trans (min_le_right _ _)
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right pos le)
    _ ≤ _ := by
      rw [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)

lemma fixed_loss (d N L C : ℕ) (enough : L+C ≤ N) :
    loss d N L (2^(N-(L+C))) =
      1 / 2^C + (B d L : ℝ) * Real.exp (-(((N-L:ℕ):ℝ) / 2^(L+C))) := by
  unfold loss
  push_cast
  have he : (2:ℝ)^(N-L) = 2^(N-(L+C))*2^C := by rw [← pow_add]; congr 1; omega
  have hf : (2:ℝ)^N = 2^(N-(L+C))*2^(L+C) := by rw [← pow_add,Nat.sub_add_cancel enough]
  rw [he,hf]
  congr 1
  · field_simp
  congr 3
  field_simp

end Fair

open Fair Finset

/-- A finite lower bound with a free fixed-width band and a free
integer slack C. The first term bounds missed supports. -/
theorem random_band (d N L C : ℕ) (small : 2*L < N) (large : L+C ≤ N)
    (earlyBudget : N < d) :
    (1 - (1 / 2^C + (B d L : ℝ) * Real.exp (-(((N-L:ℕ):ℝ) / 2^(L+C))))) *
      ((B d N : ℝ) - B d (N-L)) ≤ J d N := by
  let F := Cube.layers d N \ Cube.layers d (N-L)
  have band : ∀ A ∈ F, N-L ≤ A.card ∧ A.card ≤ N := by
    intro A hA
    simp only [F,mem_sdiff,Cube.mem_layers] at hA
    omega
  have sub : Cube.layers d (N-L) ⊆ Cube.layers d N := by
    intro A hA
    exact (Cube.mem_layers _).mpr (((Cube.mem_layers _).mp hA).trans (Nat.sub_le N L))
  have size : (F.card : ℝ) = (B d N : ℝ) - B d (N-L) := by
    unfold F
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),Cube.size_layers,Cube.size_layers]
  have h := retain F band small (2^(N-(L+C)))
  rw [fixed_loss d N L C large,size] at h
  rw [early d N earlyBudget]
  exact h

end Graviterra.Uniform

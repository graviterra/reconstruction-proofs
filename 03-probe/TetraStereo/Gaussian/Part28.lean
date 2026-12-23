module

public import TetraStereo.Gaussian.Part19
public import TetraStereo.Gaussian.Part21
public import TetraStereo.Gaussian.Part27

@[expose] public section

section HatArithmeticLimit

/-!
# Graviterra — the scalar test survives the arithmetic limit

Choose the best scalar and a witnessing commutator independently at
each depth. The additive error vanishes when depths tend to infinity,
without a lower growth assumption on the free module ranks.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Set Filter Function
open scoped Topology

variable {A : Type} [AddCommGroup A] [Fintype A] [Nontrivial A] {n : ℕ}

def excess (A : Type) (n : ℕ) : ℝ := Real.log ((n:ℝ)+1) / Real.log (Nat.card A)

theorem alphabet_bound (f : Free n A) : (n:ℝ) * Real.log 2 ≤ Real.log (Nat.card A) := by
  obtain ⟨I,_,⟨e⟩⟩ := f
  have hI : Nonempty I := by
    by_contra! h
    obtain ⟨x,y,hne⟩ := exists_pair_ne A
    exact hne (e.injective (funext fun i => isEmptyElim i))
  let g : RingAt n → A := fun a => e.symm (fun _ => a)
  have hg : Injective g := fun _ _ he => congrFun (e.symm.injective he) hI.some
  have hc := Nat.card_le_card_of_injective _ hg
  rw [Nat.card_zmod] at hc
  have ht : (2:ℝ)^n ≤ Nat.card A := by exact_mod_cast hc
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) ht

theorem finite_estimate (f : Free n A) (B : AddMonoid.End A) :
    ∃ (a : ℤ) (C : AddMonoid.End A),
      size A (B - (a : AddMonoid.End A)).range ≤ size A (comm B C).range + excess A n := by
  let _ := finite_ends A
  let _ := Fintype.ofFinite (AddMonoid.End A)
  obtain ⟨a,ha⟩ := best_exists B
  obtain ⟨C,hC⟩ := witness f B ha
  refine ⟨a,C,?_⟩
  unfold size excess
  rw [← add_div,add_comm (Real.log _),← Real.log_mul (by positivity)
    (show (Nat.card (comm B C).range : ℝ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')]
  apply div_le_div_of_nonneg_right _ (log_pos A).le
  apply Real.log_le_log
  · exact_mod_cast Nat.card_pos
  unfold discrepancy at hC
  exact_mod_cast hC

variable {S : System} {N : ℕ → ℕ}

theorem excess_limit (d : Dyadic S N) (hn : Tendsto N (along S) atTop) :
    Tendsto (fun i => excess (S.V i) (N i)) (along S) (𝓝 0) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : Tendsto (fun i => (N i : ℝ)+1) (along S) atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have ht : Tendsto (fun i => Real.log ((N i : ℝ)+1) / ((N i : ℝ) * Real.log 2))
      (along S) (𝓝 0) := by
    apply ((Real.tendsto_pow_log_div_mul_add_atTop (Real.log 2) (-Real.log 2) 1
      h2.ne').comp hN).congr
    intro i
    simp only [comp_apply,pow_one,mul_add,mul_one,add_neg_cancel_right]
    rw [mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro i
    exact div_nonneg (Real.log_nonneg (by simp)) (log_pos _).le
  intro i
  have hi : 0 < (N i:ℝ) := by exact_mod_cast d.pos i
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by simp)) (mul_pos hi h2)
    (alphabet_bound (d.free i))

def imageRank (F : Space S → Space S) := weight (range F)

theorem limit_estimate (d : Dyadic S N) (hn : Tendsto N (along S) atTop) (B : Operators S) :
    ∃ (a : ℕ → ℤ) (C : Operators S),
      imageRank (liftEnd S B - scalarSeq S a) ≤
        imageRank (comm (liftEnd S B) (liftEnd S C)) := by
  choose a C h using fun i => finite_estimate (d.free i) (B i)
  let b : Operators S := fun i => (a i : AddMonoid.End (S.V i))
  have he := le_of_tendsto_of_tendsto' (image_limit S (B-b))
    ((image_limit S (B*C-C*B)).add (excess_limit d hn)) h
  rw [add_zero,map_sub,map_sub,map_mul,map_mul] at he
  exact ⟨a,C,he⟩

theorem integral_scalar (d : Dyadic S N) (hn : Tendsto N (along S) atTop) (B : Operators S)
    (hb : ∀ C : Operators S, liftEnd S B * liftEnd S C = liftEnd S C * liftEnd S B) :
    ∃ a : ℕ → ℤ, liftEnd S B = scalarSeq S a := by
  choose a C h using fun i => finite_estimate (d.free i) (B i)
  have he : liftEnd S (B*C-C*B) = 0 := by rw [map_sub,map_mul,map_mul,hb,sub_self]
  have ht := ((liftEnd_zero_iff S _).mp he).add (excess_limit d hn)
  rw [zero_add] at ht
  refine ⟨a,(liftEnd_eq_iff S B (fun i => (a i : AddMonoid.End (S.V i)))).mpr ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => size_nonneg _ _) h

#print axioms finite_estimate
#print axioms excess_limit
#print axioms limit_estimate
#print axioms integral_scalar

end Graviterra.Hat.Arithmetic

end
end HatArithmeticLimit

section HatArithmeticCenter

/-!
# Graviterra — all central graphs are scalar fractions

On the actual function-space realization, the arithmetic center is exactly
the scalar fractions with sublinear powers of two as denominators. This
includes an equivalent test by preservation of all arithmetic predicates
and the corresponding setwise statement for central units.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Function Set Filter

variable {S : System} {N : ℕ → ℕ}

def Fraction (N : ℕ → ℕ) (T : Space S → Space S) : Prop :=
  ∃ (j : ℕ → ℕ) (a : ℕ → ℤ), Slow S N j ∧
    ∀ x, scalarSeq S (digits j) (T x) = scalarSeq S a x

def IsCentral (T : Space S → Space S) : Prop :=
  HasGraph T ∧ ∀ F : Space S → Space S, HasGraph F → ∀ x, T (F x) = F (T x)

def Preserves (T : Space S → Space S) : Prop :=
  ∀ {I : Type} [Fintype I] (P : Label S I) (x : I → Space S), x ∈ hat P → T ∘ x ∈ hat P

def Fixes (T : Space S → Space S) : Prop :=
  ∀ {I : Type} [Fintype I] (P : Label S I), (fun x => T ∘ x) '' hat P = hat P

theorem Preserves.commutes {T : Space S → Space S} (h : Preserves T)
    (F : Space S → Space S) (hf : HasGraph F) (x : Space S) : T (F x) = F (T x) := by
  obtain ⟨P,hP⟩ := hf
  have v := h P
  rw [hP] at v
  exact Eq.symm (v (fun i => cond i (F x) x) rfl)

theorem scalar_iff (a : ℕ → ℤ) (hi : Injective (scalarSeq S a))
    {I : Type} [Fintype I] (P : Label S I) (x : I → Space S) :
    scalarSeq S a ∘ x ∈ hat P ↔ x ∈ hat P :=
  keep_iff_of_injective S (fun i => (a i : AddMonoid.End (S.V i))) P hi
    (scalarSeq_preserve S a ⟨P,rfl⟩) x

theorem Fraction.named (d : Dyadic S N) {T : Space S → Space S} (h : Fraction N T) :
    HasGraph T := by
  obtain ⟨j,a,hj,ha⟩ := h
  exact (graph_iff d T).mpr ⟨j,fun i => (a i : AddMonoid.End (S.V i)),hj,ha⟩

theorem Fraction.preserves (d : Dyadic S N) {T : Space S → Space S} (h : Fraction N T) :
    Preserves T := by
  obtain ⟨j,a,hj,ha⟩ := h
  intro I _ P x hx
  apply (scalar_iff _ (slow_bijective d hj).1 P _).mp
  rw [show scalarSeq S (digits j) ∘ T ∘ x = scalarSeq S a ∘ x from funext fun i => ha (x i)]
  exact scalarSeq_preserve S a ⟨P,rfl⟩ x hx

theorem central_iff (d : Dyadic S N) (hn : Tendsto N (along S) atTop) (T : Space S → Space S) :
    IsCentral T ↔ Fraction N T := by
  constructor
  · rintro ⟨ht,hc⟩
    obtain ⟨j,B,hj,hb⟩ := clear d ht
    have he (C : Operators S) : liftEnd S B * liftEnd S C = liftEnd S C * liftEnd S B := by
      apply AddMonoidHom.ext
      intro x
      change liftEnd S B (liftEnd S C x) = liftEnd S C (liftEnd S B x)
      rw [← hb,← hb,hc _ (named_graph S C),scalarSeq_commute S _ (named_graph S C)]
    obtain ⟨a,ha⟩ := integral_scalar d hn B he
    exact ⟨j,a,hj,fun x => (hb x).trans (DFunLike.congr_fun ha x)⟩
  intro h
  exact ⟨h.named d,Preserves.commutes (h.preserves d)⟩

theorem central_preservation (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    (T : Space S → Space S) : IsCentral T ↔ HasGraph T ∧ Preserves T :=
  ⟨fun h => ⟨h.1,((central_iff d hn T).mp h).preserves d⟩,
    fun h => ⟨h.1,Preserves.commutes h.2⟩⟩

theorem fixed_iff (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    (T : Space S → Space S) : HasGraph T ∧ Fixes T ↔ IsCentral T ∧ Bijective T := by
  constructor
  · rintro ⟨ht,hf⟩
    have hc : IsCentral T := (central_preservation d hn _).mpr ⟨ht,by
      intro I _ P x hx
      exact (hf P).subset (mem_image_of_mem _ hx)⟩
    have hs : Surjective T := by
      intro y
      have he := hf (⊤ : Label S Unit)
      rw [hat_top] at he
      obtain ⟨x,_,hx⟩ := he.symm.subset (mem_univ (fun _ : Unit => y))
      exact ⟨x (),congrFun hx ()⟩
    obtain ⟨j,B,hj,hb⟩ := clear d ht
    have he : ⇑(liftEnd S B) = scalarSeq S (digits j) ∘ T := (funext hb).symm
    have hsur : Surjective (liftEnd S B) := he.symm ▸ (slow_bijective d hj).2.comp hs
    exact ⟨hc,fun x y h => (liftEnd_surjective_iff S B).mp hsur
      ((hb x).symm.trans ((congrArg _ h).trans (hb y))),hs⟩
  rintro ⟨hc,hi,hs⟩
  refine ⟨hc.1,?_⟩
  obtain ⟨j,a,hj,ha⟩ := (central_iff d hn T).mp hc
  have hin : Injective (scalarSeq S a) := by
    intro x y h
    exact hi ((slow_bijective d hj).1 ((ha x).trans (h.trans (ha y).symm)))
  intro I _ P
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ((central_preservation d hn _).mp hc).2 P x hx
  intro y hy
  choose x hx using fun i => hs (y i)
  refine ⟨x,(scalar_iff a hin P x).mp ?_,funext hx⟩
  have he : scalarSeq S a ∘ x = scalarSeq S (digits j) ∘ y :=
    funext fun i => (ha (x i)).symm.trans (congrArg _ (hx i))
  rw [he]
  exact scalarSeq_preserve S _ ⟨P,rfl⟩ y hy

#print axioms Fraction.preserves
#print axioms central_iff
#print axioms central_preservation
#print axioms fixed_iff

end Graviterra.Hat.Arithmetic

end
end HatArithmeticCenter

section HatArithmeticDistance

/-!
# Graviterra — two-sided distance to the arithmetic center

For every arithmetic graph T there are a central graph Z and a single
lifted stage map C with rank(T-Z) ≤ rank([T,C]). Every arithmetic graph U
and every central graph Y satisfy rank([T,U]) ≤ 2 rank(T-Y).
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Set Filter Function
open scoped Topology

variable {S : System} {N : ℕ → ℕ}

def distance (T Z : Space S → Space S) := imageRank (fun x => T x - Z x)

def bracketRank (T U : Space S → Space S) := imageRank (fun x => T (U x) - U (T x))

theorem changeInput {T F G : Space S → Space S} (h : Surjective T)
    (he : ∀ x, F (T x) = G x) : imageRank F = imageRank G :=
  congrArg weight ((h.range_comp F).symm.trans (congrArg range (funext he)))

lemma right_clear {T : Space S → Space S} (ht : HasGraph T)
    {a : ℕ → ℤ} {F : Space S → Space S}
    (he : ∀ x, scalarSeq S a (T x) = F x) (x : Space S) : T (scalarSeq S a x) = F x :=
  (scalarSeq_commute S a ht x).symm.trans (he x)

theorem upper (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    {T : Space S → Space S} (ht : HasGraph T) :
    ∃ Z : Space S → Space S, IsCentral Z ∧
      ∃ C : Operators S, distance T Z ≤ bracketRank T (liftEnd S C) := by
  obtain ⟨j,B,hj,hb⟩ := clear d ht
  obtain ⟨a,C,hc⟩ := limit_estimate d hn B
  let s := scalarSeq S (digits j)
  have hs : Bijective s := slow_bijective d hj
  let Z := invFun s ∘ scalarSeq S a
  have hz : ∀ x, s (Z x) = scalarSeq S a x := fun x => invFun_eq (hs.2 _)
  have hcZ := (central_iff d hn Z).mpr ⟨j,a,hj,hz⟩
  refine ⟨Z,hcZ,C,?_⟩
  have he : distance T Z = imageRank (liftEnd S B - scalarSeq S a) := by
    apply changeInput hs.2
    intro x
    change T (s x) - Z (s x) = liftEnd S B x - scalarSeq S a x
    exact congrArg₂ (· - ·) (right_clear ht hb x) (right_clear hcZ.1 hz x)
  have he' : bracketRank T (liftEnd S C) = imageRank (comm (liftEnd S B) (liftEnd S C)) := by
    apply changeInput hs.2
    intro x
    change T (liftEnd S C (scalarSeq S (digits j) x)) -
        liftEnd S C (T (scalarSeq S (digits j) x)) =
      liftEnd S B (liftEnd S C x) - liftEnd S C (liftEnd S B x)
    rw [← scalarSeq_commute S _ (named_graph S C),right_clear ht hb,right_clear ht hb]
  rwa [he,he']

theorem comm_size {A : Type} [AddCommGroup A] [Finite A] [Nontrivial A]
    (B C : AddMonoid.End A) :
    size A (comm B C).range ≤ 2 * size A B.range := by
  let f : (comm B C).range → A := fun x => x.property.choose
  let g : (comm B C).range → B.range × B.range :=
    fun x => (⟨_,C (f x),rfl⟩,⟨_,f x,rfl⟩)
  have hg : Injective g := by
    intro x y e
    have h₁ : B (C (f x)) = B (C (f y)) := congrArg (fun z => z.1.val) e
    have h₂ : B (f x) = B (f y) := congrArg (fun z => z.2.val) e
    apply Subtype.ext
    exact x.property.choose_spec.symm.trans
      ((congrArg₂ (· - ·) h₁ (congrArg C h₂)).trans y.property.choose_spec)
  rw [two_mul,← size_prod]
  exact size_le A (Nat.card_le_card_of_injective g hg)

theorem lifted_bound (B C : Operators S) :
    imageRank (comm (liftEnd S B) (liftEnd S C)) ≤ 2 * imageRank (liftEnd S B) := by
  have he := le_of_tendsto_of_tendsto' (image_limit S (B*C-C*B))
    ((image_limit S B).const_mul 2) (fun i => comm_size (B i) (C i))
  rw [map_sub,map_mul,map_mul] at he
  exact he

theorem graph_sub (d : Dyadic S N) {T : Space S → Space S} (ht : HasGraph T)
    (x y : Space S) : T (x-y) = T x - T y := by
  obtain ⟨j,B,hj,hb⟩ := clear d ht
  apply (slow_bijective d hj).1
  rw [hb,map_sub,map_sub,hb,hb]

theorem two_inputs (d : Dyadic S N) {T Z : Space S → Space S}
    (ht : HasGraph T) (hz : HasGraph Z) :
    ∃ (a : ℕ → ℤ) (D : Operators S), Surjective (scalarSeq S a) ∧
      ∀ x, T (scalarSeq S a x) - Z (scalarSeq S a x) = liftEnd S D x := by
  obtain ⟨j,B,hj,hb⟩ := clear d ht
  obtain ⟨k,C,hk,hc⟩ := clear d hz
  let D := B * powers S k - powers S j * C
  refine ⟨digits j * digits k,D,?_,?_⟩
  · rw [map_mul]
    exact (slow_bijective d hj).2.comp (slow_bijective d hk).2
  intro x
  unfold D
  rw [map_mul,map_sub,map_mul,map_mul,power_eq,power_eq]
  change T (scalarSeq S (digits j) (scalarSeq S (digits k) x)) -
      Z (scalarSeq S (digits j) (scalarSeq S (digits k) x)) =
    liftEnd S B (scalarSeq S (digits k) x) - scalarSeq S (digits j) (liftEnd S C x)
  rw [right_clear ht hb,← scalarSeq_commute S _ hz,right_clear hz hc]

theorem lower (d : Dyadic S N) {T U Z : Space S → Space S}
    (ht : HasGraph T) (hu : HasGraph U) (hz : IsCentral Z) :
    bracketRank T U ≤ 2 * distance T Z := by
  obtain ⟨a,D,hs,hd⟩ := two_inputs d ht hz.1
  obtain ⟨k,C,hk,hc⟩ := clear d hu
  have he : distance T Z = imageRank (liftEnd S D) := changeInput hs hd
  have he' : bracketRank T U = imageRank (comm (liftEnd S D) (liftEnd S C)) := by
    apply changeInput (hs.comp (slow_bijective d hk).2)
    intro x
    let v := scalarSeq S a (scalarSeq S (digits k) x)
    change T (U v) - U (T v) = liftEnd S D (liftEnd S C x) - liftEnd S C (liftEnd S D x)
    calc
      _ = (T (U v) - Z (U v)) - U (T v - Z v) := by
        rw [graph_sub d hu,hz.2 _ hu,sub_sub_sub_cancel_right]
      _ = _ := by
        unfold v
        rw [← scalarSeq_commute S a hu,right_clear hu hc,hd,hd,
          ← scalarSeq_commute S _ (named_graph S D),right_clear hu hc]
  rw [he,he']
  exact lifted_bound D C

#print axioms upper
#print axioms comm_size
#print axioms lifted_bound
#print axioms lower

end Graviterra.Hat.Arithmetic

end
end HatArithmeticDistance

section HatArithmeticValue

/-!
# Graviterra — the truncated valuation is the intrinsic rank defect

Compute values on scalar fractions from any cleared numerator. The resulting
function is independent of all representatives. Multiplication adds values
up to the absorbing level one and addition satisfies the valuation inequality.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Function Set Filter
open scoped Topology

variable {S : System} {N : ℕ → ℕ}

def value (T : Space S → Space S) := 1 - imageRank T

lemma Slow.add {j k : ℕ → ℕ} (hj : Slow S N j) (hk : Slow S N k) : Slow S N (j+k) := by
  unfold Slow at *
  simpa only [Pi.add_apply,Nat.cast_add,add_div,add_zero] using hj.add hk

lemma digits_add (j k : ℕ → ℕ) : digits (j+k) = digits j * digits k := by
  ext i
  simp only [digits,Pi.add_apply,Pi.mul_apply,pow_add,Nat.cast_mul]

theorem scalar_value_limit (d : Dyadic S N) (a : ℕ → ℤ) :
    Tendsto (fun i => truncated (N i) (a i)) (along S) (𝓝 (value (scalarSeq S a))) := by
  let A : Operators S := fun i => (a i : AddMonoid.End (S.V i))
  have he : value (scalarSeq S a) = weight {x | liftEnd S A x = 0} :=
    sub_eq_iff_eq_add.mpr ((operator_nullity S A).symm.trans (add_comm _ _))
  rw [he]
  exact (kernel_limit S A).congr fun i => (d.free i).scalar_exact (d.pos i) _

theorem value_limit (d : Dyadic S N) {T : Space S → Space S} {j : ℕ → ℕ} {a : ℕ → ℤ}
    (hj : Slow S N j) (he : ∀ x, scalarSeq S (digits j) (T x) = scalarSeq S a x) :
    Tendsto (fun i => truncated (N i) (a i)) (along S) (𝓝 (value T)) := by
  have hf : Fraction N T := ⟨j,a,hj,he⟩
  have hr : imageRank T = imageRank (scalarSeq S a) :=
    changeInput (slow_bijective d hj).2 (right_clear (hf.named d) he)
  unfold value
  rw [hr]
  exact scalar_value_limit d a

theorem value_bounds (d : Dyadic S N) {T : Space S → Space S} (ht : Fraction N T) :
    0 ≤ value T ∧ value T ≤ 1 := by
  obtain ⟨j,a,hj,he⟩ := ht
  have h := value_limit d hj he
  refine ⟨ge_of_tendsto' h (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    le_of_tendsto' h (fun i => ?_)⟩
  exact (div_le_one (Nat.cast_pos.mpr (d.pos i))).mpr (Nat.cast_le.mpr (bits_le _ _))

theorem value_zero (d : Dyadic S N) {T : Space S → Space S} (ht : Fraction N T) :
    value T = 0 ↔ Bijective T := by
  obtain ⟨j,a,hj,he⟩ := ht
  let A : Operators S := fun i => (a i : AddMonoid.End (S.V i))
  have h : Tendsto (fun i => size (S.V i) (A i).ker) (along S) (𝓝 (value T)) :=
    (value_limit d hj he).congr fun i => ((d.free i).scalar_exact (d.pos i) _).symm
  have hs := slow_bijective d hj
  have ha : ⇑(liftEnd S A) = scalarSeq S (digits j) ∘ T := (funext he).symm
  constructor
  · intro hz
    rw [hz] at h
    have hA := (liftEnd_bijective_iff S A).mpr h
    rw [ha] at hA
    refine ⟨fun x y hxy => hA.1 (congrArg (scalarSeq S (digits j)) hxy),fun y => ?_⟩
    obtain ⟨x,hx⟩ := hA.2 (scalarSeq S (digits j) y)
    exact ⟨x,hs.1 hx⟩
  intro hb
  have hA : Bijective (liftEnd S A) := by rw [ha]; exact hs.comp hb
  exact tendsto_nhds_unique h ((liftEnd_bijective_iff S A).mp hA)

theorem value_one (d : Dyadic S N) {T : Space S → Space S} (ht : Fraction N T) :
    value T = 1 ↔ T = 0 := by
  obtain ⟨j,a,hj,he⟩ := ht
  let A : Operators S := fun i => (a i : AddMonoid.End (S.V i))
  have h : value T = 1 - weight (range (liftEnd S A)) :=
    tendsto_nhds_unique (value_limit d hj he) (scalar_value_limit d a)
  have hz : weight (range (liftEnd S A)) = 0 ↔ liftEnd S A = 0 := by
    constructor
    · intro h0
      apply (liftEnd_zero_iff S A).mpr
      rw [← h0]
      exact image_limit _ _
    intro h0
    exact tendsto_nhds_unique (image_limit S A) ((liftEnd_zero_iff S A).mp h0)
  rw [h,sub_eq_self,hz]
  constructor
  · intro hA
    funext x
    apply (slow_bijective d hj).1
    rw [he,Pi.zero_apply,map_zero]
    exact DFunLike.congr_fun hA x
  intro hT
  apply AddMonoidHom.ext
  intro x
  change scalarSeq S a x = 0
  rw [← he,hT,Pi.zero_apply,map_zero]

theorem value_mul (d : Dyadic S N) {T U : Space S → Space S}
    (ht : Fraction N T) (hu : Fraction N U) :
    value (T ∘ U) = min 1 (value T + value U) := by
  have ht' := ht.named d
  obtain ⟨j,a,hj,ha⟩ := ht
  obtain ⟨k,b,hk,hb⟩ := hu
  have he (x) : scalarSeq S (digits (j+k)) (T (U x)) = scalarSeq S (a*b) x := by
    rw [digits_add,map_mul,map_mul]
    change scalarSeq S (digits j) (scalarSeq S (digits k) (T (U x))) =
      scalarSeq S a (scalarSeq S b x)
    rw [scalarSeq_commute S _ ht',hb,ha]
  have h := value_limit d (T := T ∘ U) (hj.add hk) he
  exact tendsto_nhds_unique h ((tendsto_const_nhds (x := (1:ℝ))).min
    ((value_limit d hj ha).add (value_limit d hk hb)) |>.congr fun i =>
      (truncated_mul (d.pos i) _ _).symm)

theorem value_add (d : Dyadic S N) {T U : Space S → Space S}
    (ht : Fraction N T) (hu : Fraction N U) :
    min (value T) (value U) ≤ value (T + U) := by
  obtain ⟨j,a,hj,ha⟩ := ht
  obtain ⟨k,b,hk,hb⟩ := hu
  have ht' (x) : scalarSeq S (digits (j+k)) (T x) = scalarSeq S (digits k * a) x := by
    rw [digits_add,mul_comm,map_mul,map_mul]
    exact congrArg (scalarSeq S (digits k)) (ha x)
  have hu' (x) : scalarSeq S (digits (j+k)) (U x) = scalarSeq S (digits j * b) x := by
    rw [digits_add,map_mul,map_mul]
    exact congrArg (scalarSeq S (digits j)) (hb x)
  have he (x) : scalarSeq S (digits (j+k)) ((T+U) x) =
      scalarSeq S (digits k * a + digits j * b) x := by
    rw [Pi.add_apply,map_add,ht',hu',map_add]
    rfl
  have h := hj.add hk
  exact le_of_tendsto_of_tendsto' ((value_limit d h ht').min (value_limit d h hu'))
    (value_limit d h he) (fun i => truncated_add _ _ _)

#print axioms value_limit
#print axioms value_bounds
#print axioms value_zero
#print axioms value_one
#print axioms value_mul
#print axioms value_add

end Graviterra.Hat.Arithmetic

end
end HatArithmeticValue

section HatArithmeticSpectrum

/-!
# Graviterra — all scalar values and divisibility up to a slow denominator

Integral powers with exponent floor(Nr) attain every r in the closed unit
interval. Even at equal limiting values, the excess exponent needed for a
finite divisibility comparison is negligible. This supplies an exact
divisibility test in the localized center.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter
open scoped Topology

variable {S : System} {N : ℕ → ℕ}

def interpolate (N : ℕ → ℕ) (r : ℝ) := digits fun i => ⌊(N i:ℝ)*r⌋₊

theorem all_values (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    value (scalarSeq S (interpolate N r)) = r := by
  apply tendsto_nhds_unique (scalar_value_limit d _)
  have h (i : ℕ) : truncated (N i) (interpolate N r i) =
      (⌊(N i:ℝ)*r⌋₊ : ℝ) / N i := by
    have hl : ⌊(N i:ℝ)*r⌋₊ ≤ N i := by
      apply (Nat.cast_le (α := ℝ)).mp
      exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) hr')
    simp only [truncated,interpolate,digits,Nat.cast_pow,Nat.cast_ofNat,
      bits_power,min_eq_right hl]
  have ht : Tendsto (fun i => 1/(N i:ℝ)) (along S) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hm := (tendsto_const_nhds (x := r)).sub ht
  rw [sub_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hm tendsto_const_nhds ?_ ?_
  · intro i
    dsimp only
    rw [h,le_div_iff₀ (Nat.cast_pos.mpr (d.pos i)),sub_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (d.pos i).ne'),mul_comm]
    exact (sub_le_iff_le_add).mpr (Nat.lt_floor_add_one _).le
  intro i
  dsimp only
  rw [h,div_le_iff₀ (Nat.cast_pos.mpr (d.pos i)),mul_comm r]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr)

def correctionPower (N : ℕ → ℕ) (a b : ℕ → ℤ) (i : ℕ) :=
  bits (N i) (a i) - bits (N i) (b i)

lemma scaled_gap (n k l : ℕ) :
    max ((k:ℝ)/n - (l:ℝ)/n) 0 = ((k-l:ℕ):ℝ)/n := by
  rw [← sub_div]
  rcases le_total l k with h|h
  · rw [Nat.cast_sub h,max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (Nat.cast_nonneg _)
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_right]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h)) (Nat.cast_nonneg _)

theorem slow_gap (d : Dyadic S N) {a b : ℕ → ℤ}
    (h : value (scalarSeq S a) ≤ value (scalarSeq S b)) :
    Slow S N (correctionPower N a b) := by
  have ht := ((scalar_value_limit d a).sub (scalar_value_limit d b)).max
    (tendsto_const_nhds (x := (0:ℝ)))
  rw [max_eq_right (sub_nonpos.mpr h)] at ht
  exact ht.congr fun i => scaled_gap (N i) _ _

theorem compare_finite (m : ℕ) (a b : ℤ) :
    ∃ c e : ℤ, 2^(bits m a - bits m b) * b = a*c + 2^m*e := by
  have hd : (2:ℤ)^bits m a ∣ 2^(bits m a - bits m b) * b := by
    refine (pow_dvd_pow _ (show bits m a ≤ bits m a - bits m b + bits m b by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (bits_dvd _ _)
  obtain ⟨q,hq⟩ := hd
  obtain ⟨x,y,h⟩ := bits_bezout m a
  exact ⟨x*q,y*q,by rw [hq,h,add_mul,mul_assoc,mul_assoc]⟩

theorem compare_seq (d : Dyadic S N) {a b : ℕ → ℤ}
    (h : value (scalarSeq S a) ≤ value (scalarSeq S b)) :
    ∃ (j : ℕ → ℕ) (c : ℕ → ℤ), Slow S N j ∧
      scalarSeq S (digits j * b) = scalarSeq S (a * c) := by
  choose c e he using fun i => compare_finite (N i) (a i) (b i)
  refine ⟨correctionPower N a b,c,slow_gap d h,?_⟩
  change liftEnd S (fun i => (↑((digits (correctionPower N a b) * b) i) : AddMonoid.End (S.V i))) =
    liftEnd S (fun i => (↑((a * c) i) : AddMonoid.End (S.V i)))
  apply congrArg (liftEnd S)
  funext i
  apply AddMonoidHom.ext
  intro x
  change (digits (correctionPower N a b) i * b i) • x = (a i * c i) • x
  have hc : ((2:ℤ)^N i) • x = 0 := by
    have h0 := (d.free i).killed x
    rw [← natCast_zsmul x,Nat.cast_pow,Nat.cast_ofNat] at h0
    exact h0
  rw [digits,correctionPower,Nat.cast_pow,Nat.cast_ofNat,he,add_smul,mul_comm (2^N i:ℤ),
    mul_smul _ ((2:ℤ)^N i),hc,smul_zero,add_zero]

#print axioms all_values
#print axioms slow_gap
#print axioms compare_finite
#print axioms compare_seq

end Graviterra.Hat.Arithmetic

end
end HatArithmeticSpectrum

section HatArithmeticClosest

/-!
# Graviterra — the nearest integral scalar survives clearing denominators

If 2^j does not divide b, the image of 2^j B - b contains the image
of 2^j. Indeed a longer cyclic direction in the quotient by that image
would force 2^j to divide b. Thus introducing central denominators cannot
improve the optimum, apart from the size of the denominator kernel.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] [Finite A] {N : ℕ}

theorem divisible_or_large (hN : Killed N A) (B : AddMonoid.End A) (j : ℕ) (b : ℤ) :
    (2:ℤ)^j ∣ b ∨
    ((2^j : ℕ) : AddMonoid.End A).range ≤
      (((2^j : ℕ) : AddMonoid.End A) * B - (b : AddMonoid.End A)).range := by
  let D : AddMonoid.End A := ((2^j : ℕ) : AddMonoid.End A) * B - (b : AddMonoid.End A)
  let q := QuotientAddGroup.mk' D.range
  obtain ⟨u,k,_,ho,hk⟩ := longest hN D.range
  by_cases small : k ≤ j
  · right
    rintro _ ⟨x,rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q ((2^j : ℕ) • x) = 0
    rw [map_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hk x)).trans (pow_dvd_pow _ small)
  left
  have hs : j ≤ k := le_of_not_ge small
  have cast (r : ℕ) : (2:ℤ)^r = ↑((2:ℕ)^r) := by simp
  have hq : q ((2^j : ℕ) • B u - b • u) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (show D u ∈ D.range from ⟨u,rfl⟩)
  rw [map_sub,map_nsmul,map_zsmul,sub_eq_zero] at hq
  have hm : (2:ℤ)^j • q (B u) = b • q u := by rw [cast,natCast_zsmul,hq]
  apply (mul_dvd_mul_iff_left (pow_ne_zero (k-j) (by decide : (2:ℤ) ≠ 0))).mp
  rw [← pow_add,Nat.sub_add_cancel hs,cast k,← ho,addOrderOf_dvd_iff_zsmul_eq_zero,
    mul_smul,← hm,← mul_smul,← pow_add,Nat.sub_add_cancel hs,cast k,natCast_zsmul]
  exact hk _

theorem best_scaled (hN : Killed N A) {B : AddMonoid.End A} {a : ℤ}
    (ha : Best B a) (j : ℕ) (b : ℤ) :
    discrepancy B a ≤ Nat.card ((2^j : ℕ) : AddMonoid.End A).ker *
      Nat.card (((2^j : ℕ) : AddMonoid.End A) * B - (b : AddMonoid.End A)).range := by
  rcases divisible_or_large hN B j b with ⟨m,hm⟩ | h
  · refine (ha m).trans (card_bound (B - (m : AddMonoid.End A))
      ((2^j : ℕ) : AddMonoid.End A) _ ?_)
    intro x
    refine ⟨x,?_⟩
    change (2^j : ℕ) • B x - b • x = (2^j : ℕ) • (B x - m • x)
    rw [hm,mul_smul,show (2:ℤ)^j = ↑((2:ℕ)^j) by simp,natCast_zsmul,smul_sub]
  have h₁ : discrepancy B a ≤ Nat.card A :=
    Nat.card_le_card_of_injective _ (Subtype.val_injective
      (p := fun x => x ∈ (B - (a : AddMonoid.End A)).range))
  refine h₁.trans ?_
  rw [cardinal ((2^j : ℕ) : AddMonoid.End A),mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _
    (Set.inclusion_injective (show
      (((2^j : ℕ) : AddMonoid.End A).range : Set A) ⊆ _ from h)))

#print axioms divisible_or_large
#print axioms best_scaled

end Graviterra.Hat.Arithmetic

end
end HatArithmeticClosest

section HatArithmeticExtrema

/-!
# Graviterra — both extrema in the center estimate are attained

A stagewise best scalar for B remains best even against all central
fractions. For arbitrary T, divide the scalar associated with a cleared
numerator by the same denominator. A maximum commutator is always
realized by a lifted sequence of integral stage operators.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Function Filter

variable {S : System} {N : ℕ → ℕ}

theorem integral_closest (d : Dyadic S N) (hn : Tendsto N (along S) atTop) (B : Operators S) :
    ∃ a : ℕ → ℤ, ∀ Y, IsCentral Y →
      distance (liftEnd S B) (scalarSeq S a) ≤ distance (liftEnd S B) Y := by
  choose a ha using fun i => best_exists (B i)
  refine ⟨a,fun Y hy => ?_⟩
  obtain ⟨j,b,hj,hb⟩ := (central_iff d hn Y).mp hy
  let u : Operators S := fun i => (a i : AddMonoid.End (S.V i))
  let v : Operators S := fun i => (b i : AddMonoid.End (S.V i))
  have h (i) : size (S.V i) ((B-u) i).range ≤ size (S.V i) ((powers S j) i).ker +
      size (S.V i) ((powers S j * B - v) i).range := by
    rw [← size_prod]
    apply size_le
    rw [Nat.card_prod]
    exact best_scaled (d.free i).killed (ha i) (j i) (b i)
  have hi : Injective (liftEnd S (powers S j)) := by rw [power_eq]; exact (slow_bijective d hj).1
  have hk := (liftEnd_injective_iff S _).mp hi
  have hl := le_of_tendsto_of_tendsto' (image_limit S (B-u))
    (hk.add (image_limit S (powers S j * B - v))) h
  rw [zero_add,map_sub (liftEnd S) B u] at hl
  have he : distance (liftEnd S B) Y = imageRank (liftEnd S (powers S j * B - v)) := by
    apply changeInput (slow_bijective d hj).2
    intro x
    rw [map_sub,map_mul,power_eq]
    change liftEnd S B (scalarSeq S (digits j) x) - Y (scalarSeq S (digits j) x) =
      scalarSeq S (digits j) (liftEnd S B x) - scalarSeq S b x
    rw [scalarSeq_commute S _ (named_graph S B),right_clear hy.1 hb]
  rw [he]
  exact hl

theorem closest (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    {T : Space S → Space S} (ht : HasGraph T) :
    ∃ Z, IsCentral Z ∧ ∀ Y, IsCentral Y → distance T Z ≤ distance T Y := by
  obtain ⟨j,B,hj,hb⟩ := clear d ht
  obtain ⟨a,ha⟩ := integral_closest d hn B
  let s := scalarSeq S (digits j)
  have hs : Bijective s := slow_bijective d hj
  let Z := invFun s ∘ scalarSeq S a
  have hz : ∀ x, s (Z x) = scalarSeq S a x := fun x => invFun_eq (hs.2 _)
  have hZ := (central_iff d hn Z).mpr ⟨j,a,hj,hz⟩
  refine ⟨Z,hZ,fun Y hY => ?_⟩
  have hY' : IsCentral (Y ∘ s) := by
    obtain ⟨k,b,hk,hy⟩ := (central_iff d hn Y).mp hY
    apply (central_iff d hn _).mpr
    refine ⟨k,b * digits j,hk,fun x => ?_⟩
    rw [comp_apply,hy,map_mul]
    rfl
  have h₁ : distance T Z = distance (liftEnd S B) (scalarSeq S a) :=
    changeInput hs.2 (fun x => congrArg₂ (· - ·) (right_clear ht hb x) (right_clear hZ.1 hz x))
  have h₂ : distance T Y = distance (liftEnd S B) (Y ∘ s) :=
    changeInput hs.2 (fun x => congrArg (· - Y (s x)) (right_clear ht hb x))
  rw [h₁,h₂]
  exact ha _ hY'

theorem integral_peak (B : Operators S) :
    ∃ C : Operators S, ∀ D : Operators S,
      bracketRank (liftEnd S B) (liftEnd S D) ≤ bracketRank (liftEnd S B) (liftEnd S C) := by
  have h (i : ℕ) : ∃ C : AddMonoid.End (S.V i), ∀ D : AddMonoid.End (S.V i),
      Nat.card (comm (B i) D).range ≤ Nat.card (comm (B i) C).range := by
    let _ := finite_ends (S.V i)
    let _ := Fintype.ofFinite (AddMonoid.End (S.V i))
    obtain ⟨C,_,hc⟩ := Finset.exists_max_image Finset.univ
      (fun D => Nat.card (comm (B i) D).range) Finset.univ_nonempty
    exact ⟨C,fun D => hc D (Finset.mem_univ D)⟩
  choose C hC using h
  refine ⟨C,fun D => ?_⟩
  have he := le_of_tendsto_of_tendsto' (image_limit S (B*D-D*B))
    (image_limit S (B*C-C*B)) (fun i => size_le (S.V i) (hC i (D i)))
  simp only [map_sub,map_mul] at he
  exact he

theorem peak (d : Dyadic S N) {T : Space S → Space S} (ht : HasGraph T) :
    ∃ C : Operators S, ∀ U, HasGraph U → bracketRank T U ≤ bracketRank T (liftEnd S C) := by
  obtain ⟨j,B,hj,hb⟩ := clear d ht
  obtain ⟨C,hC⟩ := integral_peak B
  have he (U : Space S → Space S) (hu : HasGraph U) :
      bracketRank T U = bracketRank (liftEnd S B) U := by
    apply changeInput (slow_bijective d hj).2
    intro x
    change T (U (scalarSeq S (digits j) x)) - U (T (scalarSeq S (digits j) x)) =
      liftEnd S B (U x) - U (liftEnd S B x)
    rw [← scalarSeq_commute S _ hu,right_clear ht hb,right_clear ht hb]
  refine ⟨C,fun U hu => ?_⟩
  obtain ⟨k,D,hk,hd⟩ := clear d hu
  have he' : bracketRank (liftEnd S B) U = bracketRank (liftEnd S B) (liftEnd S D) := by
    apply changeInput (slow_bijective d hk).2
    intro x
    change liftEnd S B (U (scalarSeq S (digits k) x)) -
      U (liftEnd S B (scalarSeq S (digits k) x)) =
      liftEnd S B (liftEnd S D x) - liftEnd S D (liftEnd S B x)
    rw [right_clear hu hd,← scalarSeq_commute S _ (named_graph S B),right_clear hu hd]
  rw [he _ hu,he _ (named_graph S C),he']
  exact hC D

theorem extrema (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    {T : Space S → Space S} (ht : HasGraph T) :
    ∃ (Z : Space S → Space S) (C : Operators S), IsCentral Z ∧
      (∀ Y, IsCentral Y → distance T Z ≤ distance T Y) ∧
      (∀ U, HasGraph U → bracketRank T U ≤ bracketRank T (liftEnd S C)) ∧
      distance T Z ≤ bracketRank T (liftEnd S C) ∧
      bracketRank T (liftEnd S C) ≤ 2 * distance T Z := by
  obtain ⟨Z,hz,hZ⟩ := closest d hn ht
  obtain ⟨C,hC⟩ := peak d ht
  obtain ⟨Y,hy,A,hA⟩ := upper d hn ht
  exact ⟨Z,C,hz,hZ,hC,(hZ Y hy).trans (hA.trans (hC _ (named_graph S A))),
    lower d ht (named_graph S C) hz⟩

#print axioms integral_closest
#print axioms closest
#print axioms integral_peak
#print axioms peak
#print axioms extrema

end Graviterra.Hat.Arithmetic

end
end HatArithmeticExtrema

section HatArithmeticStrict

/-!
# Graviterra — lifted integral endomorphisms form a proper subset

At every finite dyadic stage the map x ↦ x - 2 T x is injective. The
same holds on the function-space quotient, so no lifted endomorphism
can agree with division by two. Its graph is nevertheless arithmetic.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Set

theorem finite_gap {A : Type} [AddCommGroup A] (N : ℕ)
    (hk : ∀ a : A, (2^N : ℕ) • a = 0) (T : AddMonoid.End A) :
    Function.Injective (1 - (T + T) : AddMonoid.End A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : x = T x + T x := sub_eq_zero.mp hx
  have hd (j : ℕ) : ∃ y : A, x = (2^j : ℕ) • y := by
    induction j with
    | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
    | succ j ih =>
      obtain ⟨y,hy⟩ := ih
      refine ⟨T y,he.trans ?_⟩
      rw [hy,map_nsmul,pow_succ,mul_smul,two_smul,smul_add]
  obtain ⟨y,hy⟩ := hd N
  exact hy.trans (hk y)

variable (S : System)

theorem gap (hk : ∀ n, ∃ N : ℕ, ∀ a : S.V n, (2^N : ℕ) • a = 0) (T : Operators S) :
    Function.Bijective (1 - (liftEnd S T + liftEnd S T) : AddMonoid.End (Space S)) := by
  have hb : Function.Bijective (liftEnd S (1 - (T + T))) := by
    apply liftEnd_bijective
    refine tendsto_const_nhds.congr fun n => ?_
    obtain ⟨N,hN⟩ := hk n
    change (0 : ℝ) = size (S.V n) ↥(1 - (T n + T n) : AddMonoid.End (S.V n)).ker
    rw [(AddMonoidHom.ker_eq_bot_iff _).mpr (finite_gap N hN (T n))]
    simp [size]
  rwa [map_sub,map_one,map_add] at hb

variable [Module ℚ (Space S)]

def halve : Module.End ℚ (Space S) := (2 : ℚ)⁻¹ • LinearMap.id

theorem half_named : halve S ∈ graphs S := named_rat S _

theorem half_not_lifted (hk : ∀ n, ∃ N : ℕ, ∀ a : S.V n, (2^N : ℕ) • a = 0) :
    halve S ∉ lifts S := by
  let _ := space_nontrivial S
  rintro ⟨T,hT⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  have h : liftEnd S T x = (2 : ℚ)⁻¹ • x := LinearMap.congr_fun hT x
  apply hx
  apply (gap S hk T).1
  rw [map_zero]
  change x - (liftEnd S T x + liftEnd S T x) = 0
  rw [h,← two_smul ℚ,smul_smul,mul_inv_cancel₀ (by decide),one_smul,sub_self]

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

theorem gaussian_strict :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    halve G ∈ (lifts G).centralizer.centralizer ∧ halve G ∉ lifts G ∧
      lifts G ⊂ (lifts G).centralizer.centralizer := by
  let G := Shear.gaussian I u hu
  let _ := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  have hk : ∀ n, ∃ N : ℕ, ∀ a : G.V n, (2^N : ℕ) • a = 0 :=
    fun n => ⟨_,((stage_presented (Shear.depth n) (Shear.slots n)).power I).killed⟩
  have hn := half_not_lifted G hk
  change halve G ∈ (lifts G).centralizer.centralizer ∧ halve G ∉ lifts G ∧
    lifts G ⊂ (lifts G).centralizer.centralizer
  rw [(bicommutant G (gaussian_presented I u hu)).2.2]
  exact ⟨half_named G,hn,lifts_subset G,fun h => hn (h (half_named G))⟩

#print axioms finite_gap
#print axioms gap
#print axioms half_not_lifted
#print axioms gaussian_strict

end Graviterra.Hat.Arithmetic

end
end HatArithmeticStrict

section HatArithmeticGaussian

/-!
# Graviterra — arithmetic center and extremal tests on the Gaussian model

The tensor stage and the product over frames are powers of the same
dyadic alphabet. On the resulting function space, the algebra of all
arithmetic graphs and the algebra of arithmetic predicate preservers
have the same center, described by central scalar fractions.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Set

section General

variable {S : System} {N : ℕ → ℕ}

theorem Dyadic.presented (d : Dyadic S N) : Presented S := by
  intro n
  obtain ⟨I,_,⟨e⟩⟩ := d.free n
  exact ⟨2^(N n),((Presents.cyclic _).power I).equiv e.symm⟩

variable [Module ℚ (Space S)]

theorem preserves_iff (T : Module.End ℚ (Space S)) :
    Preserves T ↔ EndPreserves (table S) T := by
  constructor
  · intro hp I _ P hP x hx
    obtain ⟨Q,rfl⟩ := (show Named P from hP)
    exact hp Q x hx
  exact fun hp _ _ Q x hx => hp (show Named (hat Q) from ⟨Q,rfl⟩) x hx

theorem centers (d : Dyadic S N) (hn : Tendsto N (along S) atTop) :
    (graphs S ∩ (graphs S).centralizer = {T : Module.End ℚ (Space S) | Fraction N T}) ∧
    (preservers S ∩ (preservers S).centralizer = {T : Module.End ℚ (Space S) | Fraction N T}) := by
  rw [graphs_commutant S d.presented,preservers_commutant,inter_comm (preservers S)]
  have he : graphs S ∩ preservers S = {T : Module.End ℚ (Space S) | Fraction N T} := by
    ext T
    change HasGraph T ∧ EndPreserves (table S) T ↔ Fraction N T
    rw [← preserves_iff,← central_preservation d hn,central_iff d hn]
  exact ⟨he,he⟩

end General

theorem stage_free (N m : ℕ) : Free N (Shear.Stage N m) := by
  induction m with
  | zero => exact Free.cyclic N
  | succ m ih =>
    have pair := ih.prod ih
    have half := pair.prod pair
    exact half.prod half

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

theorem gaussian_dyadic : Dyadic (Shear.gaussian I u hu) Shear.depth where
  pos n := Nat.succ_pos n
  free n := (stage_free (Shear.depth n) (Shear.slots n)).power I

theorem depth_diverges : Tendsto Shear.depth (along (Shear.gaussian I u hu)) atTop :=
  (tendsto_add_atTop_nat 1).mono_left hu

theorem gaussian_graph (T : Shear.Gaussian I u hu → Shear.Gaussian I u hu) :
    HasGraph T ↔ ∃ (j : ℕ → ℕ) (B : Operators (Shear.gaussian I u hu)),
      Slow (Shear.gaussian I u hu) Shear.depth j ∧
      ∀ x, scalarSeq (Shear.gaussian I u hu) (digits j) (T x) =
        liftEnd (Shear.gaussian I u hu) B x :=
  graph_iff (gaussian_dyadic I u hu) T

theorem gaussian_central (T : Shear.Gaussian I u hu → Shear.Gaussian I u hu) :
    (IsCentral T ↔ Fraction Shear.depth T) ∧
    (IsCentral T ↔ HasGraph T ∧ Preserves T) ∧
    (HasGraph T ∧ Fixes T ↔ IsCentral T ∧ Function.Bijective T) := by
  have d := gaussian_dyadic I u hu
  have hn := depth_diverges I u hu
  exact ⟨central_iff d hn T,central_preservation d hn T,fixed_iff d hn T⟩

theorem gaussian_centers :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    (graphs G ∩ (graphs G).centralizer = {T : Module.End ℚ (Space G) | Fraction Shear.depth T}) ∧
    (preservers G ∩ (preservers G).centralizer = {T : Module.End ℚ (Space G) | Fraction Shear.depth T}) := by
  let G := Shear.gaussian I u hu
  let _ := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  exact centers (gaussian_dyadic I u hu) (depth_diverges I u hu)

theorem gaussian_extrema {T : Shear.Gaussian I u hu → Shear.Gaussian I u hu} (ht : HasGraph T) :
    let G := Shear.gaussian I u hu
    ∃ (Z : Space G → Space G) (C : Operators G), IsCentral Z ∧
      (∀ Y, IsCentral Y → distance T Z ≤ distance T Y) ∧
      (∀ U, HasGraph U → bracketRank T U ≤ bracketRank T (liftEnd G C)) ∧
      distance T Z ≤ bracketRank T (liftEnd G C) ∧
      bracketRank T (liftEnd G C) ≤ 2 * distance T Z :=
  extrema (gaussian_dyadic I u hu) (depth_diverges I u hu) ht

#print axioms centers
#print axioms gaussian_dyadic
#print axioms gaussian_graph
#print axioms gaussian_central
#print axioms gaussian_centers
#print axioms gaussian_extrema

end Graviterra.Hat.Arithmetic

end
end HatArithmeticGaussian

section ProbeSpectrum

/-!
# Graviterra — exact ambiguity radius at every prescribed rank

An integral power of two with stage exponent floor(N r) has kernel
of rank r. This single label is at distance 1/2 from every image of
the probe, simultaneously for every arithmetic projective code in
the same model. In particular the threshold stays sharp when the
corrupted observation must itself have rank 1/2.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Hat.Arithmetic Function

variable {S : System} {K : Type} [Field K]
  {ρ : RatFunc K →+* AddMonoid.End (Space S)} {X : Set (Space S)}

theorem Code.lower_bound (c : Code ρ X) {Y : Set (Space S)} (hy : Hat.Single Y) :
    ∃ a, a ≠ 0 ∧ 1/2 ≤ dist (ρ a '' X) Y := by
  by_cases e : 1/2 ≤ dist (ρ RatFunc.X '' X) Y
  · exact ⟨RatFunc.X,RatFunc.X_ne_zero,e⟩
  exact ⟨1,one_ne_zero,le_of_not_gt fun h =>
    different (c.unique RatFunc.X_ne_zero one_ne_zero hy (lt_of_not_ge e) h)⟩

def CenterAt (S : System) (r : ℝ) (Y : Set (Space S)) : Prop :=
  Hat.Single Y ∧ weight Y = r ∧
    (∀ A : AddMonoid.End (Space S), Labeled A → Bijective A → A '' Y = Y) ∧
    ∀ {F : Type} [Field F] {g : RatFunc F →+* AddMonoid.End (Space S)}
      {Z : Set (Space S)}, Code g Z → ∀ a, a ≠ 0 →
      weight ((g a '' Z) ∩ Y) = r/2 ∧ dist (g a '' Z) Y = 1/2

lemma strip_weight (S : System) (b : ℕ → ℤ) :
    weight (strip S b) = value (scalarSeq S b) := by
  let B : Operators S := fun n => (b n : AddMonoid.End (S.V n))
  exact (sub_eq_iff_eq_add.mpr ((operator_nullity S B).symm.trans (add_comm _ _))).symm

theorem center_at {N : ℕ → ℕ} (d : Dyadic S N) (hn : Filter.Tendsto N (along S) Filter.atTop)
    {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) :
    CenterAt S r (strip S (interpolate N r)) := by
  have e := (strip_weight S (interpolate N r)).trans (all_values d hn h h')
  refine ⟨strip_named _ _,e,fun _ => strip_fixed _,?_⟩
  intro F _ g Z c a ha
  have w := c.strip_profile (interpolate N r) ha
  rwa [e] at w

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

def middle (r : ℝ) := strip (Shear.gaussian I u hu) (interpolate Shear.depth r)

theorem gaussian_spectrum {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) :
    CenterAt (Shear.gaussian I u hu) r (middle I u hu r) :=
  center_at (gaussian_dyadic I u hu) (depth_diverges I u hu) h h'

theorem gaussian_midpoint :
    CenterAt (Shear.gaussian I u hu) (1/2) (middle I u hu (1/2)) :=
  gaussian_spectrum I u hu (by norm_num) (by norm_num)

#print axioms Code.lower_bound
#print axioms strip_weight
#print axioms center_at
#print axioms gaussian_spectrum
#print axioms gaussian_midpoint

end Graviterra.Probe

end
end ProbeSpectrum

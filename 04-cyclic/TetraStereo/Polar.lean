module
public import TetraStereo.Hull
public import TetraStereo.Cyclic

/-!
# Graviterra · Bounding the number of essential measured facets by polarity
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

After translation by a strictly feasible point, each indispensable
integral row is normalized to dual height one. An interior witness on
the corresponding facet permits small tangential moves. This proves
extremality directly, including for rows with zero coordinates.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Facets
open Finset Filter Capacity
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
variable {x y z u v : D → ℝ} {p : D → ℕ}

namespace Polar

def pair (x y : D → ℝ) := ∑ j, x j * y j

def dual (A : Finset (D → ℝ)) (z : D → ℝ) : Set (D → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ ∀ a ∈ A, pair (a-z) y ≤ 1}

def scaled (H : (D → ℕ) → ℝ) (z : D → ℝ) (p : D → ℕ) :=
  fun j => (p j:ℝ) / (H p - eval z p)

lemma scaled_pair (x z : D → ℝ) (p : D → ℕ) :
    pair (x-z) (scaled H z p) = (eval x p - eval z p) / (H p - eval z p) := by
  simp only [pair,scaled,eval,← sum_sub_distrib,div_eq_mul_inv,sum_mul,Pi.sub_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma in_dual (data : covers H Set.univ A) (slack : eval z p < H p) :
    scaled H z p ∈ dual A z := by
  refine ⟨fun _ => div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr slack.le),?_⟩
  intro a ha
  rw [scaled_pair,div_le_one (sub_pos.mpr slack)]
  exact sub_le_sub (data.1 a ha p trivial) le_rfl

lemma pair_mix (x y z u : D → ℝ) (a b : ℝ) (ab : a+b=1) :
    pair (a • x + b • y - z) u = a * pair (x-z) u + b * pair (y-z) u := by
  simp only [pair,mul_sum,← sum_add_distrib,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  rw [show b = 1-a by linarith]
  ring

lemma valid (data : covers H Set.univ A) (hy : y ∈ dual A z) (hx : x ∈ P H) :
    pair (x-z) y ≤ 1 := by
  have sub : convexHull ℝ (A : Set (D → ℝ)) ⊆ {w | pair (w-z) y ≤ 1} := by
    refine convexHull_min (fun a ha => hy.2 a ha) ?_
    intro v hv w hw a b ha hb ab
    change pair (_ - z) y ≤ 1
    rw [pair_mix _ _ _ _ _ _ ab]
    exact (add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)).trans
      (by simp [ab])
  rw [downward data] at hx
  obtain ⟨w,hw,le⟩ := hx
  refine le_trans ?_ (sub hw)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (sub_le_sub (le j) le_rfl) (hy.1 j)

lemma large {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * a + b := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-b / a)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h := (div_lt_iff₀ ha).mp (hm.trans_le (Nat.cast_le.mpr hn))
  linarith

lemma perturb (data : covers H Set.univ A) (rep : Essential H E)
    (hx : x ∈ Cut H p) (slack : ∀ w ∈ E, w ≠ p → w ≠ 0 → eval x w < H w)
    (u : D → ℝ) (orth : eval u p = 0) :
    ∃ t : ℝ, 0 < t ∧ x+t•u ∈ Cut H p := by
  have val (t : ℝ) (w : D → ℕ) : eval (x+t•u) w = eval x w + t * eval u w := by
    simp only [eval,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have good : ∀ᶠ n : ℕ in atTop, ∀ w ∈ E, eval (x+(n:ℝ)⁻¹•u) w ≤ H w := by
    apply E.eventually_all.mpr
    intro w hw
    by_cases eq : w = p
    · exact Eventually.of_forall fun n => by rw [eq,val,orth,hx.2]; simp
    have lt := slack w hw eq (witness data rep hw).1
    filter_upwards [eventually_ge_atTop 1,large (sub_pos.mpr lt) (-eval u w)] with n hn h
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    rw [val]
    field_simp
    linarith
  obtain ⟨n,hn,pos⟩ := (good.and (eventually_ge_atTop 1)).exists
  exact ⟨(n:ℝ)⁻¹,by positivity,rep.1 _ hn,by rw [val,orth,hx.2]; simp⟩


lemma determined (data : covers H Set.univ A) (rep : Essential H E) (hp : p ∈ E)
    (pos : eval z p < H p) (same : ∀ x ∈ Cut H p, pair (x-z) y = 1) :
    y = scaled H z p := by
  obtain ⟨_,x,hx,slack⟩ := witness data rep hp
  have xp := same x hx
  ext j
  let r := scaled H z p j
  let u := Pi.single j (1:ℝ) - r • (x-z)
  have orth : eval u p = 0 := by
    have v : eval u p = (p j : ℝ) - r * (eval x p - eval z p) := by
      simp only [u,eval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib]
      congr 1
      · simp [Pi.single_apply,mul_ite]
      rw [mul_sum,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    rw [v,hx.2]
    unfold r scaled
    rw [div_mul_cancel₀ _ (sub_pos.mpr pos).ne',sub_self]
  obtain ⟨t,pt,hit⟩ := perturb data rep hx slack u orth
  have eq := same _ hit
  have expand : pair (x+t•u-z) y = pair (x-z) y + t * pair u y := by
    simp only [pair,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have tang : pair u y = y j - r * pair (x-z) y := by
    simp only [pair,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib]
    congr 1
    · simp [Pi.single_apply,ite_mul]
    rw [← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [expand,tang,xp,mul_one] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show t * (y j - r) = 0 by linarith)).resolve_left pt.ne')

lemma extreme (data : covers H Set.univ A) (rep : Essential H E) (hp : p ∈ E)
    (pos : eval z p < H p) : scaled H z p ∈ (dual A z).extremePoints ℝ := by
  refine ⟨in_dual data pos,?_⟩
  rintro u hu v hv ⟨a,b,ha,hb,ab,eq⟩
  apply determined data rep hp pos
  intro x hx
  have val : pair (x-z) (scaled H z p) = 1 := by
    rw [scaled_pair,hx.2,div_self (sub_pos.mpr pos).ne']
  have mix : a * pair (x-z) u + b * pair (x-z) v = 1 := by
    rw [← val,← eq]
    simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  exact (valid data hu hx.1).eq_or_lt.resolve_right fun lt => by
    linarith only [mix,ab,mul_lt_mul_of_pos_left lt ha,
      mul_le_mul_of_nonneg_left (valid data hv hx.1) hb.le]

lemma origin (A : Finset (D → ℝ)) (z : D → ℝ) :
    (0 : D → ℝ) ∈ (dual A z).extremePoints ℝ := by
  refine ⟨by simp [dual,pair],?_⟩
  rintro u hu v hv ⟨a,b,ha,hb,_,eq⟩
  ext j
  have t := congrFun eq j
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at t
  exact ((hu.1 j).eq_or_lt.resolve_right fun lt => by
    linarith only [t,mul_pos ha lt,mul_nonneg hb.le (hv.1 j)]).symm


theorem polar_vertices (data : covers H Set.univ A) (rep : Essential H E)
    (interior : ∀ p : D → ℕ, p ≠ 0 → eval z p < H p) :
    ∃ V : Finset (D → ℝ), V.card = E.card + 1 ∧
      (V : Set (D → ℝ)) ⊆ (dual A z).extremePoints ℝ := by
  have gap (p) (hp : p ∈ E) : 0 < H p - eval z p :=
    sub_pos.mpr (interior p (witness data rep hp).1)
  let f := scaled H z
  have act (p) (hp : p ∈ E) (x) (hx : x ∈ Cut H p) : pair (x-z) (f p) = 1 := by
    rw [show f p = scaled H z p from rfl,scaled_pair,hx.2,div_self (gap p hp).ne']
  have out : (0 : D → ℝ) ∉ E.image f := by
    intro h
    obtain ⟨p,hp,eq⟩ := mem_image.mp h
    obtain ⟨_,x,hx,_⟩ := witness data rep hp
    have e := act p hp x hx
    simp [eq,pair] at e
  have inj : Set.InjOn f (E : Set (D → ℕ)) := by
    intro p hp q hq e
    obtain ⟨_,x,hx,slack⟩ := witness data rep hp
    have equal := act p hp x hx
    rw [e,show f q = scaled H z q from rfl,scaled_pair] at equal
    by_contra ne
    have lt := slack q hq (Ne.symm ne) (witness data rep hq).1
    exact ((div_lt_one (gap q hq)).mpr (by linarith)).ne equal
  refine ⟨insert 0 (E.image f),by rw [card_insert_of_notMem out,card_image_of_injOn inj],?_⟩
  intro y hy
  rcases mem_insert.mp hy with rfl|mem
  · exact origin A z
  obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
  exact extreme data rep hp (interior _ (witness data rep hp).1)

lemma inequalities (A : Finset (D → ℝ)) (z : D → ℝ) :
    ∃ (a : (↥A ⊕ D) → D → ℝ) (G : (↥A ⊕ D) → ℝ),
      dual A z = {y : D → ℝ | ∀ i, (∑ j, a i j * y j) ≤ G i} := by
  let a : (↥A ⊕ D) → D → ℝ
    | .inl i => i.val - z
    | .inr i => Pi.single i (-1)
  let G : (↥A ⊕ D) → ℝ
    | .inl _ => 1
    | .inr _ => 0
  have co (i : D) (y : D → ℝ) : (∑ j, a (.inr i) j * y j) = -y i := by
    simp [a,Pi.single_apply,ite_mul]
  refine ⟨a,G,?_⟩
  ext y
  constructor
  · intro hy i
    cases i with
    | inl i => exact hy.2 i.val i.property
    | inr i => rw [co]; exact neg_nonpos.mpr (hy.1 i)
  intro hy
  refine ⟨?_,fun x hx => hy (.inl ⟨x,hx⟩)⟩
  intro i
  have t := hy (.inr i)
  rw [co] at t
  exact neg_nonpos.mp t

end Polar

theorem polar_upper (data : covers H Set.univ A) (rep : Essential H E)
    (bound : ∀ (K : Type) [Fintype K] (a : K → D → ℝ) (G : K → ℝ) (V : Finset (D → ℝ)),
      (V : Set (D → ℝ)) ⊆
        ({x : D → ℝ | ∀ i, (∑ j, a i j * x j) ≤ G i} : Set _).extremePoints ℝ →
      V.card ≤ Graviterra.Cyclic.F (Fintype.card D) (Fintype.card K)) :
    E.card+1 ≤ Graviterra.Cyclic.F (Fintype.card D) (A.card + Fintype.card D) := by
  obtain ⟨z,_,interior⟩ := inner data
  obtain ⟨V,sz,sub⟩ := Polar.polar_vertices data rep interior
  obtain ⟨a,G,e⟩ := Polar.inequalities A z
  rw [e] at sub
  simpa only [sz,Fintype.card_sum,Fintype.card_coe] using bound _ a G V sub

end Graviterra.Facets
end

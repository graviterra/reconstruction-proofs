module
public import TetraStereo.DepthProfile

@[expose] public section
/-!
# Graviterra • Universal lower and upper score guarantees at fixed deletion profile

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Capped.Depth
open Finset
open scoped Classical
variable {I J : Type} [Fintype J] {P N : J → Set I} {S : Finset I}
variable {p : List ℕ} {l T Y : ℕ} {x : J → ℕ} {H : J → Prop}

def Victorious (P N : J → Set I) (l : ℕ) (S : Finset I) (x : J → ℕ) :=
  ∀ a ∈ S, 1 ≤ ∑ e, (x e : ℝ) * rowGap P N l a e

def weight (x : J → ℕ) (H : J → Prop) := ∑ e, if H e then x e else 0

def Covers (P N : J → Set I) (S : Finset I) (H : J → Prop) :=
  ∀ a ∈ S, ∀ e, a ∈ P e ∨ a ∈ N e → H e

omit [Fintype J] in
theorem covers (P N : J → Set I) (S : Finset I) :
    Covers P N (remain P N S) (Harm N S) := by
  intro a ha e act
  rcases act with win|loss
  · exact (mem_filter.mp ha).2 e win
  · exact ⟨a,sub P N S ha,loss⟩

theorem point (dis : ∀ e, Disjoint (P e) (N e)) (win : Victorious P N l S x)
    (c : Covers P N S H) (a : I) (ha : a ∈ S) :
    1 + (l+1) * weight x (fun e => a ∈ N e) ≤ weight x H := by
  have one (e : J) :
      (x e : ℝ) * rowGap P N l a e +
      ((l : ℝ)+1) * (if a ∈ N e then (x e : ℝ) else 0) ≤
        (if H e then (x e : ℝ) else 0) := by
    by_cases gain : a ∈ P e
    · simp [rowGap,gain,Set.disjoint_left.mp (dis e) gain,c a ha e (Or.inl gain)]
    by_cases loss : a ∈ N e
    · simp only [rowGap,ite_eq_right gain,ite_eq_left loss,ite_eq_left (c a ha e (Or.inr loss))]
      exact le_of_eq (by ring)
    simp [rowGap,gain,loss]
    split <;> positivity
  have sum := sum_le_sum (s := univ) fun e _ => one e
  rw [sum_add_distrib,← mul_sum] at sum
  have le := (add_le_add_left (win a ha) _).trans sum
  unfold weight
  exact_mod_cast le

theorem mass (N : J → Set I) (S B : Finset I) (x : J → ℕ) :
    weight x (Harm N S) ≤ weight x (Harm N B) +
      ∑ a ∈ S \ B, weight x (fun e => a ∈ N e) := by
  unfold weight
  rw [sum_comm (s := S \ B),← sum_add_distrib]
  apply sum_le_sum
  intro e _
  split
  · rename_i h
    obtain ⟨a,ha,loss⟩ := h
    by_cases hb : a ∈ B
    · rw [ite_eq_left (show Harm N B e from ⟨a,hb,loss⟩)]
      exact Nat.le_add_right _ _
    · apply le_trans _ (Nat.le_add_left _ _)
      have le := single_le_sum (s := S \ B) (f := fun a => if a ∈ N e then x e else 0)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ha,hb⟩)
      simpa [loss] using le
  · exact Nat.zero_le _

theorem universal_lower (profile : Profile P N S p) (dis : ∀ e, Disjoint (P e) (N e))
    (win : Victorious P N l S x) (c : Covers P N S H) :
    Allowed l p (weight x H) (weight x (Harm N S)) := by
  induction profile generalizing H with
  | end' => simp [Allowed,weight,Harm]
  | @step S p ne _ ih =>
    let B := remain P N S
    let C := front P N S
    let f (a : I) := weight x (fun e => a ∈ N e)
    obtain ⟨a,ha,maxi⟩ := C.exists_max_image f ne
    have le : ∑ i ∈ C, f i ≤ C.card * f a := by
      simpa using sum_le_sum (s := C) fun i hi => maxi i hi
    refine ⟨?_,weight x (Harm N B),f a,
      ih (fun i hi => win i (sub _ _ _ hi)) (covers P N S),?_,point dis win c a (mem_sdiff.mp ha).1⟩
    · apply sum_le_sum
      intro e _
      split
      · rename_i h
        obtain ⟨i,hi,loss⟩ := h
        rw [ite_eq_left (c i hi e (Or.inr loss))]
      · exact Nat.zero_le _
    · exact (mass N S B x).trans (Nat.add_le_add_left le _)

theorem stuck (dis : ∀ e, Disjoint (P e) (N e)) (stable : remain P N S = S)
    (ne : S.Nonempty) (high : S.card ≤ l+1) (win : Victorious P N l S x) : False := by
  have c : Covers P N S (Harm N S) := by simpa only [stable] using covers P N S
  let f (a : I) := weight x (fun e => a ∈ N e)
  obtain ⟨a,ha,maxi⟩ := S.exists_max_image f ne
  have le : ∑ i ∈ S, f i ≤ S.card * f a := by
    simpa using sum_le_sum (s := S) fun i hi => maxi i hi
  have all : weight x (Harm N S) ≤ ∑ i ∈ S, f i := by
    simpa [f,weight,Harm] using mass N S ∅ x
  have bad := (point dis win c a ha).trans (all.trans (le.trans (Nat.mul_le_mul_right (f a) high)))
  exact Nat.not_succ_le_self _ (by rwa [Nat.add_comm] at bad)

theorem cover_layer (P N : J → Set I) (l : ℕ) (S : Finset I) :
    ∃ y : J → ℕ, (∑ e, y e) ≤ (front P N S).card ∧
    (∀ a ∈ S, 0 ≤ ∑ e, (y e : ℝ) * rowGap P N l a e) ∧
    Victorious P N l (front P N S) y := by
  let B := front P N S
  choose f gain safe using fun a : {a // a ∈ B} => witness (P := P) (N := N) a.property
  let Z := B.attach.image f
  let y (e : J) : ℕ := if e ∈ Z then 1 else 0
  have nn (a : I) (ha : a ∈ S) (e : J) :
      0 ≤ (y e : ℝ)*rowGap P N l a e := by
    by_cases mem : e ∈ Z
    · obtain ⟨b,_,rfl⟩ := mem_image.mp mem
      have no : a ∉ N (f b) := fun h => safe b ⟨a,ha,h⟩
      simp [y,mem,rowGap,no];split <;> norm_num
    · simp [y,mem]
  refine ⟨y,?_,fun a ha => sum_nonneg fun e _ => nn a ha e,?_⟩
  · have le : Z.card ≤ B.card := card_image_le.trans (by simp)
    simpa [y] using le
  intro a ha
  let b : {a // a ∈ B} := ⟨a,ha⟩
  have mem : f b ∈ Z := mem_image_of_mem f (mem_attach _ _)
  apply le_trans _ (single_le_sum (fun e _ => nn a (mem_sdiff.mp ha).1 e) (mem_univ (f b)))
  simp [y,mem,rowGap,show a ∈ P (f b) from gain b]

theorem universal_upper (profile : Profile P N S p) (l : ℕ) :
    ∃ x : J → ℕ, (∑ e, x e) ≤ cap l p ∧ Victorious P N l S x := by
  induction profile with
  | end' => exact ⟨0,by simp,by simp [Victorious]⟩
  | @step S p ne _ ih =>
    obtain ⟨x,cost,win⟩ := ih
    obtain ⟨y,sz,nn,good⟩ := cover_layer P N l S
    let k := 1 + l * cap l p
    refine ⟨fun e => x e + k*y e,?_,?_⟩
    · rw [sum_add_distrib,← mul_sum,cap,mul_comm k]
      exact Nat.add_le_add cost (Nat.mul_le_mul_right _ sz)
    intro a ha
    simp only [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    by_cases mem : a ∈ remain P N S
    · exact (win a mem).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (nn a ha)))
    have high := good a (mem_sdiff.mpr ⟨ha,mem⟩)
    have low (e : J) : -((x e : ℝ)*l) ≤ (x e : ℝ)*rowGap P N l a e := by
      rw [← mul_neg]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold rowGap
      split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) l]
    have total := sum_le_sum (s := univ) fun e _ => low e
    rw [sum_neg_distrib,← sum_mul,← Nat.cast_sum] at total
    have bound := mul_le_mul_of_nonneg_right (show (↑(∑ e, x e) : ℝ) ≤ cap l p by exact_mod_cast cost)
      (Nat.cast_nonneg (α := ℝ) l)
    have high' := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) k)
    unfold k at *
    push_cast at *
    linarith

variable [Fintype I]
def Budget (P N : J → Set I) (l T : ℕ) := Feasible Set.univ (rowGap P N l) (fun _ => 1) T

theorem profile_iff (dis : ∀ e, Disjoint (P e) (N e)) :
    (∃ p, Profile P N univ p) ↔ ∀ l, ∃ T, Budget P N l T := by
  constructor
  · rintro ⟨p,h⟩ l
    obtain ⟨x,cost,win⟩ := universal_upper h l
    exact ⟨_,x,cost,fun a _ => win a (mem_univ _)⟩
  · intro h
    rcases dichotomy P N univ with good|⟨B,_,ne,stable⟩
    · exact good
    obtain ⟨T,x,_,win⟩ := h B.card
    exact False.elim (stuck (x := x) dis stable ne (Nat.le_succ _) (fun a _ => win a trivial))

theorem bounds (profile : Profile P N univ p) (dis : ∀ e, Disjoint (P e) (N e)) (l : ℕ) :
    Budget P N l (cap l p) ∧
    (∀ T, Budget P N l T → ∃ T' ≤ T, ∃ Y, Allowed l p T' Y) := by
  obtain ⟨x,cost,win⟩ := universal_upper profile l
  refine ⟨⟨x,cost,fun a _ => win a (mem_univ _)⟩,?_⟩
  rintro T ⟨y,small,yes⟩
  have good : Victorious P N l univ y := fun a _ => yes a trivial
  have result := universal_lower profile dis good (H := fun _ => True) (fun _ _ _ _ => trivial)
  exact ⟨_,by simpa [weight] using small,_,result⟩

theorem exponent [Nonempty I] (profile : Profile P N univ p)
    (dis : ∀ e, Disjoint (P e) (N e)) (l : ℕ) :
    (∀ T, Budget P N l T →
      (l+1)^(p.length-1) ≤ (Fintype.card I)^(p.length-1)*T) ∧
    Budget P N l ((Fintype.card I+1)^p.length*(l+1)^(p.length-1)) := by
  have size : p.sum = Fintype.card I := by simpa using (card profile).1
  have ne : p ≠ [] := by
    rintro rfl
    exact Fintype.card_pos.ne (by simpa using size)
  obtain ⟨⟨x,cost,win⟩,lower⟩ := bounds profile dis l
  constructor
  · intro T yes
    obtain ⟨T',le,Y,h⟩ := lower T yes
    exact (power_lower h ne size.le).trans (Nat.mul_le_mul_left _ le)
  · exact ⟨x,cost.trans (by rw [← size];exact power_upper _ _ ne),win⟩

end Graviterra.Capped.Depth

module
public import TetraStereo.TieCounts
public import TetraStereo.Cyclic
public import Mathlib.Analysis.Convex.Extreme

/-!
# Graviterra · Optimal observed vertices and the lower envelopes
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity Filter
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D]
  {A : I → D → ℝ} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 1000000

private lemma large {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * a + b := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-b / a)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h := (div_lt_iff₀ ha).mp (hm.trans_le (Nat.cast_le.mpr hn))
  linarith

def positions (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (S : Finset I) (E : Finset (D → ℕ)) :=
  ∀ i ∈ S, A i ∈ ({x : D → ℝ | ∀ w ∈ E, eval x w ≤ H w} : Set _).extremePoints ℝ

omit [Fintype I] in
theorem rank_iff (law : ∀ p, same A H p) (S : Finset I) (E : Finset (D → ℕ)) :
    positions A H S E ↔ ∀ i ∈ S, dim (active A H E i) = Fintype.card D := by
  constructor
  · intro vert i hi
    have v := vert i hi
    have bot : vanish (active A H E i) = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      let y (z : D → ℝ) (n : ℕ) := fun j => A i j + (n:ℝ)⁻¹ * z j
      have good (z : D → ℝ) (hz : z ∈ vanish (active A H E i)) :
          ∀ᶠ n : ℕ in atTop, ∀ p ∈ E, eval (y z n) p ≤ H p := by
        apply E.eventually_all.mpr
        intro p hp
        have eq (n : ℕ) : eval (y z n) p = eval (A i) p + (n:ℝ)⁻¹ * eval z p := by
          simp only [eval,y,mul_add,sum_add_distrib,mul_sum]
          congr 1
          exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
        rcases ((law p).1 i).eq_or_lt with h|h
        · exact Eventually.of_forall fun n => by rw [eq,h,hz p ⟨hp,h⟩];simp
        filter_upwards [eventually_ge_atTop 1,large (sub_pos.mpr h) (-eval z p)] with n hn l
        have np : (0:ℝ) < n := by exact_mod_cast hn
        rw [eq]
        field_simp
        linarith
      obtain ⟨n,⟨left,right⟩,n1⟩ :=
        (((good u hu).and (good (-u) ((vanish _).neg_mem hu))).and (eventually_ge_atTop 1)).exists
      have np : (0:ℝ) < n := by exact_mod_cast n1
      have e : y u n = A i := by
        apply v.2 (x₁ := y u n) left (x₂ := y (-u) n) right
        refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
        ext j
        simp only [y,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
        ring
      change u = 0
      ext j
      have ee := congrFun e j
      simp only [y,add_eq_left,mul_eq_zero,inv_eq_zero,np.ne',false_or] at ee
      exact ee
    have dimV := dimension (active A H E i)
    rw [Submodule.finrank_eq_zero.mpr bot,add_zero] at dimV
    exact dimV
  intro ranks i hi
  refine ⟨fun p _ => (law p).1 i,?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,ab,e⟩
  have dif : x - A i ∈ vanish (active A H E i) := by
    rintro p ⟨hp,he⟩
    have h : a * eval x p + b * eval y p = H p := by
      rw [← he,← e]
      simp only [eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    have l : eval x p = H p := by
      refine (hx p hp).eq_or_lt.resolve_right fun lt => ?_
      linarith only [h,congrArg (· * H p) ab,mul_lt_mul_of_pos_left lt ha,
        mul_le_mul_of_nonneg_left (hy p hp) hb.le]
    simp only [eval,Pi.sub_apply,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (l.trans he.symm)
  have bot : vanish (active A H E i) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have := dimension (active A H E i)
    rw [ranks i hi] at this
    omega
  rw [bot] at dif
  exact sub_eq_zero.mp dif

variable [Nontrivial D]

lemma complete_rows (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p)
    (S : Finset I) (U : Finset (D → ℕ)) :
    ∃ E, positions A H S E ∧ E.card ≤ U.card + ∑ i ∈ S, (Fintype.card D - dim (active A H U i)) := by
  obtain ⟨Q,hq,sep,_⟩ := subcapacity A ha
  choose T st bound extend using fun i =>
    pick {p | high A i p} (vanish (active A H U i))
  let E := U ∪ S.biUnion T
  refine ⟨E,(rank_iff law S E).mpr ?_,?_⟩
  · intro i hi
    have b : vanish (active A H E i) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have all := extend i x (fun p hp => hx p ⟨mem_union_left _ hp.1,hp.2⟩)
        (fun p hp => hx p ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hp⟩),exclusive (law _) (st i hp)⟩)
      change x = 0
      apply add_left_cancel (a := A i)
      rw [add_zero]
      apply sep
      intro r
      have e := all (Q i r) (hq i r).1
      simpa only [eval,Pi.add_apply,mul_add,sum_add_distrib,add_eq_left] using e
    have l := dimension (active A H E i)
    rw [Submodule.finrank_eq_zero.mpr b,add_zero] at l
    exact l
  apply (card_union_le _ _).trans
  refine Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum ?_)) _
  intro i _
  have := dimension (active A H U i)
  specialize bound i
  omega


theorem forcing_vertices (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p) (n : ℕ) :
    (∃ E, Forces A H E ∧ E.card ≤ n) ↔
      ∃ E, positions A H univ E ∧ Fintype.card I + E.card ≤ n := by
  constructor
  · rintro ⟨E,h,he⟩
    obtain ⟨U,_,hu⟩ := lower_joint law ha h
    obtain ⟨V,hv,l⟩ := complete_rows law ha univ U
    refine ⟨V,hv,?_⟩
    simp only [joint,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at hu
    omega
  rintro ⟨U,hU,hu⟩
  obtain ⟨E,h,c⟩ := (upper law ha U).2
  have r (i) := (rank_iff law univ U).mp hU i (mem_univ i)
  simp only [joint,r,tsub_self,zero_add,sum_const,card_univ,smul_eq_mul,mul_one] at c
  exact ⟨E,h,by omega⟩

theorem recovery_vertices (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p) (n : ℕ) :
    (∃ E, Determines A H E ∧ E.card ≤ n) ↔
      ∃ S E, positions A H S E ∧
        (Fintype.card I - S.card)*Fintype.card D + S.card + E.card ≤ n := by
  constructor
  · rintro ⟨E,h,he⟩
    obtain ⟨U,_,hu⟩ := lower_total law ha h
    let r (i : I) := dim (active A H U i)
    let S := univ.filter (fun i => 0 < r i)
    let f := fun i => payment (Fintype.card D) (r i)
    obtain ⟨V,hv,l⟩ := complete_rows law ha S U
    refine ⟨S,V,hv,?_⟩
    have a : ∑ i ∈ S, f i = (∑ i ∈ S, (Fintype.card D-r i)) + S.card := by
      rw [show S.card = ∑ _i ∈ S, (1:ℕ) by simp,←sum_add_distrib]
      exact sum_congr rfl fun i hi => by simp only [f,payment,ite_eq_left (mem_filter.mp hi).2]
    have b : ∑ i ∈ Sᶜ, f i = (Fintype.card I-S.card)*Fintype.card D := by
      rw [←card_compl,←smul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro i hi
      have z : r i = 0 := Nat.eq_zero_of_not_pos (fun e =>
        mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,e⟩))
      simp [f,payment,z]
    change U.card + ∑ i, f i ≤ E.card at hu
    rw [← S.sum_add_sum_compl f,a,b] at hu
    change V.card ≤ U.card + ∑ i ∈ S, (Fintype.card D - r i) at l
    omega
  rintro ⟨S,U,hU,hu⟩
  obtain ⟨E,c,h,_⟩ := gather law ha U Sᶜ
  let f (i : I) := Fintype.card D - dim (active A H U i) + 1
  have t : ∑ i ∈ S, f i = S.card := by
    trans ∑ _i ∈ S, (1:ℕ)
    · exact sum_congr rfl fun i hi => by simp [f,(rank_iff law S U).mp hU i hi]
    simp
  change E.card ≤ U.card + (∑ i, f i) - (∑ i ∈ Sᶜ, f i) + Sᶜ.card * Fintype.card D at c
  rw [← S.sum_add_sum_compl f,t,card_compl] at c
  exact ⟨E,h,by omega⟩

theorem envelope_bounds (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p)
    (price : ℕ → ℕ)
    (steps : ∀ t, 1 ≤ t → price (t+1) ≤ price t + 1)
    (vertices : ∀ S E, positions A H S E → 0 < S.card → price S.card ≤ E.card) :
    ∀ E, (Forces A H E → Fintype.card I ≠ 0 → Fintype.card I + price (Fintype.card I) ≤ E.card) ∧
      (Determines A H E → min (Fintype.card I * Fintype.card D)
        (Fintype.card I + price (Fintype.card I)) ≤ E.card) := by
  intro E
  constructor
  · intro h ne
    obtain ⟨U,hu,b⟩ := (forcing_vertices law ha E.card).mp ⟨E,h,le_rfl⟩
    rw [← card_univ] at b ⊢
    exact (Nat.add_le_add_left (vertices _ _ hu (by simpa using Nat.pos_of_ne_zero ne)) _).trans b
  intro h
  obtain ⟨S,U,hu,b⟩ := (recovery_vertices law ha E.card).mp ⟨E,h,le_rfl⟩
  by_cases pos : 0 < S.card
  · have comp (k) (h : S.card ≤ k) :
        k + price k ≤ (k - S.card) * Fintype.card D + S.card + price S.card := by
      induction k, h using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Nat.succ_sub hk,Nat.succ_mul]
        have le := steps k (by omega)
        have ge := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial D)
        omega
    exact min_le_of_right_le ((comp _ (card_le_univ S)).trans
      ((Nat.add_le_add_left (vertices _ _ hu pos) _).trans b))
  apply min_le_of_left_le
  rw [Nat.eq_zero_of_not_pos pos,tsub_zero] at b
  omega

#print axioms envelope_bounds
#print axioms forcing_vertices
#print axioms recovery_vertices

omit [Nontrivial D] in
theorem tighten [Nonempty I] (A : I → D → ℝ) (G : (D → ℕ) → ℝ)
    (Q : Finset (D → ℕ)) (inj : Function.Injective A) (v : positions A G univ Q) :
    ∃ H, (∀ p, same A H p) ∧ (∀ i, ∃ p, high A i p) ∧ positions A H univ Q := by
  choose j _ largest using fun p : D → ℕ =>
    exists_max_image univ (fun i => eval (A i) p) univ_nonempty
  let H := fun p => eval (A (j p)) p
  have h (p) : same A H p := ⟨fun i => largest p i (mem_univ i),j p,rfl⟩
  have sub (x : D → ℝ) (hx : ∀ w ∈ Q, eval x w ≤ H w) :
      ∀ w ∈ Q, eval x w ≤ G w :=
    fun w hw => (hx w hw).trans ((v (j w) (mem_univ _)).1 w hw)
  have p : positions A H univ Q :=
    fun i hi => ⟨fun w _ => (h w).1 i,fun x hx y hy => (v i hi).2 (sub x hx) (sub y hy)⟩
  refine ⟨H,h,?_,p⟩
  intro i
  let T := Q.filter fun w => eval (A i) w = H w
  refine ⟨∑ w ∈ T, w,?_⟩
  intro k ne
  rw [sum_eval,sum_eval]
  have cap (w) (hw : w ∈ T) : eval (A k) w ≤ eval (A i) w :=
    ((h w).1 k).trans_eq (mem_filter.mp hw).2.symm
  apply sum_lt_sum cap
  by_contra! no
  have r := (rank_iff h univ Q).mp p i (mem_univ _)
  have b : vanish (active A H Q i) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have := dimension (active A H Q i)
    omega
  have d : A k - A i ∈ vanish (active A H Q i) := by
    intro w hw
    have hit : w ∈ T := mem_filter.mpr hw
    simp only [eval,Pi.sub_apply,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (le_antisymm (cap w hit) (no w hit))
  rw [b] at d
  exact ne (inj (sub_eq_zero.mp d))

theorem envelope_reduction [Nonempty I] (price : ℕ → ℕ)
    (steps : ∀ t, 1 ≤ t → price (t+1) ≤ price t + 1)
    (bound : ∀ (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ)),
      V.Nonempty → (V : Set (D → ℝ)) ⊆
        ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ →
      price V.card ≤ Q.card)
    (realize : ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧
      Q.card ≤ price (Fintype.card I)) :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (Fintype.card I + price (Fintype.card I)) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (min (Fintype.card I * Fintype.card D) (Fintype.card I + price (Fintype.card I))) := by
  have low (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (h : ∀ p, same A H p)
      (ha : ∀ i, ∃ p, high A i p) :=
    envelope_bounds h ha price steps (fun S E hv pos => by
      rw [←card_image_of_injective S (distinguish ha)]
      apply bound H E _ ((card_pos.mp pos).image _)
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact hv i hi)
  obtain ⟨A,G,Q,inj,hQ,c⟩ := realize
  obtain ⟨H,h,ha,v⟩ := tighten A G Q inj hQ
  obtain ⟨F,force,cf⟩ := (forcing_vertices h ha _).mpr
    ⟨Q,v,Nat.add_le_add_left c (Fintype.card I)⟩
  have ex : ∃ E, Determines A H E ∧ E.card ≤
      min (Fintype.card I * Fintype.card D) (Fintype.card I + price (Fintype.card I)) := by
    apply (recovery_vertices h ha _).mpr
    rcases le_total (Fintype.card I * Fintype.card D)
        (Fintype.card I + price (Fintype.card I)) with l|l
    · exact ⟨∅,∅,by simp [positions],by simp [min_eq_left l]⟩
    exact ⟨univ,Q,v,by simp [min_eq_right l,c]⟩
  obtain ⟨E,det,ce⟩ := ex
  refine ⟨⟨⟨A,H,F,h,ha,force,le_antisymm cf ((low A H h ha F).1 force Fintype.card_ne_zero)⟩,
    ?_⟩,⟨A,H,E,h,ha,det,le_antisymm ce ((low A H h ha E).2 det)⟩,?_⟩
  · rintro _ ⟨B,K,U,g,hb,k,rfl⟩
    exact (low B K g hb U).1 k Fintype.card_ne_zero
  rintro _ ⟨B,K,U,g,hb,k,rfl⟩
  exact (low B K g hb U).2 k

#print axioms tighten
#print axioms envelope_reduction

def basePrice (d k : ℕ) := if k ≤ 1 then d else d+1

omit [Nontrivial D] in
theorem base_bound (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : V.Nonempty) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    basePrice (Fintype.card D) V.card ≤ Q.card := by
  let _ : Nonempty V := ne.to_subtype
  let X := fun i : V => i.val
  obtain ⟨H,law,ha,h⟩ := tighten X G Q Subtype.val_injective
    (fun i _ => vertices i.property)
  let R (i : V) := Q.filter fun w => eval (X i) w = H w
  have ge (i : V) : Fintype.card D ≤ (R i).card := by
    have r := (rank_iff law _ _).mp h i (mem_univ _)
    rw [← r]
    have eq : active X H Q i = ↑(R i) := by ext; simp [active,R]
    rw [eq]
    exact dim_le _
  have sub (i : V) : R i ⊆ Q := filter_subset _ _
  have low := (ge (Classical.arbitrary V)).trans (card_le_card (sub _))
  unfold basePrice
  split
  · exact low
  rename_i many
  suffices Q.card ≠ Fintype.card D by omega
  intro eq
  have all (i : V) : R i = Q := eq_of_subset_of_card_le (sub _) (eq.trans_le (ge i))
  have hits (i : V) (w) (hw : w ∈ Q) : eval (X i) w = H w :=
    (mem_filter.mp (show w ∈ R i by rw [all];exact hw)).2
  obtain ⟨i,j,ij⟩ := Fintype.one_lt_card_iff_nontrivial.mp
    (show 1 < Fintype.card V by simpa using lt_of_not_ge many) |>.exists_pair_ne
  have b : vanish (active X H Q i) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have := dimension (active X H Q i)
    rw [(rank_iff law _ _).mp h i (mem_univ _)] at this
    omega
  have d : X i - X j ∈ vanish (active X H Q i) := by
    intro w hw
    simp only [eval,Pi.sub_apply,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (hw.2.trans (hits j w hw.1).symm)
  rw [b] at d
  exact ij (Subtype.ext (sub_eq_zero.mp d))

theorem base_examples [Nonempty I] (small : Fintype.card I ≤ Fintype.card D) :
    ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧
      Q.card ≤ basePrice (Fintype.card D) (Fintype.card I) := by
  let unit := fun j k : D => if k=j then (1:ℕ) else 0
  let U := univ.image unit
  have cap : U.card ≤ Fintype.card D := card_image_le.trans card_univ.le
  have coord (x : D → ℝ) (j) : eval x (unit j) = x j := by simp [eval,unit,ite_mul]
  have zero (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) {a b : ℝ}
      (ha : 0 < a) (hb : 0 < b) (e : a*x+b*y=0) : x = 0 := by
    exact hx.eq_or_lt.resolve_right fun lt => by
      linarith only [e,mul_neg_of_pos_of_neg ha lt,mul_nonpos_of_nonneg_of_nonpos hb.le hy]
  by_cases one : Fintype.card I ≤ 1
  · refine ⟨fun _ => 0,fun _ => 0,U,fun i j _ => (Fintype.card_le_one_iff.mp one) i j,?_,
      by simpa [basePrice,one] using cap⟩
    intro _ _
    refine ⟨by simp [eval],?_⟩
    rintro x hx y hy ⟨a,b,ha,hb,_,e⟩
    ext j
    have h (z : D → ℝ) (hz : ∀ w ∈ U, eval z w ≤ 0) : z j ≤ 0 :=
      (coord z j).symm.trans_le (hz _ (mem_image_of_mem _ (mem_univ j)))
    exact zero _ _ (h _ hx) (h _ hy) ha hb (congrFun e j)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le small
  let X := fun i : I => fun j : D => if j = f i then (-1 : ℝ) else 0
  let u := fun _ : D => (1:ℕ)
  let Q := insert u U
  let G := fun w : D → ℕ => if w = u then (-1:ℝ) else 0
  have gu (j) : G (unit j) = 0 := by
    have ne : unit j ≠ u := by
      obtain ⟨k,hk⟩ := exists_ne j
      intro eq
      simpa [unit,u,hk] using congrFun eq k
    simp [G,ne]
  have sum (x : D → ℝ) : eval x u = ∑ j, x j := by simp [u,eval]
  have s (i) : eval (X i) u = -1 := by simp [sum,X]
  have neg (x : D → ℝ) (hx : ∀ w ∈ Q, eval x w ≤ G w) (j) : x j ≤ 0 := by
    simpa only [coord,gu] using hx (unit j) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))
  refine ⟨X,G,Q,?_,?_,(card_insert_le _ _).trans (by simp [basePrice,one,cap])⟩
  · intro i j h
    by_contra n
    have ne := f.injective.ne n
    simpa [X,ne] using congrFun h (f i)
  intro i _
  constructor
  · intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · simp [s,G]
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    rw [coord,gu]
    unfold X
    split <;> norm_num
  rintro x hx y hy ⟨a,b,ha,hb,ab,e⟩
  have esum : a * eval x u + b * eval y u = -1 := by
    rw [← s i,← e,sum,sum,sum]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,mul_sum]
  have lo (z : D → ℝ) (hz : ∀ w ∈ Q, eval z w ≤ G w) : eval z u ≤ -1 := by
    simpa [G] using hz u (mem_insert_self _ _)
  have ex : eval x u = -1 := (lo x hx).eq_or_lt.resolve_right fun lt => by
    linarith only [esum,ab,mul_lt_mul_of_pos_left lt ha,mul_le_mul_of_nonneg_left (lo y hy) hb.le]
  have off (j) (hj : j ≠ f i) : x j = 0 :=
    zero _ _ (neg x hx j) (neg y hy j) ha hb (by
      simpa [X,hj] using congrFun e j)
  rw [sum,sum_eq_single (f i) (fun j _ hj => off j hj) (by simp)] at ex
  ext j
  by_cases hj : j = f i
  · simp [hj,ex,X]
  simp [X,hj,off j hj]

#print axioms base_examples
#print axioms base_bound

open Graviterra.Cyclic
theorem small_minima [Nonempty I] (small : Fintype.card I ≤ Fintype.card D) :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (min (Fintype.card I * Fintype.card D) (Fintype.card I + threshold (Fintype.card D) (Fintype.card I))) := by
  have hd : 2 ≤ Fintype.card D := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  have eq : threshold (Fintype.card D) (Fintype.card I) =
      basePrice (Fintype.card D) (Fintype.card I) := by
    have hi := Fintype.card_pos (α := I)
    unfold basePrice
    split
    · rw [show Fintype.card I = 1 by omega,threshold_one]
    apply le_antisymm
    · exact (threshold_iff hd (by omega)).mpr ⟨le_rfl,by rw [simplex hd];omega⟩
    exact ((threshold_iff hd (by omega)).mp (le_refl _)).1
  rw [eq]
  have step (t) (_ : 1 ≤ t) : basePrice (Fintype.card D) (t+1) ≤
      basePrice (Fintype.card D) t + 1 := by
    unfold basePrice
    split_ifs <;> omega
  exact envelope_reduction _ step base_bound (base_examples small)

theorem cyclic_reduction [Nonempty I]
    (bound : ∀ (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ)),
      2 ≤ V.card → (V : Set (D → ℝ)) ⊆
        ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ →
      V.card+1 ≤ F (Fintype.card D) Q.card)
    (realize : Fintype.card D < Fintype.card I →
      ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧
        Q.card ≤ threshold (Fintype.card D) (Fintype.card I)) :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (min (Fintype.card I * Fintype.card D) (Fintype.card I + threshold (Fintype.card D) (Fintype.card I))) := by
  rcases le_or_gt (Fintype.card I) (Fintype.card D) with small|large
  · exact small_minima small
  have hd : 2 ≤ Fintype.card D := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  apply envelope_reduction (threshold (Fintype.card D)) (fun _ => growth hd) _ (realize large)
  intro G Q V ne hv
  have b := base_bound G Q V ne hv
  unfold basePrice at b
  have pos := card_pos.mpr ne
  split at b
  · rwa [show V.card = 1 by omega,threshold_one]
  exact (threshold_iff hd (by omega)).mpr ⟨b,bound G Q V (by omega) hv⟩

#print axioms small_minima
#print axioms cyclic_reduction
end Graviterra.Ties
end


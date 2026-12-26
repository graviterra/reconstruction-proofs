module
public import TetraStereo.ClosureCompression
public import TetraStereo.ClosureReading

@[expose] public section
/-!
# Graviterra • Recovering all attainable finite-horizon hiding requests

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Cycles
open Graviterra.Capped Finset
open scoped Classical
variable {D V : Type} [Fintype V] {C : Set V → Set V} {A : Set V} {i : V}
    {s : V → D → ℝ} {n T : ℕ}

/-- One worst table for each target works simultaneously on all rival sets
and all budgets up through T, over arbitrary finite real presentations. -/
theorem reverse [Fintype D] (model : Models C s) (cl : Closed C) (le : n ≤ T)
    (win : Win (worst C i T) i A n) : Win s i A n := by
  obtain ⟨y,sy,wy⟩ := win
  let b := margin (worst C i T) i y
  have yf : Feasible A (benefit (worst C i T) i) b n := ⟨y,sy,fun _ _ => le_rfl⟩
  obtain ⟨x,sx,wx⟩ := worst_to_pencil cl (Nat.cast_nonneg _) yf
  have pos (a : V) (ha : a ∈ A) : 0 < ∑ z, (x z : ℝ) * pencil C i T a z :=
    (wy a ha).trans_le (wx a ha)
  have safe (z : Poles C i) (hz : 0 < x z) (a : V) (ha : a ∈ A) :
      a ∈ C (insert i z.val) := by
    by_contra out
    have miss : a ∉ z.val := fun h => out (cl.ext _ (Or.inr h))
    have each (u : Poles C i) : (x u : ℝ) * pencil C i T a u ≤
        (x u : ℝ) - (if u = z then (T : ℝ) else 0) := by
      by_cases eq : u = z
      · subst u
        simp [pencil,coeff,miss,out]
        have more : (1 : ℝ) ≤ x z := by exact_mod_cast hz
        linarith [mul_nonneg (sub_nonneg.mpr more) (Nat.cast_nonneg (α := ℝ) T)]
      · rw [ite_eq_right eq,sub_zero]
        apply mul_le_of_le_one_right (Nat.cast_nonneg _)
        unfold pencil coeff
        split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) T]
    have bound := sum_le_sum (s := univ) (fun u _ => each u)
    rw [sum_sub_distrib,← Nat.cast_sum] at bound
    simp only [sum_ite_eq',mem_univ,ite_true] at bound
    exact (pos a ha).not_ge (bound.trans (sub_nonpos.mpr (by exact_mod_cast sx.trans le)))
  choose f hf using fun z : Poles C i => probe model
    (show i ∉ C z.val by rw [z.property.1];exact z.property.2.1)
  let U := univ.filter (fun z => 0 < x z)
  let W := U.image f
  have sz : U.card ≤ n := by
    have h : ∑ _ ∈ U, (1 : ℕ) ≤ ∑ z ∈ U, x z := sum_le_sum fun _ hz => (mem_filter.mp hz).2
    simpa using h.trans ((sum_le_sum_of_subset (subset_univ U)).trans sx)
  refine ⟨fun d => if d ∈ W then 1 else 0,?_,?_⟩
  · simpa using (show W.card ≤ n from card_image_le.trans sz)
  intro a ha
  have gain : ∃ z ∈ U, a ∈ z.val := by
    by_contra! none
    apply (pos a ha).not_ge
    apply sum_nonpos
    intro z _
    by_cases zero : x z = 0
    · simp [zero]
    apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    have miss := none z (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero zero⟩)
    simp only [pencil,coeff,ite_eq_right miss]
    split <;> simp
  obtain ⟨z,hz,mem⟩ := gain
  apply sum_pos'
  · intro d _
    by_cases yes : d ∈ W
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp yes
      apply mul_nonneg (Nat.cast_nonneg _)
      exact sub_nonneg.mpr (through model (hf u) (safe u (mem_filter.mp hu).2 _ ha))
    · simp [yes]
  · exact ⟨f z,mem_univ _,by simpa [show f z ∈ W from mem_image_of_mem f hz] using hf z a mem⟩

def Available (C : Set V → Set V) (i : V) (A : Set V) (n : ℕ) :=
  ∃ (D : Type) (_ : Fintype D) (s : V → D → ℝ), Models C s ∧ ¬ Win s i A n

def Represents {J : Type} {D : J → Type} [∀ j, Fintype (D j)] (C : Set V → Set V) (T : ℕ) (s : ∀ j, V → D j → ℝ) :=
  (∀ j, Models C (s j)) ∧ ∀ i A n, n ≤ T → Available C i A n → ∃ j, ¬ Win (s j) i A n

theorem linear (cl : Closed C) (T : ℕ) :
    ∃ s : V → V → Cut C → ℝ, Represents (D := fun _ => Cut C) C T s ∧
      ∀ j a d, ∃ z : ℕ, s j a d = z := by
  refine ⟨fun i => worst C i T,⟨fun i => (admissible cl i Set.univ (Nat.cast_nonneg T)).model,
    ?_⟩,fun i => worst_integral _ i T⟩
  rintro i A n le ⟨D,_,s,model,hidden⟩
  exact ⟨i,fun win => hidden (reverse model cl le win)⟩


namespace Compress
variable {P : Type}

def singles (P : Type) := {X : Set P | X.Subsingleton}

theorem simplicial (P : Type) : Complex (singles P) :=
  ⟨Set.subsingleton_empty,fun _ => Set.subsingleton_singleton,
    fun {_ _} sub small => Set.Subsingleton.anti small sub⟩

theorem two_in_group (g : Group (singles P)) :
    ∃ x y, g.val = {x,y} := by
  rcases g.property.2.2 with ⟨X,fr,eq⟩|⟨i,_,eq⟩
  · obtain ⟨a,ha,b,hb,ne⟩ := fr.1
    have sub : ({a,b} : Set P) ⊆ X :=
      Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
    have no : ({a,b} : Set P) ∉ singles P :=
      fun small => ne (small (by simp) (by simp))
    have same := Set.Subset.antisymm (fr.2.2.2 _ sub no) sub
    exact ⟨some a,some b,by simp [eq,same]⟩
  · exact ⟨_,_,eq⟩

variable [Fintype P]

theorem quadratic (P : Type) [Fintype P] :
    Fintype.card (Inc (singles P)) ≤ (Fintype.card P + 1)^2 := by
  let f (v : Inc (singles P)) := (own v, own (step v))
  have labels (v : Inc (singles P)) : (grp v).val = {own v,own (step v)} := by
    obtain ⟨x,y,eq⟩ := two_in_group (grp v)
    have a : own v ∈ (grp v).val := v.property
    have b : own (step v) ∈ (grp v).val := (step v).property
    rw [eq] at a b ⊢
    have diff := step_diff v
    ext u
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a b ⊢
    grind
  have inj : Function.Injective f := by
    intro a b h
    have eq := Prod.mk.inj h
    apply inc_eq _ eq.1
    exact Subtype.ext (by rw [labels,labels,eq.1,eq.2])
  simpa [pow_two] using Fintype.card_le_of_injective f inj

theorem count_bound {L T e : ℕ} (small : L ≤ 2^e) :
    count T L ≤ 2^(2*T+1)*(e*(T+1)+1) := by
  have pow : L^T*L < 2^(e*(T+1)+1) := by
    rw [← pow_succ,pow_succ (2 : ℕ), pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left small (T+1)) (by
      have : 0 < (2^e)^(T+1) := by positivity
      omega)
  have bound := Nat.log_lt_of_lt_pow' (by omega : e*(T+1)+1 ≠ 0) pow
  exact Nat.mul_le_mul_left _ bound

theorem general_count (K : Set (Set P)) (T : ℕ) :
    count T (Fintype.card (Inc K)) ≤ 2^(2*T+1)*(2*(Fintype.card P+1)*(T+1)+1) := by
  apply count_bound
  have pairs := Fintype.card_subtype_le (fun p : Group K × Option P => p.2 ∈ p.1.val)
  change Fintype.card (Inc K) ≤ _ at pairs
  apply pairs.trans
  rw [Fintype.card_prod,Fintype.card_option,two_mul,pow_add]
  apply Nat.mul_le_mul
  · have h : Fintype.card (Group K) ≤ Fintype.card (Set (Option P)) :=
      Fintype.card_subtype_le _
    simpa using h
  · exact (Nat.lt_two_pow_self).le

def Hard (P : Type) (J : Type) (C : Set (P ⊕ J) → Set (P ⊕ J)) :=
  (∀ i : P, Available C (.inl i) (questions P J) 2) ∧
  ∀ (D : Type) (_ : Fintype D) (s : P ⊕ J → D → ℝ), Models C s →
    {i : P | ¬ Win s (.inl i) (questions P J) 2}.Subsingleton

theorem truncated_hard [Nonempty P] :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
      (C : Set (P ⊕ J) → Set (P ⊕ J)), Closed C ∧ Hard P J C ∧
      Fintype.card J ≤ 32 * (2*(Nat.log 2 (Fintype.card P+1)+1)*3+1) := by
  let K := singles P
  let T := 2
  let J := Fin (count T (Fintype.card (Inc K)))
  obtain ⟨v,_⟩ := includes (K := K) (Classical.arbitrary P)
  let _ : Nonempty (Inc K) := ⟨v⟩
  obtain ⟨B,en⟩ := enough (step (K := K)) (fun u h => step_diff u (congrArg own h))
    (by decide : 0 < 2)
  obtain ⟨j,_⟩ := en.sep (step v) v (fun h => step_diff v (congrArg own h))
  refine ⟨J,inferInstance,⟨j⟩,visible B,normalized _,⟨?_,?_⟩,?_⟩
  · intro i
    let t (a : P) : ℕ := if a = i then 1 else 0
    have ok : allowed K t := by
      have eq : {a | 0 < t a} = {i} := by ext x;by_cases e : x = i <;> simp [t,e]
      unfold allowed;rw [eq];exact (simplicial P).single i
    obtain ⟨D,_,s,model,first⟩ := (truncated en (simplicial P) le_rfl t).mpr ok
    exact ⟨D,inferInstance,s,model,fun w => by
      have le := (first i 2 le_rfl).mp w
      simp [t] at le⟩
  · intro D _ s model
    exact no_cycle en (simplicial P) model _ (fun _ h => h)
  · rw [show Fintype.card J = _ from Fintype.card_fin _]
    apply count_bound (T := 2)
    rw [two_mul,pow_add]
    exact (quadratic P).trans (by rw [pow_two]; gcongr <;>
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)


omit [Fintype P] in
theorem padding {J H : Type} {C : Set (P ⊕ J) → Set (P ⊕ J)} (cl : Closed C)
    (hard : Hard P J C) (ρ : H → J) (sur : Function.Surjective ρ) :
    Hard P H (pull (Sum.map id ρ) C) := by
  let f : P ⊕ H → P ⊕ J := Sum.map id ρ
  have onto : Function.Surjective f := by
    rintro (a|j)
    · exact ⟨.inl a,rfl⟩
    · obtain ⟨h,rfl⟩ := sur j
      exact ⟨.inr h,rfl⟩
  have eq : f '' questions P H = questions P J := by
    ext x
    constructor
    · rintro ⟨_,⟨h,rfl⟩,rfl⟩
      exact ⟨ρ h,rfl⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨h,rfl⟩ := sur j
      exact ⟨_,⟨h,rfl⟩,rfl⟩
  have w {D : Type} [Fintype D] (s : P ⊕ J → D → ℝ) (i : P) :
      Win (s ∘ f) (.inl i) (questions P H) 2 ↔ Win s (.inl i) (questions P J) 2 := by
    rw [pull_win,eq]
    rfl
  constructor
  · intro i
    obtain ⟨D,_,s,model,hidden⟩ := hard.1 i
    exact ⟨D,inferInstance,s ∘ f,pull_model model,fun h => hidden ((w s i).mp h)⟩
  · intro D _ s model
    obtain ⟨u,mu,rfl⟩ := descend cl onto model
    simpa only [w] using hard.2 D inferInstance u mu

theorem lower_bound {J Y : Type} [Fintype J] [Fintype Y] {D : Y → Type}
    [∀ j, Fintype (D j)] {C : Set (P ⊕ J) → Set (P ⊕ J)} (hard : Hard P J C)
    {s : ∀ y, P ⊕ J → D y → ℝ} (rep : Represents C T s) (ht : 2 ≤ T) :
    Fintype.card P ≤ Fintype.card Y := by
  choose f hf using fun i => rep.2 _ _ 2 ht (hard.1 i)
  apply Fintype.card_le_of_injective f
  intro i j eq
  have h := hf i
  rw [eq] at h
  exact hard.2 _ _ _ (rep.1 (f j)) h (hf j)

def overhead (N : ℕ) := 32 * (2*(Nat.log 2 (N+1)+1)*3+1)

/-- Explicit N−O(log N) lower bound for every N larger than the stated
overhead. The competing tables can all have different finite alphabets. -/
theorem sharp_order (N : ℕ) (hN : overhead N < N) :
    ∃ (V : Type) (_ : Fintype V) (C : Set V → Set V), Fintype.card V = N ∧ Closed C ∧
      ∀ (T : ℕ), 2 ≤ T → ∀ (Y : Type) (_ : Fintype Y) (D : Y → Type)
        (_ : ∀ y, Fintype (D y)) (s : ∀ y, V → D y → ℝ),
        Represents C T s → N - overhead N ≤ Fintype.card Y := by
  let P := Fin (N - overhead N)
  let H := Fin (overhead N)
  let _ : Nonempty P := ⟨⟨0,by omega⟩⟩
  obtain ⟨J,_,_,C,cl,hard,small⟩ := truncated_hard (P := P)
  have le : Fintype.card J ≤ Fintype.card H := by
    apply small.trans
    unfold P H overhead
    rw [Fintype.card_fin,Fintype.card_fin]
    gcongr
    exact Nat.sub_le _ _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  have sur := (Function.leftInverse_invFun e.injective).surjective
  have hp := padding cl hard _ sur
  refine ⟨P ⊕ H,inferInstance,pull (Sum.map id (Function.invFun e)) C,?_,pull_closed cl,?_⟩
  · simp [P,H];omega
  · intro T ht Y _ D _ s rep
    simpa [P] using lower_bound hp rep ht

end Compress
end Graviterra.Cycles

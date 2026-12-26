module
public import TetraStereo.ClosurePeel

@[expose] public section
/-!
# Graviterra • Cardinality and algebraic degree in each charged round

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Capped.Peel
open Graviterra.Absorption Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {P N : J → Set I} {r : ℝ}
variable {B S : Set I}

def safe (P N : J → Set I) (B L : Set I) (j : J) :=
  ∀ i ∈ B, i ∉ L → ¬ active P N i j

def part (P N R : J → Set I) (B L : Set I) (j : J) : Set L :=
  {a | safe P N B L j ∧ a.val ∈ R j}

omit [Fintype I] [Fintype J] in
theorem inside {L : Set I} (i : L) (j : J) (t : ℝ) :
    rowGap (part P N P B L) (part P N N B L) t i j =
      if safe P N B L j then rowGap P N t i.val j else 0 := by
  by_cases h : safe P N B L j <;> simp [rowGap,part,h]

omit [Fintype I] in
theorem impossible (fail : Dead P N r B) {L : Set I} (sub : L ⊆ B) (ne : L.Nonempty) :
    ¬ Positive (part P N P B L) (part P N N B L) r := by
  rintro ⟨y,nn,win⟩
  let x (j : J) := if safe P N B L j then y j else 0
  have yes (i : L) : 0 < score P N r x i.val := by
    simpa only [inside,x,score,ite_mul,mul_ite,zero_mul,mul_zero] using win i
  have ok : OK P N r B x := by
    refine ⟨fun j => by unfold x;split;exact nn _;exact le_rfl,?_⟩
    intro i hi
    by_cases mem : i ∈ L
    · exact (yes ⟨i,mem⟩).le
    apply sum_nonneg
    intro j _
    by_cases h : safe P N B L j
    · have off := h i hi mem
      simp [rowGap,show i ∉ P j from fun g => off (.inl g),
        show i ∉ N j from fun g => off (.inr g)]
    · simp [x,h]
  obtain ⟨i,hi⟩ := ne
  exact (yes ⟨i,hi⟩).not_ge (fail x ok i (sub hi))

omit [Fintype I] in
theorem useful (pos : 0 < r) {t : ℝ} (ht : 0 ≤ t) (lt : t < r)
    {x : J → ℝ} (ok : OK P N r B x) (i : charged P N r B) :
    0 ≤ score (part P N P B (charged P N r B)) (part P N N B (charged P N r B)) t x i ∧
    ((∃ j, 0 < x j ∧ active P N i.val j) →
      0 < score (part P N P B (charged P N r B)) (part P N N B (charged P N r B)) t x i) := by
  let L := charged P N r B
  let c := (1 + t/r)/2
  have small : t/r < 1 := (div_lt_one pos).mpr lt
  have nn : 0 ≤ c := by unfold c;positivity
  have cp : c < 1 := by unfold c;linarith
  have big : t < c*r := by unfold c;rw [div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ pos.ne'];linarith
  let f (j : J) := c * (x j * rowGap P N r i.val j)
  let g (j : J) := x j * rowGap (part P N P B L) (part P N N B L) t i j
  have strict (j) (hj : 0 < x j) (touch : active P N i.val j) : f j < g j := by
    have safej : safe P N B L j := fun a ha no mem => no ⟨ha,x,ok,j,hj,mem⟩
    unfold f g
    rw [inside,ite_eq_left safej,mul_left_comm]
    apply mul_lt_mul_of_pos_left _ hj
    by_cases gain : i.val ∈ P j
    · simpa [rowGap,gain]
    · simpa [rowGap,gain,Or.resolve_left touch gain]
  have le (j : J) : f j ≤ g j := by
    rcases (ok.1 j).eq_or_lt with zero|h
    · simp [f,g,← zero]
    by_cases act : active P N i.val j
    · exact (strict _ h act).le
    simp [f,g,part,rowGap,show i.val ∉ P j from fun e => act (.inl e),
      show i.val ∉ N j from fun e => act (.inr e)]
  have base : 0 ≤ ∑ j, f j := by
    unfold f
    rw [← mul_sum]
    exact mul_nonneg nn (ok.2 i.val i.property.1)
  refine ⟨base.trans (sum_le_sum fun j _ => le j),?_⟩
  rintro ⟨j,h,act⟩
  exact base.trans_lt (sum_lt_sum (fun a _ => le a) ⟨j,mem_univ _,strict j h act⟩)

theorem layer (fail : Dead P N r B) (ne : (charged P N r B).Nonempty) (pos : 0 < r)
    (dis : ∀ j, Disjoint (P j) (N j)) :
    1 + max r (1/r) ≤ (Fintype.card (charged P N r B) : ℝ) ∧
    IsAlgebraic ℚ r ∧ (minpoly ℚ r).natDegree ≤ Fintype.card (charged P N r B) := by
  let L := charged P N r B
  let _ : Nonempty L := Set.nonempty_coe_sort.mpr ne
  let U := part P N P B L
  let V := part P N N B L
  have separate (j : J) : Disjoint (U j) (V j) :=
    Set.disjoint_left.mpr fun _ hp hn => Set.disjoint_left.mp (dis j) hp.2 hn.2
  have no : ¬ Positive U V r := impossible fail (fun _ h => h.1) ne
  have pick (a : L) : ∃ x, OK P N r B x ∧ ∃ j, 0 < x j ∧ active P N a.val j := a.property.2
  choose x ok touch using pick
  obtain ⟨i⟩ := (inferInstance : Nonempty L)
  obtain ⟨j,_⟩ := touch i
  let _ : Nonempty J := ⟨j⟩
  have below (t : ℝ) (ht : 0 ≤ t) (lt : t < r) : Positive U V t := by
    refine ⟨fun j => ∑ a, x a j,fun j => sum_nonneg fun a _ => (ok a).1 j,?_⟩
    intro a
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_pos' (fun b _ => (useful pos ht lt (ok b) a).1)
      ⟨a,mem_univ _,(useful pos ht lt (ok a) a).2 (touch a)⟩
  have degree := critical_degree separate below pos no
  exact ⟨dimension_bound pos below no,degree.1,degree.2.1⟩


inductive Run (P N : J → Set I) (r : ℝ) : Set I → ℕ → Prop
  | stop {S : Set I} : blocked P N r S = ∅ → Run P N r S 0
  | next {S : Set I} {h : ℕ} : (blocked P N r S).Nonempty →
      Run P N r (blocked P N r S \ charged P N r (blocked P N r S)) h → Run P N r S (h+1)

theorem terminate_joint (pos : 0 < r) (dis : ∀ j, Disjoint (P j) (N j))
    (below : ∀ t, 0 ≤ t → t < r → Positive P N t)
    (no : ¬ Positive P N r) :
    ∃ h, Run P N r Set.univ h ∧ 1 ≤ h ∧
      h * max (1 + max r (1/r)) ((minpoly ℚ r).natDegree : ℝ) ≤ (Fintype.card I : ℝ) := by
  let d := max (1 + max r (1/r)) ((minpoly ℚ r).natDegree : ℝ)
  have dp : 0 < d := (add_pos zero_lt_one (pos.trans_le (le_max_left _ _))).trans_le
    (le_max_left _ _)
  have bound (n : ℕ) (S : Set I) (le : Nat.card S ≤ n) :
      ∃ h, Run P N r S h ∧ (h : ℝ) * d ≤ Nat.card S := by
    induction n using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      let B := blocked P N r S
      rcases B.eq_empty_or_nonempty with empty|ne
      · exact ⟨0,.stop empty,by simp⟩
      let L := charged P N r B
      have inc : L ⊆ B := fun _ h => h.1
      have bs : B ⊆ S := fun _ h => h.1
      have touch := progress below pos ne
      have localBound := layer (dead P N r S) touch pos dis
      have big : d ≤ (Fintype.card L : ℝ) :=
        max_le localBound.1 (by exact_mod_cast localBound.2.2)
      let R : Set I := B \ L
      have count : Nat.card R + Fintype.card L ≤ Nat.card S := by
        have sub : L.toFinset ⊆ B.toFinset := by simpa using inc
        have sub' : B.toFinset ⊆ S.toFinset := by simpa using bs
        have key := (card_sdiff_add_card_eq_card sub).le.trans (card_le_card sub')
        simpa only [Nat.card_eq_fintype_card,R,← Set.toFinset_sdiff,Set.toFinset_card] using key
      have positive : 0 < Fintype.card L := by exact_mod_cast dp.trans_le big
      obtain ⟨h,run,small⟩ := ih (Nat.card R) (by omega) R le_rfl
      refine ⟨h+1,.next ne run,?_⟩
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (add_le_add small big).trans (by exact_mod_cast count)
  obtain ⟨h,run,cost⟩ := bound _ Set.univ le_rfl
  refine ⟨h,run,?_,by simpa [d,Nat.card_eq_fintype_card] using cost⟩
  cases run with
  | stop empty =>
    obtain ⟨x,ok,win⟩ := free P N r Set.univ
    exact False.elim (no ⟨x,ok.1,fun i => win i trivial (by simp [empty])⟩)
  | next => omega

theorem terminate (pos : 0 < r) (dis : ∀ j, Disjoint (P j) (N j))
    (below : ∀ t, 0 ≤ t → t < r → Positive P N t)
    (no : ¬ Positive P N r) :
    ∃ h, Run P N r Set.univ h ∧ 1 ≤ h ∧
      h * (1 + max r (1/r)) ≤ (Fintype.card I : ℝ) := by
  obtain ⟨h,run,ge,le⟩ := terminate_joint pos dis below no
  exact ⟨h,run,ge,(mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)).trans le⟩

end Graviterra.Capped.Peel

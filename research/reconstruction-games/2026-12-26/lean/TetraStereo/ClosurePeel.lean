module
public import TetraStereo.ClosureFrontier

@[expose] public section
/-!
# Graviterra • Free and charged rounds at the finite threshold

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Capped.Peel
open Graviterra.Absorption Finset Filter Topology
open scoped Classical

variable {I J : Type} [Fintype J] {P N : J → Set I} {r : ℝ}
variable {B S : Set I}

def score (P N : J → Set I) (r : ℝ) (x : J → ℝ) (i : I) :=
  ∑ j, x j * rowGap P N r i j
def OK (P N : J → Set I) (r : ℝ) (S : Set I) (x : J → ℝ) :=
  (∀ j, 0 ≤ x j) ∧ ∀ i ∈ S, 0 ≤ score P N r x i
def blocked (P N : J → Set I) (r : ℝ) (S : Set I) :=
  {i ∈ S | ∀ x, OK P N r S x → score P N r x i ≤ 0}
def active (P N : J → Set I) (i : I) (j : J) := i ∈ P j ∨ i ∈ N j
def charged (P N : J → Set I) (r : ℝ) (B : Set I) :=
  {i ∈ B | ∃ x, OK P N r B x ∧ ∃ j, 0 < x j ∧ active P N i j}
def Dead (P N : J → Set I) (r : ℝ) (B : Set I) :=
  ∀ x, OK P N r B x → ∀ i ∈ B, score P N r x i ≤ 0

variable [Fintype I]

theorem free (P N : J → Set I) (r : ℝ) (S : Set I) :
    ∃ y, OK P N r S y ∧ ∀ i ∈ S, i ∉ blocked P N r S → 0 < score P N r y i := by
  have each (i : I) :
      ∃ x, OK P N r S x ∧ (i ∈ S → i ∉ blocked P N r S → 0 < score P N r x i) := by
    by_cases good : i ∈ S ∧ i ∉ blocked P N r S
    · obtain ⟨x,ok,win⟩ : ∃ x, OK P N r S x ∧ 0 < score P N r x i := by
        by_contra! h
        exact good.2 ⟨good.1,h⟩
      exact ⟨x,ok,fun _ _ => win⟩
    · exact ⟨0,by simp [OK,score],fun h no => False.elim (good ⟨h,no⟩)⟩
  choose x ok pos using each
  let y (j : J) := ∑ i, x i j
  have le (i : I) (hi : i ∈ S) : score P N r (x i) i ≤ score P N r y i := by
    unfold y score
    simp only [sum_mul]
    rw [sum_comm (f := fun j a => x a j * rowGap P N r i j)]
    exact single_le_sum (fun a _ => (ok a).2 i hi) (mem_univ _)
  exact ⟨y,⟨fun j => sum_nonneg (fun i _ => (ok i).1 _),
    fun i hi => ((ok i).2 _ hi).trans (le i hi)⟩,fun i hi out => (pos i hi out).trans_le (le i hi)⟩

theorem dead (P N : J → Set I) (r : ℝ) (S : Set I) : Dead P N r (blocked P N r S) := by
  obtain ⟨y,ok,pos⟩ := free P N r S
  intro x hx i hi
  let c (a : I) := -(score P N r x a) / score P N r y a
  obtain ⟨a,_,large⟩ := univ.exists_max_image c ⟨i,mem_univ _⟩
  let t := max (c a) 0
  let z (j : J) := x j + t*y j
  have nn : 0 ≤ t := le_max_right _ _
  have eval (b : I) : score P N r z b = score P N r x b + t*score P N r y b := by
    simp only [score,z,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  have good : OK P N r S z := by
    refine ⟨fun j => add_nonneg (hx.1 _) (mul_nonneg nn (ok.1 _)),?_⟩
    intro b hb
    rw [eval]
    by_cases h : b ∈ blocked P N r S
    · exact add_nonneg (hx.2 b h) (mul_nonneg nn (ok.2 _ hb))
    have le : c b ≤ t := (large b (mem_univ _)).trans (le_max_left _ _)
    exact neg_le_iff_add_nonneg'.mp ((div_le_iff₀ (pos b hb h)).mp le)
  have neg := hi.2 z good
  rw [eval] at neg
  linarith [mul_nonneg nn (ok.2 i hi.1)]

variable (below : ∀ t, 0 ≤ t → t < r → Positive P N t)
include below

theorem progress (pos : 0 < r) (ne : B.Nonempty) : (charged P N r B).Nonempty := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨y,_,win⟩ := below 0 le_rfl pos
  have use : ∃ j, active P N a j := by
    by_contra! h
    apply (win a).not_ge
    exact sum_nonpos fun j _ => by simp [rowGap,show a ∉ P j from fun f => h j (.inl f)]
  obtain ⟨k,hk⟩ := use
  let _ : Nonempty J := ⟨k⟩
  let live (j : J) := ∃ i ∈ B, active P N i j
  let M (i : I) (j : J) := if live j then if i ∈ B then -rowGap P N r i j else 0 else 1
  rcases Game.alternative M with ⟨x,strict⟩|⟨z,le⟩
  · let w (i : I) := if i ∈ B then x.p i else 0
    have nn (i) : 0 ≤ w i := by unfold w;split;exact x.nonneg _;exact le_rfl
    have neg (j : J) (h : live j) :
        (∑ i, w i * rowGap P N r i j) < 0 := by
      have eq (i) : x.p i * M i j = -(w i * rowGap P N r i j) := by
        by_cases mem : i ∈ B <;> simp [M,h,w,mem]
      simpa only [eq,sum_neg_distrib,neg_pos] using strict j
    have more : ∃ i, 0 < w i := by
      by_contra! h
      have zero (i) := (h i).antisymm (nn i)
      simpa [zero] using neg k ⟨a,ha,hk⟩
    have near (j) : ∀ᶠ t in 𝓝[<] r, (∑ i, w i * rowGap P N t i j) ≤ 0 := by
      by_cases h : live j
      · let f (t : ℝ) := ∑ i, w i * rowGap P N t i j
        have cont : Continuous f := by
          apply continuous_finsetSum
          intro i _
          apply continuous_const.mul
          unfold rowGap
          split_ifs <;> fun_prop
        exact ((cont.continuousAt.eventually (gt_mem_nhds (neg j h))).filter_mono
          nhdsWithin_le_nhds).mono fun _ d => le_of_lt d
      · apply Eventually.of_forall
        intro t
        apply sum_nonpos
        intro i _
        by_cases mem : i ∈ B
        · have off := show ¬ active P N i j from fun u => h ⟨i,mem,u⟩
          simp [rowGap,show i ∉ P j from fun f => off (.inl f),show i ∉ N j from fun f => off (.inr f)]
        · simp [w,mem]
    have h1 : ∀ᶠ t in 𝓝[<] r, 0 < t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds pos)
    have h2 : ∀ᶠ t in 𝓝[<] r, t < r := self_mem_nhdsWithin
    obtain ⟨t,ht,lt,bound⟩ := (h1.and (h2.and (eventually_all.mpr near))).exists
    obtain ⟨v,nv,hs⟩ := below t ht.le lt
    obtain ⟨i,hi⟩ := more
    have gt : 0 < ∑ i, w i * ∑ j, v j * rowGap P N t i j :=
      sum_pos' (fun l _ => mul_nonneg (nn l) (hs l).le)
        ⟨i,mem_univ _,mul_pos hi (hs _)⟩
    simp only [mul_sum] at gt
    rw [sum_comm] at gt
    exact False.elim (gt.not_ge (sum_nonpos fun j _ => by
      simpa only [mul_sum,mul_assoc,mul_left_comm,mul_comm] using
        mul_nonpos_of_nonneg_of_nonpos (nv j) (bound j)))
  · have ok : OK P N r B z.p := by
      refine ⟨z.nonneg,?_⟩
      intro i hi
      have step (j) : -(z.p j * rowGap P N r i j) ≤ z.p j * M i j := by
        by_cases h : live j
        · simp [M,h,hi]
        · have off := show ¬ active P N i j from fun u => h ⟨i,hi,u⟩
          simp [M,h,rowGap,show i ∉ P j from fun f => off (.inl f),
            show i ∉ N j from fun f => off (.inr f),z.nonneg]
      simpa [score] using (sum_le_sum (s := univ) fun j _ => step j).trans (le i)
    have yes : ∃ j, 0 < z.p j ∧ live j := by
      by_contra! miss
      have eq (j) : z.p j * M a j = z.p j := by
        rcases (z.nonneg j).eq_or_lt with hz|hp
        · simp [← hz]
        · simp [M,miss j hp]
      have impossible := le a
      simp only [eq,z.prob] at impossible
      linarith
    obtain ⟨j,hj,i,hi,touch⟩ := yes
    exact ⟨i,hi,z.p,ok,j,hj,touch⟩

end Graviterra.Capped.Peel

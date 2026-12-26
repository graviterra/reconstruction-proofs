module
public import TetraStereo.ClosurePencil
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Graviterra • Joint permanence for every inference

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A single refinement of any given finite presentation of a normalized closure
realizes all permanently attainable inferences simultaneously.
-/

noncomputable section
namespace Graviterra.Capped
open Finset
open scoped Classical
variable {V D E : Type} {C : Set V → Set V} {s : V → D → ℝ} {i : V}
variable {A B X : Set V}

def margin [Fintype D] (s : V → D → ℝ) (i : V) (x : D → ℕ) (a : V) :=
  ∑ d, (x d : ℝ) * (s i d - s a d)

def Hidden [Fintype D] (s : V → D → ℝ) (i : V) (A : Set V) : Prop :=
  ¬ ∃ x : D → ℕ, ∀ a ∈ A, 0 < margin s i x a

def Obstacle (C : Set V → Set V) (i : V) (A : Set V) : Prop :=
  ∃ B : Set V, B ⊆ A ∧ B.Nonempty ∧
    ∀ F, C F = F → i ∉ F → B ⊆ C (insert i F) → ∀ a ∈ B, a ∉ F

theorem probe (model : Models C s) (miss : i ∉ C X) :
    ∃ d, ∀ a ∈ X, s a d < s i d := by
  rw [model] at miss
  push Not at miss
  exact miss

theorem through (model : Models C s) {d : D} (h : ∀ a ∈ X, s a d < s i d)
    {a : V} (ha : a ∈ C (insert i X)) : s a d ≤ s i d := by
  obtain ⟨u,hu,le⟩ := (model _ _).mp ha d
  rcases hu with rfl|hu
  · exact le
  · exact le.trans (h _ hu).le

theorem obstruction [Fintype V] [Fintype D] (model : Models C s)
    (hid : Hidden s i A) : Obstacle C i A := by
  let T : Set (Set V) := {Z | Z ⊆ A ∧ Hidden s i Z}
  obtain ⟨B,⟨ba,bhid⟩,small⟩ :=
    T.toFinite.exists_minimal ⟨A,Set.Subset.rfl,hid⟩
  have ne : B.Nonempty := by
    by_contra h
    exact bhid ⟨0,fun a ha => False.elim (h ⟨a,ha⟩)⟩
  refine ⟨B,ba,ne,?_⟩
  intro F hF hi sub b hb bf
  have nh : ¬ Hidden s i (B \ F) := fun bad =>
    (small (show B \ F ∈ T from ⟨fun _ ha => ba ha.1,bad⟩)
      (show B \ F ⊆ B from fun _ ha => ha.1) hb).2 bf
  unfold Hidden at nh
  obtain ⟨x,hx⟩ := not_not.mp nh
  obtain ⟨d,hd⟩ := probe model (show i ∉ C F by rw [hF]; exact hi)
  let f (a : V) := -margin s i x a / (s i d - s a d)
  obtain ⟨a,_,maxa⟩ := (univ : Finset V).exists_max_image f ⟨b, mem_univ _⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (f a)
  let y (j : D) := x j + if j = d then n else 0
  apply bhid
  refine ⟨y,?_⟩
  intro z hz
  have eq : margin s i y z = margin s i x z + (n : ℝ) * (s i d - s z d) := by
    simp [margin,y,add_mul,sum_add_distrib,ite_mul]
  rw [eq]
  by_cases zf : z ∈ F
  · have h := (div_lt_iff₀ (sub_pos.mpr (hd z zf))).mp
      ((maxa z (mem_univ _)).trans_lt hn)
    linarith
  · exact add_pos_of_pos_of_nonneg (hx z ⟨hz,zf⟩)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (through model hd (sub hz))))

/-- A chain saturated among the closed sets. -/
structure Saturated (C : Set V → Set V) (L : Set (Set V)) : Prop where
  fix : ∀ X ∈ L, C X = X
  chain : ∀ X ∈ L, ∀ Y ∈ L, X ⊆ Y ∨ Y ⊆ X
  full : ∀ Y, C Y = Y → (∀ X ∈ L, X ⊆ Y ∨ Y ⊆ X) → Y ∈ L

def initial (s : V → D → ℝ) (d : D) : Set (Set V) :=
  {X | ∃ t : ℝ, X = {a | s a d < t}}

theorem saturate [Finite V] (cl : Closed C) (model : Models C s) (d : D) :
    ∃ L, Saturated C L ∧ initial s d ⊆ L := by
  let T : Set (Set (Set V)) := {L | initial s d ⊆ L ∧
    (∀ X ∈ L, C X = X) ∧ ∀ X ∈ L, ∀ Y ∈ L, X ⊆ Y ∨ Y ⊆ X}
  have non : initial s d ∈ T := by
    refine ⟨Set.Subset.rfl,?_,?_⟩
    · rintro _ ⟨t,rfl⟩
      refine Set.Subset.antisymm ?_ (cl.ext _)
      intro a ha
      obtain ⟨b,hb,l⟩ := (model _ _).mp ha d
      exact lt_of_le_of_lt l hb
    · rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩
      rcases le_total t u with h|h
      · exact Or.inl fun _ ha => lt_of_lt_of_le ha h
      · exact Or.inr fun _ ha => lt_of_lt_of_le ha h
  obtain ⟨L,⟨sub,fix,chain⟩,maximal⟩ := T.toFinite.exists_maximal ⟨_,non⟩
  refine ⟨L,⟨fix,chain,?_⟩,sub⟩
  intro Y hy comparable
  have enlarged : insert Y L ∈ T := by
    refine ⟨sub.trans (Set.subset_insert _ _),?_,?_⟩
    · rintro X (rfl|h)
      · exact hy
      · exact fix X h
    · rintro X (rfl|hx) Z (rfl|hz)
      · exact Or.inl Set.Subset.rfl
      · exact (comparable Z hz).symm
      · exact comparable X hx
      · exact chain _ hx _ hz
  exact maximal enlarged (Set.subset_insert _ _) (Set.mem_insert _ _)

variable {L : Set (Set V)}

theorem level [Finite V] (cl : Closed C) (sat : Saturated C L) (i : V) :
    ∃ F ∈ L, i ∉ F ∧ (∀ X ∈ L, i ∉ X → X ⊆ F) ∧ C (insert i F) ∈ L := by
  have empty := sat.full ∅ cl.empty (fun _ _ => Or.inr (Set.empty_subset _))
  let T : Set (Set V) := {X | X ∈ L ∧ i ∉ X}
  obtain ⟨F,⟨mem,avoid⟩,maximal⟩ :=
    T.toFinite.exists_maximal ⟨∅,empty,Set.notMem_empty _⟩
  have top (X) (x : X ∈ L) (out : i ∉ X) : X ⊆ F := by
    rcases sat.chain _ x _ mem with h|h
    · exact h
    · exact maximal (show X ∈ T from ⟨x,out⟩) h
  refine ⟨F,mem,avoid,top,sat.full _ (cl.idem _) ?_⟩
  intro X x
  rcases sat.chain _ x _ mem with h|h
  · exact Or.inl (fun _ ha => cl.ext _ (Or.inr (h ha)))
  by_cases inX : i ∈ X
  · right
    have h' := cl.mono (Set.insert_subset inX h)
    rw [sat.fix _ x] at h'
    exact h'
  · exact Or.inl (fun _ ha => cl.ext _ (Or.inr (top X x inX ha)))

def tags (L : Set (Set V)) (a : V) : Set (Set V) := {X | X ∈ L ∧ a ∉ X}

def rating [Fintype V] (L : Set (Set V)) (a : V) : ℕ :=
  (Fintype.card V + 2) ^ (tags L a).ncard

theorem high [Fintype V] (sat : Saturated C L) {a i : V}
    {X : Set V} (mem : X ∈ L) (ia : i ∈ X) (out : a ∉ X) :
    rating L i * (Fintype.card V + 2) ≤ rating L a := by
  have sub : tags L i ⊂ tags L a := by
    constructor
    · rintro Y ⟨hy,iy⟩
      refine ⟨hy, fun ay => ?_⟩
      rcases sat.chain _ hy _ mem with h|h
      · exact out (h ay)
      · exact iy (h ia)
    · exact fun h => (h (show X ∈ tags L a from ⟨mem,out⟩)).2 ia
  have lt := Set.ncard_lt_ncard sub
  unfold rating
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by omega) lt

variable [Fintype V]
theorem strict (sat : Saturated C L) {a i : V}
    {X : Set V} (mem : X ∈ L) (ia : i ∈ X) (out : a ∉ X) :
    rating L i < rating L a := by
  have hi := high sat mem ia out
  have pos : 0 < rating L i := pow_pos (by omega) _
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right pos (by omega)) hi

theorem coarse {a : V} {F : Set V} (top : ∀ X ∈ L, i ∉ X → X ⊆ F) (out : a ∉ F) :
    rating L i ≤ rating L a := by
  have sub : tags L i ⊆ tags L a := by
    rintro Y ⟨mem,low⟩
    exact ⟨mem,fun ay => out (top _ mem low ay)⟩
  exact Nat.pow_le_pow_right (by omega) (Set.ncard_le_ncard sub)

def liftScores (Ls : D → Set (Set V)) (a : V) (d : D) : ℝ := rating (Ls d) a

theorem refined (cl : Closed C) (model : Models C s) (Ls : D → Set (Set V))
    (sat : ∀ d, Saturated C (Ls d)) (inc : ∀ d, initial s d ⊆ Ls d) :
    Models C (liftScores Ls) := by
  intro X i
  constructor
  · intro h d
    obtain ⟨F,mem,avoid,top,_⟩ := level cl (sat d) i
    obtain ⟨a,ax,out⟩ := outside cl h ((sat d).fix _ mem) avoid
    exact ⟨a,ax,Nat.cast_le.mpr (coarse top out)⟩
  · intro h
    by_contra miss
    obtain ⟨d,hd⟩ := probe model miss
    obtain ⟨a,ax,ge⟩ := h d
    have cut : {a | s a d < s i d} ∈ Ls d := inc d ⟨_,rfl⟩
    exact not_lt.mpr ge (Nat.cast_lt.mpr (strict (sat d) cut (hd a ax) (lt_irrefl (s i d))))

theorem dominates (cl : Closed C) (sat : Saturated C L)
    (obs : ∀ F, C F = F → i ∉ F → B ⊆ C (insert i F) → ∀ a ∈ B, a ∉ F) :
    ∑ a ∈ B.toFinset, ((rating L i : ℝ) - rating L a) ≤ 0 := by
  obtain ⟨F,mem,avoid,top,upper⟩ := level cl sat i
  by_cases sub : B ⊆ C (insert i F)
  · apply sum_nonpos
    intro a ha
    exact sub_nonpos.mpr (Nat.cast_le.mpr
      (coarse top (obs F (sat.fix _ mem) avoid sub a (Set.mem_toFinset.mp ha))))
  · obtain ⟨a,ha,miss⟩ := Set.not_subset.mp sub
    have highA := high sat upper (cl.ext _ (Set.mem_insert _ _)) miss
    have card : B.toFinset.card ≤ Fintype.card V + 2 :=
      le_trans (Finset.card_le_univ _) (by omega)
    have ub : B.toFinset.card * rating L i ≤ rating L a := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ card).trans highA
    have lb : rating L a ≤ ∑ v ∈ B.toFinset, rating L v :=
      single_le_sum (f := rating L) (fun v _ => Nat.zero_le _) (Set.mem_toFinset.mpr ha)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    exact sub_nonpos.mpr (by exact_mod_cast (ub.trans lb))

theorem joint_hidden [Fintype D] (cl : Closed C) {Ls : D → Set (Set V)}
    (sat : ∀ d, Saturated C (Ls d)) (obs : Obstacle C i A) :
    Hidden (liftScores Ls) i A := by
  obtain ⟨B,sub,⟨a,ha⟩,ob⟩ := obs
  rintro ⟨x,win⟩
  have pos : 0 < ∑ z ∈ B.toFinset, margin (liftScores Ls) i x z :=
    sum_pos (fun z hz => win z (sub (Set.mem_toFinset.mp hz)))
      ⟨a,Set.mem_toFinset.mpr ha⟩
  apply not_le.mpr pos
  unfold margin
  rw [sum_comm]
  apply sum_nonpos
  intro d _
  rw [← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (dominates cl (sat d) ob)

/-- THREE, Theorem 4. The same number of probes as any given realization suffices.
The refined table has natural entries and realizes every attainable permanent
inference on the same labels, uniformly over all other finite real tables. -/
theorem simultaneous [Fintype D] (cl : Closed C) (model : Models C s) :
    ∃ t : V → D → ℕ, Models C (fun a d => t a d) ∧
      ∀ i A, Hidden (fun a d => (t a d : ℝ)) i A ↔
        ∃ (E : Type) (f : Fintype E) (u : V → E → ℝ), Models C u ∧ @Hidden V E f u i A := by
  choose Ls sat inc using saturate cl model
  have real := refined cl model Ls sat inc
  refine ⟨fun a d => rating (Ls d) a,real,?_⟩
  intro i A
  constructor
  · intro h
    use D, ‹Fintype D›, liftScores Ls
    exact ⟨real,h⟩
  · rintro ⟨E,hE,u,mu,hu⟩
    let _ := hE
    exact joint_hidden cl sat (obstruction mu hu)

end Graviterra.Capped

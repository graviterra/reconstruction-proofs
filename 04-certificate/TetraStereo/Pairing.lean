module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
# Graviterra · Pairing a minimal positive spanning family
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Use only the zero sets of nonnegative relations. Every boundary relation
has at least two still unused zero coordinates. Two opposite directions
from a positive point give disjoint zero sets. An equality cut using
one coordinate from each preserves the invariant by adding the two
boundary relations, separately, to a new relation on that cut.
-/

noncomputable section
namespace Graviterra.PairSums
open Finset Module Submodule
variable {I V : Type*} [Fintype I] [Nonempty I] [AddCommGroup V] [Module ℝ V]

def Pairs (M : Finset (I × I)) (S : Finset I) :=
  (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def Equal (M : Finset (I × I)) (x : I → ℝ) := ∀ e ∈ M, x e.1 = x e.2

def Rich (K : Submodule ℝ (I → ℝ)) (S : Finset I) :=
  ∀ v ∈ K, (∀ i, 0 ≤ v i) → (∃ i, v i = 0) →
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ v i = 0 ∧ v j = 0

private lemma endpoints (K : Submodule ℝ (I → ℝ)) (p : I → ℝ)
    (hp : p ∈ K) (pos : ∀ i, 0 < p i) (large : 1 < finrank ℝ K) :
    ∃ x ∈ K, ∃ y ∈ K, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
      (∃ i, x i = 0) ∧ (∃ i, y i = 0) ∧ ∀ i, 0 < x i + y i := by
  have pn : p ≠ 0 := fun h => (pos (Classical.arbitrary I)).ne' (congrFun h _)
  have out : ¬ K ≤ span ℝ ({p} : Set (I → ℝ)) := by
    intro h
    have he := Submodule.finrank_mono h
    rw [finrank_span_singleton pn] at he
    omega
  obtain ⟨v,hv,ne⟩ := Set.not_subset.mp (show ¬(K : Set (I → ℝ)) ⊆
      ↑(span ℝ ({p} : Set (I → ℝ))) from out)
  let r := fun i => v i / p i
  obtain ⟨i,_,lo⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨j,_,hi⟩ := exists_max_image univ r univ_nonempty
  have l (k) : r i * p k ≤ v k := (le_div_iff₀ (pos k)).mp (lo k (mem_univ k))
  have u (k) : v k ≤ r j * p k := (div_le_iff₀ (pos k)).mp (hi k (mem_univ k))
  have lt : r i < r j := by
    apply lt_of_le_of_ne (lo j (mem_univ j))
    intro eq
    apply ne
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r i,funext fun k => ?_⟩
    exact le_antisymm (l k) (by rw [eq]; exact u k)
  refine ⟨v - r i • p,K.sub_mem hv (K.smul_mem _ hp),r j • p - v,
    K.sub_mem (K.smul_mem _ hp) hv,fun k => sub_nonneg.mpr (l k),
    fun k => sub_nonneg.mpr (u k),⟨i,?_⟩,⟨j,?_⟩,?_⟩
  · simp [r,div_mul_cancel₀ _ (pos i).ne']
  · simp [r,div_mul_cancel₀ _ (pos j).ne']
  · intro k
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith [mul_lt_mul_of_pos_right lt (pos k)]

omit [Nonempty I] in
private lemma reduce (K : Submodule ℝ (I → ℝ)) (i j : I)
    (x : I → ℝ) (hx : x ∈ K) (gap : x i ≠ x j) :
    ∃ L : Submodule ℝ (I → ℝ),
      (∀ v, v ∈ L ↔ v ∈ K ∧ v i = v j) ∧
      finrank ℝ L + 1 = finrank ℝ K ∧
      ∀ v : I → ℝ, ∃ u ∈ K, (v+u) i = (v+u) j := by
  let L := K ⊓ LinearMap.ker ((LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j)
  have mem (v) : v ∈ L ↔ v ∈ K ∧ v i = v j := by
    change v ∈ K ∧ v i - v j = 0 ↔ _
    rw [sub_eq_zero]
  have adj (v : I → ℝ) : ∃ a : ℝ, (v+a • x) i = (v+a • x) j := by
    refine ⟨(v j - v i) / (x i - x j),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have h := div_mul_cancel₀ (v j - v i) (sub_ne_zero.mpr gap)
    linarith
  have lt : L < K := lt_of_le_not_ge inf_le_left fun h => gap ((mem x).mp (h hx)).2
  have small := Submodule.finrank_lt_finrank_of_lt lt
  have xn : x ≠ 0 := by intro e; apply gap; rw [e]; rfl
  have le : K ≤ L ⊔ span ℝ ({x} : Set (I → ℝ)) := by
    intro v hv
    obtain ⟨a,ha⟩ := adj v
    exact Submodule.mem_sup.mpr ⟨_,(mem _).mpr ⟨K.add_mem hv (K.smul_mem a hx),ha⟩,
      -(a • x),Submodule.neg_mem _ (Submodule.smul_mem _ _ (mem_span_singleton_self _)),add_neg_cancel_right _ _⟩
  have bound := Submodule.finrank_mono le
  have eq := Submodule.finrank_sup_add_finrank_inf_eq L (span ℝ ({x} : Set (I → ℝ)))
  rw [finrank_span_singleton xn] at eq
  refine ⟨L,mem,by omega,fun v => ?_⟩
  obtain ⟨a,ha⟩ := adj v
  exact ⟨_,K.smul_mem a hx,ha⟩

private lemma run (K : Submodule ℝ (I → ℝ)) (S : Finset I) (p : I → ℝ)
    (hp : p ∈ K) (pos : ∀ i, 0 < p i) (rich : Rich K S) :
    ∃ M : Finset (I × I), Pairs M S ∧ M.card + 1 = finrank ℝ K ∧
      2*M.card+2 ≤ S.card ∧
      (∀ v : I → ℝ, ∃ u ∈ K, Equal M (v+u)) ∧
      ∃ q ∈ K, Equal M q ∧ ∀ i, 0 < q i := by
  classical
  induction S using Finset.strongInductionOn generalizing K p with
  | _ S ih =>
    by_cases big : 1 < finrank ℝ K
    case neg =>
      obtain ⟨i,hi,j,hj,ne,_⟩ := rich 0 K.zero_mem (fun _ => le_rfl)
        ⟨Classical.arbitrary I,rfl⟩
      have two := one_lt_card.mpr ⟨i,hi,j,hj,ne⟩
      have pn : p ≠ 0 := fun h => (pos i).ne' (congrFun h i)
      have one := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem p K).mpr hp)
      rw [finrank_span_singleton pn] at one
      refine ⟨∅,by simp [Pairs],by simp; omega,by simp; omega,
        fun _ => ⟨0,K.zero_mem,by simp [Equal]⟩,p,hp,by simp [Equal],pos⟩
    obtain ⟨x,hx,y,hy,nx,ny,zx,zy,disj⟩ := endpoints K p hp pos big
    obtain ⟨i,hi,_,_,_,xi,_⟩ := rich x hx nx zx
    obtain ⟨j,hj,_,_,_,yj,_⟩ := rich y hy ny zy
    have xj : 0 < x j := by simpa [yj] using disj j
    have yi : 0 < y i := by simpa [xi] using disj i
    have ne : i ≠ j := by rintro rfl; exact xj.ne' xi
    obtain ⟨L,mem,dims,repair⟩ := reduce K i j x hx (xi.trans_ne xj.ne)
    let T := (S.erase i).erase j
    have smaller : T ⊂ S :=
      _root_.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
    have rich' : Rich L T := by
      intro v hv nv zv
      obtain ⟨inK,e⟩ := (mem v).mp hv
      by_cases bad : v i = 0
      · have find (w) (hw : w ∈ K) (nw : ∀ k, 0 ≤ w k) (a b : I)
            (wa : w a = 0) (wb : 0 < w b) (va : v a = 0) :
            ∃ k ∈ S, k ≠ a ∧ k ≠ b ∧ v k = 0 ∧ w k = 0 := by
          obtain ⟨r,hr,t,ht,rt,h₁,h₂⟩ := rich (v+w) (K.add_mem inK hw)
            (fun k => add_nonneg (nv k) (nw k)) ⟨a,by simp [va,wa]⟩
          have aux (k : I) (hk : k ∈ S) (ka : k ≠ a) (zero : (v+w) k = 0) :
              ∃ l ∈ S, l ≠ a ∧ l ≠ b ∧ v l = 0 ∧ w l = 0 := by
            change v k + w k = 0 at zero
            have z : w k = 0 := by linarith [nv k,nw k]
            exact ⟨k,hk,ka,fun kb => wb.ne' (kb ▸ z),by linarith,z⟩
          by_cases ra : r = a
          · exact aux t ht (fun ta => rt (ra.trans ta.symm)) h₂
          exact aux r hr ra h₁
        obtain ⟨a,ha,ai,aj,va,xa⟩ := find x hx nx i j xi xj bad
        obtain ⟨b,hb,bj,bi,vb,yb⟩ := find y hy ny j i yj yi (e.symm.trans bad)
        refine ⟨a,mem_erase.mpr ⟨aj,mem_erase.mpr ⟨ai,ha⟩⟩,b,
          mem_erase.mpr ⟨bj,mem_erase.mpr ⟨bi,hb⟩⟩,?_,va,vb⟩
        rintro rfl
        linarith [disj a]
      obtain ⟨a,ha,b,hb,ab,va,vb⟩ := rich v inK nv zv
      have lift (k) (hk : k ∈ S) (zk : v k = 0) : k ∈ T :=
        mem_erase.mpr ⟨fun eq => bad (e.trans (eq ▸ zk)),
          mem_erase.mpr ⟨fun eq => bad (eq ▸ zk),hk⟩⟩
      exact ⟨a,lift _ ha va,b,lift _ hb vb,ab,va,vb⟩
    let q := y i • x + x j • y
    have hq : q ∈ L := by
      refine (mem q).mpr ⟨K.add_mem (K.smul_mem _ hx) (K.smul_mem _ hy),?_⟩
      simp [q,xi,yj,mul_comm]
    have pq : ∀ k, 0 < q k := by
      intro k
      simp only [q,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rcases (nx k).eq_or_lt with h|h
      · rw [← h,mul_zero,zero_add]
        exact mul_pos xj (by linarith [disj k])
      exact add_pos_of_pos_of_nonneg (mul_pos yi h) (mul_nonneg xj.le (ny k))
    obtain ⟨M,pairs,count,room,shift,u,hu,ag,pu⟩ := ih T smaller L q hq pq rich'
    have unused (f) (hf : f ∈ M) : i ≠ f.1 ∧ i ≠ f.2 ∧ j ≠ f.1 ∧ j ≠ f.2 := by
      obtain ⟨a,b,_⟩ := pairs.1 f hf
      simp only [T,mem_erase] at a b
      exact ⟨Ne.symm a.2.1,Ne.symm b.2.1,Ne.symm a.1,Ne.symm b.1⟩
    have fresh : (i,j) ∉ M := fun h => (unused _ h).1 rfl
    refine ⟨insert (i,j) M,?_,by rw [card_insert_of_notMem fresh]; omega,?_,?_,
      u,((mem _).mp hu).1,?_,pu⟩
    · constructor
      · intro e he
        rcases mem_insert.mp he with rfl|h
        · exact ⟨hi,hj,ne⟩
        obtain ⟨a,b,n⟩ := pairs.1 _ h
        exact ⟨smaller.1 a,smaller.1 b,n⟩
      intro e he f hf d
      rcases mem_insert.mp he with rfl|h <;> rcases mem_insert.mp hf with rfl|g
      · exact (d rfl).elim
      · exact unused _ g
      · obtain ⟨a,b,c,k⟩ := unused _ h
        exact ⟨Ne.symm a,Ne.symm c,Ne.symm b,Ne.symm k⟩
      exact pairs.2 _ h _ g d
    · rw [card_insert_of_notMem fresh]
      unfold T at room
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,hj⟩),card_erase_of_mem hi] at room
      omega
    · intro v
      obtain ⟨a,ha,ea⟩ := repair v
      obtain ⟨b,hb,eb⟩ := shift (v+a)
      obtain ⟨bk,bij⟩ := (mem b).mp hb
      refine ⟨a+b,K.add_mem ha bk,?_⟩
      rw [← add_assoc]
      intro e he
      rcases mem_insert.mp he with rfl|he
      · exact congrArg₂ (·+·) ea bij
      exact eb e he
    · intro e he
      rcases mem_insert.mp he with rfl|he
      · exact ((mem _).mp hu).2
      exact ag e he

private lemma add_positive (x p : I → ℝ) (pos : ∀ i, 0 < p i) :
    ∃ a : ℝ, ∀ i, 0 < (x + a • p) i := by
  obtain ⟨k,_,hm⟩ := exists_max_image univ (fun i => -x i / p i) univ_nonempty
  refine ⟨-x k / p k + 1,fun i => ?_⟩
  have h := (div_lt_iff₀ (pos i)).mp ((hm i (mem_univ _)).trans_lt
    (lt_add_one _))
  change 0 < x i + (-x k / p k + 1) * p i
  linarith

/-- A minimal positive spanning family in dimension n has p between n+1
and 2n. We can identify p-n-1 disjoint coefficient pairs while retaining
strictly positive representations of every vector. -/
theorem pairing [FiniteDimensional ℝ V] (U : (I → ℝ) →ₗ[ℝ] V)
    (spans : ∀ y, ∃ x, (∀ i, 0 ≤ x i) ∧ U x = y)
    (minimal : ∀ i, ∃ y, ∀ x, (∀ j, 0 ≤ x j) → x i = 0 → U x ≠ y) :
    finrank ℝ V + 1 ≤ Fintype.card I ∧ Fintype.card I ≤ 2 * finrank ℝ V ∧
    ∃ M : Finset (I × I), Pairs M univ ∧
      M.card + finrank ℝ V + 1 = Fintype.card I ∧
      ∀ y, ∃ x, Equal M x ∧ (∀ i, 0 < x i) ∧ U x = y := by
  classical
  let K := LinearMap.ker U
  obtain ⟨x,hx,e⟩ := spans (-U (fun _ => 1))
  let p := x + (fun _ => (1 : ℝ))
  have hp : p ∈ K := by
    rw [LinearMap.mem_ker]
    unfold p
    rw [map_add,e,neg_add_cancel]
  have pos (i) : 0 < p i := add_pos_of_nonneg_of_pos (hx i) one_pos
  have rich : Rich K univ := by
    rintro v hv nv ⟨i,hi⟩
    refine ⟨i,mem_univ _,?_⟩
    by_contra! bad
    obtain ⟨y,avoid⟩ := minimal i
    obtain ⟨w,_,hit⟩ := spans y
    let c := w i / p i
    let z := w - c • p
    have zi : z i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (pos i).ne').symm
    let d (j : I) := -z j / v j
    obtain ⟨k,_,hi'⟩ := exists_max_image univ d univ_nonempty
    apply avoid (z + d k • v)
    · intro j
      change 0 ≤ z j + d k * v j
      by_cases ij : i = j
      · subst j
        simp [hi,zi]
      have vj : 0 < v j := (nv j).lt_of_ne (fun h => bad j (mem_univ j) ij hi h.symm)
      have h := (div_le_iff₀ vj).mp (hi' j (mem_univ _))
      linarith
    · simp only [Pi.add_apply,Pi.smul_apply,zi,hi,smul_eq_mul,mul_zero,zero_add]
    · change U v = 0 at hv
      change U p = 0 at hp
      simp [z,hv,hp,hit]
  obtain ⟨M,legal,count,room,repair,q,hq,ag,pq⟩ := run K univ p hp pos rich
  have onto : Function.Surjective U := fun y => by
    obtain ⟨z,_,hz⟩ := spans y
    exact ⟨z,hz⟩
  have rk := U.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi] at rk
  rw [card_univ] at room
  change finrank ℝ V + finrank ℝ K = Fintype.card I at rk
  refine ⟨by omega,by omega,M,legal,by omega,?_⟩
  intro y
  obtain ⟨v,hv⟩ := onto y
  obtain ⟨u,hu,eq⟩ := repair v
  obtain ⟨b,hb⟩ := add_positive (v+u) q pq
  refine ⟨_,?_,hb,?_⟩
  · intro a ha
    simp only [Pi.add_apply,Pi.smul_apply,ag a ha]
    exact congrArg (· + b • q a.2) (eq a ha)
  change U u = 0 at hu
  change U q = 0 at hq
  simp [hu,hq,hv]


/-- The paired columns partition the original family into n+1 disjoint
singletons and pairs. Every target is attained with all weights positive. -/
theorem compressed [DecidableEq I] [FiniteDimensional ℝ V] (u : I → V)
    (spans : ∀ y, ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i • u i = y)
    (minimal : ∀ i, ∃ y, ∀ x : I → ℝ, (∀ j, 0 ≤ x j) → x i = 0 → ∑ j, x j • u j ≠ y) :
    ∃ J : Finset I, J.card = finrank ℝ V + 1 ∧ ∃ B : J → Finset I,
      (∀ j, (B j).Nonempty ∧ (B j).card ≤ 2) ∧
      (∀ j k, j ≠ k → Disjoint (B j) (B k)) ∧ (univ.biUnion B = univ) ∧
      ∀ y, ∃ x : J → ℝ, (∀ j, 0 < x j) ∧ ∑ j, x j • (∑ i ∈ B j, u i) = y := by
  classical
  let U : (I → ℝ) →ₗ[ℝ] V :=
    { toFun := fun x => ∑ i, x i • u i
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,smul_smul] }
  obtain ⟨_,_,M,pairs,count,wit⟩ := pairing U spans minimal
  let J := univ \ M.image Prod.snd
  have inj : Set.InjOn (Prod.snd : I × I → I) (M : Set (I × I)) := by
    intro a ha b hb e
    exact Classical.byContradiction fun d => (pairs.2 a ha b hb d).2.2.2 e
  have size : J.card = finrank ℝ V + 1 := by
    unfold J
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_image_iff.mpr inj]
    omega
  have left (i j) (h : (i,j) ∈ M) : i ∈ J := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro bad
    obtain ⟨⟨k,l⟩,hk,e⟩ := mem_image.mp bad
    have ne : (i,j) ≠ (k,l) := fun f => (pairs.1 _ h).2.2
      (e.symm.trans (congrArg Prod.snd f).symm)
    exact (pairs.2 _ h _ hk ne).2.1 e.symm
  let D (j : J) := univ.filter fun i => (j.val,i) ∈ M
  let B (j : J) := insert j.val (D j)
  have mem (j : J) (i) : i ∈ B j ↔ i = j.val ∨ (j.val,i) ∈ M := by simp [B,D]
  have distinct (j k : J) (ne : j ≠ k) : Disjoint (B j) (B k) := by
    apply disjoint_left.mpr
    intro i hj hk
    rcases (mem j i).mp hj with hj|hj <;> rcases (mem k i).mp hk with hk|hk
    · exact ne (Subtype.ext (hj.symm.trans hk))
    · exact (mem_sdiff.mp j.property).2 (mem_image.mpr ⟨_,hk,hj⟩)
    · exact (mem_sdiff.mp k.property).2 (mem_image.mpr ⟨_,hj,hk⟩)
    · exact ne (Subtype.ext (congrArg Prod.fst (inj hj hk rfl)))
  have all : univ.biUnion B = univ := by
    apply eq_univ_of_forall
    intro i
    by_cases h : i ∈ M.image Prod.snd
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
      let j : J := ⟨a,left a b hab⟩
      exact mem_biUnion.mpr ⟨j,mem_univ _,(mem _ _).mpr (Or.inr hab)⟩
    let j : J := ⟨i,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_insert_self _ _⟩
  refine ⟨J,size,B,?_,distinct,all,?_⟩
  · intro j
    have one : (D j).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      have p := (mem_filter.mp ha).2
      have q := (mem_filter.mp hb).2
      by_contra ne
      exact (pairs.2 _ p _ q (fun e => ne (congrArg Prod.snd e))).1 rfl
    exact ⟨⟨_,mem_insert_self _ _⟩,(card_insert_le _ _).trans (by omega)⟩
  intro y
  obtain ⟨x,same,pos,hx⟩ := wit y
  refine ⟨fun j => x j.val,fun j => pos _,?_⟩
  have pw : Set.PairwiseDisjoint (↑(univ : Finset J)) B :=
    fun j _ k _ ne => distinct j k ne
  calc
    _ = ∑ j, ∑ i ∈ B j, x i • u i := by
      apply sum_congr rfl
      intro j _
      rw [smul_sum]
      apply sum_congr rfl
      intro i hi
      rcases (mem j i).mp hi with h|h
      · rw [h]
      exact congrArg (· • u i) (same _ h)
    _ = y := by rw [← sum_biUnion pw,all]; exact hx

end Graviterra.PairSums


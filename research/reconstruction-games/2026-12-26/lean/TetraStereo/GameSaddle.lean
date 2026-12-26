module
public import TetraStereo.GameAlternative
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sequences

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

namespace Game
variable {G : Game I J} {α : ℝ}

def aux (G : Game I J) (δ v : ℝ) (i : I) (j : J) := G.gap ((1-δ)*v) i j - δ*v

omit [Fintype I] [Fintype J] in
theorem aux_cont (G : Game I J) (δ : ℝ) (i : I) (j : J) :
    Continuous (fun t => G.aux δ t i j) := by
  unfold aux gap
  by_cases h : G.loop i j <;> simp only [h,↓reduceIte] <;> fun_prop

theorem saddle [Nonempty J] (G : Game I J) {δ a b : ℝ}
    (hab : a ≤ b) (x : Mix I) (y : Mix J)
    (lo : ∀ j, 0 ≤ ∑ i, x.p i * G.aux δ a i j)
    (hi : ∀ i, (∑ j, y.p j * G.aux δ b i j) ≤ 0) :
    ∃ v ∈ Set.Icc a b, ∃ r c, G.DiscountSaddle δ v r c := by
  let f (j : J) (z : ℝ × (I → ℝ)) := ∑ i, z.2 i * G.aux δ z.1 i j
  let S := (Set.Icc a b ×ˢ simplex I) ∩ {z | ∀ j, 0 ≤ f j z}
  have hc (j) : Continuous (f j) := continuous_finsetSum _ fun i _ =>
    ((continuous_apply _).comp continuous_snd).mul ((aux_cont G δ i j).comp continuous_fst)
  have hS : IsCompact S := by
    apply (isCompact_Icc.prod compact_simplex).inter_right
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (hc j)
  obtain ⟨⟨v,u⟩,⟨⟨hv,hu⟩,hz⟩,hmax⟩ := hS.exists_isMaxOn
    ⟨(a,x.p),⟨⟨le_rfl,hab⟩,x.nonneg,x.prob⟩,lo⟩ continuous_fst.continuousOn
  let r : Mix I := ⟨u,hu.1,hu.2⟩
  have hcol : ∃ c : Mix J, ∀ i, (∑ j, c.p j * G.aux δ v i j) ≤ 0 := by
    rcases (show v ≤ b from hv.2).eq_or_lt with he|he
    · rw [he]; exact ⟨y,hi⟩
    rcases alternative (G.aux δ v) with ⟨w,hw⟩|e
    · have h1 : ∀ᶠ t in 𝓝[>] v, ∀ j, 0 < f j (t,w.p) := by
        rw [eventually_all]
        intro j
        exact (((hc j).comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
          (lt_mem_nhds (hw j))).filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ t in 𝓝[>] v, t < b := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)
      have h3 : ∀ᶠ t in 𝓝[>] v, v < t := self_mem_nhdsWithin
      obtain ⟨t,hf,ht,ht'⟩ := (h1.and (h2.and h3)).exists
      exact False.elim (ht'.not_ge (hmax (a := (t,w.p))
        ⟨⟨⟨le_trans hv.1 ht'.le,ht.le⟩,w.nonneg,w.prob⟩,fun j => (hf j).le⟩))
    · exact e
  obtain ⟨c,hc'⟩ := hcol
  refine ⟨v,hv,r,c,⟨fun j => ?_,fun i => ?_⟩⟩
  · have h : 0 ≤ ∑ i, r.p i * G.aux δ v i j := hz j
    simpa only [aux,mul_sub,sum_sub_distrib,← sum_mul,r.prob,one_mul,sub_nonneg] using h
  · simpa only [aux,mul_sub,sum_sub_distrib,← sum_mul,c.prob,one_mul,sub_nonpos] using hc' i

def point (i : I) : Mix I where
  p k := if k = i then 1 else 0
  nonneg k := by split <;> norm_num
  prob := by simp

theorem aux_joint (G : Game I J) (x : Mix I) (y : Mix J) (δ v α : ℝ) :
    joint x y (G.aux δ v) = joint x y (G.gap α) + (α-v) +
      ((1-δ)*v-α)*joint x y G.waiting := by
  conv_rhs => rw [← joint_const x y (α-v)]
  simp only [joint,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold aux gap waiting
  split <;> ring

theorem joint_wait (G : Game I J) (x : Mix I) (y : Mix J) : 0 ≤ joint x y G.waiting := by
  rw [← joint_const x y 0]
  exact joint_mono _ _ _ _ fun i j => by unfold waiting; split <;> norm_num

end Game
end Graviterra.Absorption


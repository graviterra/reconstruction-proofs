module
public import TetraStereo.GameCharacterization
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

theorem saddle_order {v u δ : ℝ} {x x' : Mix I} {y y' : Mix J}
    (hv : G.DiscountSaddle δ v x y) (hu : G.DiscountSaddle δ u x' y')
    (hd : 0 < δ) (hd' : δ ≤ 1) : v ≤ u := by
  by_contra! h
  let t (a : ℝ) := (1-δ)*a
  have e : joint x y' (G.gap (t v)) ≤ joint x y' (G.gap (t u)) := by
    apply joint_mono
    intro i j
    have hle : t u ≤ t v := mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hd')
    unfold gap
    split
    · exact le_rfl
    · exact sub_le_sub_left hle _
  have lo : δ*v ≤ joint x y' (G.gap (t v)) := by
    have h₁ := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hv.row j) (y'.nonneg j)
    rw [← sum_mul,y'.prob,one_mul] at h₁
    unfold joint
    rw [sum_comm]
    simpa only [t,mul_sum,mul_assoc,mul_left_comm (y'.p _) (x.p _)] using h₁
  have hi : joint x y' (G.gap (t u)) ≤ δ*u := by
    have h₁ := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hu.col i) (x.nonneg i)
    rw [← sum_mul,x.prob,one_mul] at h₁
    simpa only [joint,t,mul_sum,mul_assoc] using h₁
  exact (mul_lt_mul_of_pos_left h hd).not_ge (lo.trans (e.trans hi))

def Uniform (G : Game I J) (α : ℝ) : Prop :=
  ∃ (x : Mix I) (y : Mix J), (∀ i, 0 < x.p i) ∧ (∀ j, 0 < y.p j) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (r : Row I J) (c : Col I J) (h : Hist I J),
      |G.average (fun _ => x) c n h - α| < ε ∧ |G.average r (fun _ => y) n h - α| < ε

def Discounted (G : Game I J) (α : ℝ) : Prop :=
  ∃ (C : ℝ) (v : ℝ → ℝ), 0 ≤ C ∧ Tendsto v (𝓝[>] 0) (𝓝 α) ∧
    ∀ δ, 0 < δ → δ ≤ 1 → |v δ - α| ≤ δ*C ∧
      (∃ r c, G.DiscountSaddle δ (v δ) r c) ∧
      ∀ z r c, G.DiscountSaddle δ z r c → z = v δ

theorem StrongValue.discounted [Nonempty I] [Nonempty J] (H : G.StrongValue α) : G.Discounted α := by
  obtain ⟨C,hC,h⟩ := saddle_rate H
  have f (δ : ℝ) : ∃ v, 0 < δ → v ∈ Set.Icc (α-δ*C) (α+δ*C) ∧
      ∃ r c, G.DiscountSaddle δ v r c := by
    by_cases hδ : 0 < δ
    · obtain ⟨v,hv⟩ := h δ hδ
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun hp => (hδ hp).elim⟩
  choose v hv using f
  have E : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  refine ⟨C,v,hC,?_,fun δ hd hd' => ?_⟩
  · have h₁ : Tendsto (fun t : ℝ => α-t*C) (𝓝[>] 0) (𝓝 α) := by
      simpa using (tendsto_const_nhds (x := α)).sub
        ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const C)
    have h₂ : Tendsto (fun t : ℝ => α+t*C) (𝓝[>] 0) (𝓝 α) := by
      have hh : Tendsto (fun t : ℝ => t*C) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const C
      simpa using (tendsto_const_nhds (x := α)).add hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
      (E.mono fun t ht => (hv t ht).1.1) (E.mono fun t ht => (hv t ht).1.2)
  · obtain ⟨⟨h₁,h₂⟩,r,c,hs⟩ := hv δ hd
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,⟨r,c,hs⟩,
      fun z _ _ hz => le_antisymm (saddle_order hz hs hd hd') (saddle_order hs hz hd hd')⟩

theorem StrongValue.uniform (H : G.StrongValue α) : G.Uniform α := by
  obtain ⟨⟨x,p,hx,_,_,hr⟩,⟨y,q,hy,_,_,hc⟩⟩ := H
  refine ⟨x,y,hx,hy,fun ε he => ?_⟩
  have M (a : ℝ) : ∀ᶠ n : ℕ in atTop, |α| *(1-a)⁻¹/n < ε :=
    (show Tendsto (fun n : ℕ => |α| *(1-a)⁻¹/n) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((M p).and (M q)).and (eventually_gt_atTop 0))
  exact ⟨N,fun n hn r c l =>
    ⟨((hr c).1.uniform (hN n hn).2 l).trans_lt (hN n hn).1.1,
     ((hc r).1.uniform (hN n hn).2 l).trans_lt (hN n hn).1.2⟩⟩


theorem deterministic_values (α : ℝ) :
    IsAlgebraic ℚ α ↔ ∃ (n : ℕ) (G : Game (Fin n) (Fin n)),
      G.Uniform α ∧ G.Discounted α ∧ G.Limit α ∧ G.StrongValue α ∧
      (Irrational α → n = max 3 (minpoly ℚ α).natDegree ∧
        Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree) ∧
      (¬Irrational α → n = 1 ∧ Fintype.card G.continuations = 0) := by
  constructor
  · intro h
    obtain ⟨n,G,hl,hs,he⟩ := (characterization α).mp h
    obtain ⟨x,_,_⟩ := hs.1
    obtain ⟨i,_⟩ := pos_mass x
    let : Nonempty (Fin n) := ⟨i⟩
    exact ⟨n,G,hs.uniform,hs.discounted,hl,hs,he⟩
  · rintro ⟨_,_,_,_,hl,_⟩
    exact algebraic_limit hl

end Game
end Graviterra.Absorption


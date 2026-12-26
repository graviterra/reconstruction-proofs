module
public import TetraStereo.AbsorbingRank

/-! Graviterra • stochastic recursive games with rational absorption weights.
The compactness proof follows GameLimit and GameExtract with weighted gaps. -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
namespace Graviterra.Absorption
open scoped Classical

structure Weighted (I J : Type) where
  Q : Matrix I J ℚ
  nonneg : ∀ i j, 0 ≤ Q i j
  reward : I → J → ℚ

namespace Weighted
variable {I J : Type} [Fintype I] [Fintype J]
variable {G : Weighted I J} {α : ℝ}

def loop (G : Weighted I J) (i : I) (j : J) := G.Q i j = 0
def gap (G : Weighted I J) (α : ℝ) (i : I) (j : J) :=
  if G.loop i j then 0 else (G.Q i j:ℝ) * ((G.reward i j:ℝ) - α)
def flip (G : Weighted I J) : Weighted J I where
  Q := G.Qᵀ
  nonneg i j := G.nonneg j i
  reward i j := G.reward j i

def Equalizers (G : Weighted I J) (α : ℝ) : Prop :=
  ∃ (x : I → ℝ) (y : J → ℝ),
    ((∀ i, 0 < x i) ∧ (∀ j, ∃ i, ¬ G.loop i j) ∧ ∀ j, ∑ i, x i * G.gap α i j = 0) ∧
    ((∀ j, 0 < y j) ∧ (∀ i, ∃ j, ¬ G.loop i j) ∧ ∀ i, ∑ j, y j * G.gap α i j = 0)

theorem swap (H : G.Equalizers α) : G.flip.Equalizers α := by
  obtain ⟨x,y,hx,hy⟩ := H
  exact ⟨y,x,hy,hx⟩

omit [Fintype J] in
theorem gap_limit {a : Mix I} {x : ℕ → Mix I} {v : ℕ → ℝ}
    (hx : ∀ i, Tendsto (fun n => (x n).p i) atTop (𝓝 (a.p i)))
    (hv : Tendsto v atTop (𝓝 α)) (G : Weighted I J) (j : J) :
    Tendsto (fun n => ∑ i, (x n).p i * G.gap (v n) i j) atTop
      (𝓝 (∑ i, a.p i * G.gap α i j)) := by
  refine tendsto_finsetSum _ fun i _ => (hx i).mul ?_
  by_cases h : G.loop i j
  · simp only [gap,h,↓reduceIte];exact tendsto_const_nhds
  · simp only [gap,h,↓reduceIte];exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hv)


structure DiscountSaddle (G : Weighted I J) (δ v : ℝ) (x : Mix I) (y : Mix J) : Prop where
  row : ∀ j, δ*v ≤ ∑ i, x.p i * G.gap ((1-δ)*v) i j
  col : ∀ i, (∑ j, y.p j * G.gap ((1-δ)*v) i j) ≤ δ*v

def Limit (G : Weighted I J) (α : ℝ) : Prop :=
  ∃ (δ v : ℕ → ℝ) (x : ℕ → Mix I) (y : ℕ → Mix J),
    (∀ n, 0 < δ n ∧ δ n ≤ 1) ∧ Tendsto δ atTop (𝓝 0) ∧
    Tendsto v atTop (𝓝 α) ∧ ∀ n, G.DiscountSaddle (δ n) (v n) (x n) (y n)

private theorem restrict_win (G : Weighted I J) (b : Mix J) (x : Mix I) (v : ℝ)
    (h : ∀ j, 0 < ∑ i, x.p i * G.gap v i j) :
    ∃ a : Mix I, (∀ i, 0 < a.p i → ∃ j, 0 < b.p j ∧ ¬G.loop i j) ∧
    ∀ j, 0 < b.p j → 0 < ∑ i, a.p i * G.gap v i j := by
  let hit i := ∃ j, 0 < b.p j ∧ ¬G.loop i j
  let z i := if hit i then x.p i else 0
  have hz (i) : 0 ≤ z i := by unfold z; split; exact x.nonneg _; exact le_rfl
  have eq (j) (hj : 0 < b.p j) : 0 < ∑ i, z i * G.gap v i j := by
    rw [← show (∑ i, x.p i * G.gap v i j) = ∑ i, z i * G.gap v i j by
      refine sum_congr rfl fun i _ => ?_
      by_cases e : G.loop i j
      · simp [gap,e]
      · simp [z,show hit i from ⟨j,hj,e⟩]]
    exact h j
  have p : 0 < ∑ i, z i := by
    refine sum_pos' (fun i _ => hz i) ?_
    by_contra! hf
    obtain ⟨j,hj⟩ := Game.pos_mass b
    have hzero (i) := (hf i (mem_univ _)).antisymm (hz i)
    simpa [hzero] using eq j hj
  refine ⟨⟨fun i => z i / ∑ k, z k,fun i => div_nonneg (hz i) p.le,?_⟩,?_,?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ p.ne']
  · intro i hi
    by_contra hn
    change ¬ hit i at hn
    simp [z,hn] at hi
  · intro j hj
    simp only [div_mul_eq_mul_div,← sum_div]
    exact div_pos (eq j hj) p


theorem positive_limit (ha : 0 < α) (H : G.Limit α) :
    ∃ (a : Mix I) (b : Mix J),
    (∀ i, 0 < a.p i → ∃ j, 0 < b.p j ∧ ¬G.loop i j) ∧
    (∀ j, 0 < b.p j → 0 ≤ ∑ i, a.p i * G.gap α i j) ∧
    (∀ i, (∑ j, b.p j * G.gap α i j) ≤ 0) := by
  obtain ⟨δ,v,x,y,hδ,hd,hv,hs⟩ := H
  let t n := (1-δ n)*v n
  have T : Tendsto t atTop (𝓝 α) := by
    simpa [t] using ((tendsto_const_nhds (x := (1:ℝ))).sub hd).mul hv
  obtain ⟨b,ψ,hψ,hb⟩ := Game.compactMix y
  have col (i) : (∑ j, b.p j * G.gap α i j) ≤ 0 := by
    have hc := gap_limit hb (T.comp hψ.tendsto_atTop) G.flip i
    have hz : Tendsto (fun n => δ (ψ n) * v (ψ n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hd.mul hv).comp hψ.tendsto_atTop
    exact le_of_tendsto_of_tendsto hc hz (Eventually.of_forall fun n => (hs (ψ n)).col i)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.eventually (lt_mem_nhds ha))
  have row (n : ℕ) (j : J) : 0 < ∑ i, (x (n+N)).p i * G.gap (t (n+N)) i j :=
    (mul_pos (hδ (n+N)).1 (hN (n+N) (by omega))).trans_le ((hs (n+N)).row j)
  choose z hz hr using fun n => restrict_win G b (x (n+N)) (t (n+N)) (row n)
  obtain ⟨a,φ,hφ,ha'⟩ := Game.compactMix z
  have hu : Tendsto (fun n => t (φ n + N)) atTop (𝓝 α) :=
    T.comp (tendsto_atTop_mono (f := φ) (fun n => Nat.le_add_right (φ n) N) hφ.tendsto_atTop)
  refine ⟨a,b,?_,?_,col⟩
  · intro i hi
    obtain ⟨n,hn⟩ := ((ha' i).eventually (lt_mem_nhds hi)).exists
    exact hz (φ n) i hn
  · intro j hj
    exact ge_of_tendsto (gap_limit ha' hu G j) (Eventually.of_forall fun n => (hr (φ n) j hj).le)

def restrict (G : Weighted I J) (p : I → Prop) (q : J → Prop) :
    Weighted (Subtype p) (Subtype q) where
  Q := G.Q.submatrix Subtype.val Subtype.val
  nonneg i j := G.nonneg i j
  reward i j := G.reward i.val j.val

def Core (G : Weighted I J) (α : ℝ) : Prop :=
  ∃ (p : I → Prop) (q : J → Prop), Nonempty (Subtype p) ∧ Nonempty (Subtype q) ∧
    (G.restrict p q).Equalizers α

theorem extract_pos (ha : 0 < α) (H : G.Limit α) : G.Core α := by
  obtain ⟨a,b,hit,hr,hc⟩ := positive_limit ha H
  let p (i : I) := 0 < a.p i
  let q (j : J) := 0 < b.p j ∧ ∃ i, p i ∧ ¬G.loop i j
  let : DecidablePred q := fun j => Classical.propDecidable (q j)
  have h₁ (j) : 0 ≤ b.p j * ∑ i, a.p i * G.gap α i j := by
    rcases (b.nonneg j).eq_or_lt with he|he
    · rw [← he,zero_mul]
    · exact mul_nonneg he.le (hr j he)
  have h₂ (i) : a.p i * ∑ j, b.p j * G.gap α i j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (a.nonneg _) (hc i)
  have eq : (∑ i, a.p i * ∑ j, b.p j * G.gap α i j) =
      ∑ j, b.p j * ∑ i, a.p i * G.gap α i j := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have zero₁ := (sum_nonpos (fun i _ => h₂ i)).antisymm
    (eq.symm ▸ sum_nonneg (s := univ) (fun j _ => h₁ j))
  have zero₂ := eq.symm.trans zero₁
  obtain ⟨i,hi⟩ := Game.pos_mass a
  obtain ⟨j,hj,he⟩ := hit i hi
  refine ⟨p,q,⟨i,hi⟩,⟨j,hj,i,hi,he⟩,fun i => a.p i,fun j => b.p j,
    ⟨fun i => i.property,?_,?_⟩,⟨fun j => j.property.1,?_,?_⟩⟩
  · intro j
    obtain ⟨k,hk,hp⟩ := j.property.2
    exact ⟨⟨k,hk⟩,hp⟩
  · intro j
    have z := (sum_eq_zero_iff_of_nonneg (fun k _ => h₁ k)).mp zero₂ j.val (mem_univ _)
    have hh := (mul_eq_zero.mp z).resolve_left j.property.1.ne'
    refine Eq.trans ?_ hh
    refine @Fintype.sum_of_injective _ _ _ _ _ _ Subtype.val Subtype.val_injective _ _ ?_ (fun _ => ?_)
    case refine_2 => rfl
    intro k hk
    have he : a.p k = 0 := (a.nonneg k).eq_or_lt.resolve_right
      (fun hp => hk ⟨⟨k,hp⟩,rfl⟩) |>.symm
    rw [he,zero_mul]
  · intro k
    obtain ⟨l,hl,hs⟩ := hit k k.property
    exact ⟨⟨l,hl,k,k.property,hs⟩,hs⟩
  · intro k
    have z := (sum_eq_zero_iff_of_nonpos (fun i _ => h₂ i)).mp zero₁ k.val (mem_univ _)
    have hh := (mul_eq_zero.mp z).resolve_left (show 0 < a.p k from k.property).ne'
    refine Eq.trans ?_ hh
    refine @Fintype.sum_of_injective _ _ _ _ _ _ Subtype.val Subtype.val_injective _ _ ?_ (fun _ => ?_)
    case refine_2 => rfl
    intro l hl
    rcases (b.nonneg l).eq_or_lt with h|h
    · rw [← h,zero_mul]
    · have he : G.loop k l := by
        by_contra hn
        exact hl ⟨⟨l,h,k,k.property,hn⟩,rfl⟩
      simp [gap,he]

def reverse (G : Weighted I J) : Weighted J I where
  Q := G.Qᵀ
  nonneg j i := G.nonneg i j
  reward j i := -G.reward i j

omit [Fintype I] [Fintype J] in
theorem rev (G : Weighted I J) (α : ℝ) (i : I) (j : J) :
    G.reverse.gap (-α) j i = -G.gap α i j := by
  by_cases h : G.Q i j = 0 <;> simp [gap,reverse,loop,h]
  ring

theorem extract (ha : α ≠ 0) (H : G.Limit α) : G.Core α := by
  rcases ha.lt_or_gt with hn|hp
  · have HH : G.reverse.Limit (-α) := by
      obtain ⟨δ,v,x,y,hδ,hd,hv,hs⟩ := H
      refine ⟨δ,fun n => -v n,y,x,hδ,hd,hv.neg,fun n => ⟨fun i => ?_,fun j => ?_⟩⟩
      · simpa only [mul_neg,rev,sum_neg_distrib,neg_le_neg_iff] using (hs n).col i
      · simpa only [mul_neg,rev,sum_neg_distrib,neg_le_neg_iff] using (hs n).row j
    obtain ⟨q,p,hq,hp,x,y,hx,hy⟩ := extract_pos (neg_pos.mpr hn) HH
    refine ⟨p,q,hp,hq,y,x,⟨hy.1,hy.2.1,fun j => ?_⟩,⟨hx.1,hx.2.1,fun i => ?_⟩⟩
    · have u := hy.2.2 j
      change (∑ i, y i * G.reverse.gap (-α) j i) = 0 at u
      simp only [rev,mul_neg,sum_neg_distrib,neg_eq_zero] at u
      exact u
    · have u := hx.2.2 i
      change (∑ j, x j * G.reverse.gap (-α) j i) = 0 at u
      simp only [rev,mul_neg,sum_neg_distrib,neg_eq_zero] at u
      exact u
  · exact extract_pos hp H

end Graviterra.Absorption.Weighted

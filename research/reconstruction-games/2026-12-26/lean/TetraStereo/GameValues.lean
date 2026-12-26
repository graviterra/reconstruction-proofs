module
public import TetraStereo.GameNecessity

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

namespace Game
variable (G : Game I J) (r : Row I J) (c : Col I J)
def average (n : ℕ) (h : Hist I J) :=
  (∑ k ∈ range n, G.stage r c (k+1) h) / n
def paid (δ : ℝ) (h : Hist I J) (k : ℕ) :=
  δ * (1-δ)^k * G.stage r c (k+1) h

variable {G r c} {α q : ℝ}

theorem Control.uniform (H : G.Control r c α q) {n : ℕ} (hn : 0 < n)
    (h : Hist I J) :
    |G.average r c n h - α| ≤ |α| * (1-q)⁻¹ / n := by
  have hs := hasSum_geometric_of_lt_one H.nonneg H.lt
  have hu : (∑ k ∈ range n, G.survival r c (k+1) h) ≤ (1-q)⁻¹ :=
    calc
      _ ≤ ∑ k ∈ range n, q^k := sum_le_sum fun k _ =>
        (H.tail _ h).2.trans (pow_le_pow_of_le_one H.nonneg H.lt.le (Nat.le_succ k))
      _ ≤ _ := hs.tsum_eq ▸ hs.summable.sum_le_tsum _ (fun k _ => pow_nonneg H.nonneg k)
  have eq : G.average r c n h - α =
      -(α * (∑ k ∈ range n, G.survival r c (k+1) h) / n) := by
    simp only [average,H.stage_exact,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
    ring
  rw [eq,abs_neg,abs_div,abs_mul,abs_of_nonneg (sum_nonneg (fun k _ => (H.tail (k+1) h).1)),
    Nat.abs_cast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) (by positivity)

theorem Control.discount (H : G.Control r c α q) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (h : Hist I J) :
    Summable (G.paid r c δ h) ∧ |(∑' k, G.paid r c δ h k) - α| ≤
      |α| * (1-q)⁻¹ * δ := by
  let f (k : ℕ) := (1-δ)^k * G.survival r c (k+1) h
  have hf (k : ℕ) : 0 ≤ f k := mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) (H.tail _ h).1
  have hu (k : ℕ) : f k ≤ q^k := by
    refine (mul_le_of_le_one_left (H.tail (k+1) h).1
      (pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self _ hδ.le))).trans ?_
    exact (H.tail _ h).2.trans (pow_le_pow_of_le_one H.nonneg H.lt.le (Nat.le_succ k))
  have geo := hasSum_geometric_of_lt_one H.nonneg H.lt
  have hf' := Summable.of_nonneg_of_le hf hu geo.summable
  have bound := (hf'.tsum_le_tsum hu geo.summable).trans geo.tsum_eq.le
  have S : HasSum (G.paid r c δ h) (α - (α*δ)*(∑' k, f k)) := by
    have g := (hasSum_geometric_of_lt_one (sub_nonneg.mpr h1)
      (show 1-δ < 1 by linarith)).mul_left δ
    rw [sub_sub_cancel, mul_inv_cancel₀ hδ.ne'] at g
    have a := (g.mul_left α).sub (hf'.hasSum.mul_left (α*δ))
    rw [mul_one] at a
    apply a.congr_fun
    intro n
    simp only [paid,H.stage_exact,f]
    ring
  refine ⟨S.summable,?_⟩
  rw [S.tsum_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_mul,
    abs_of_nonneg hδ.le,abs_of_nonneg (tsum_nonneg hf),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (abs_nonneg _)) hδ.le

end Game

namespace Game
def Guarantees (G : Game I J) (α : ℝ) (q : ℝ)
    (r : Row I J) (c : Col I J) : Prop :=
  (∀ h, Tendsto (fun n => G.stage r c n h) atTop (𝓝 α)) ∧
  (∀ n h, 0 ≤ G.survival r c n h ∧ G.survival r c n h ≤ q^n) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ h, |G.average r c n h - α| < ε) ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ h,
    Summable (G.paid r c δ h) ∧ |(∑' k, G.paid r c δ h k) - α| < ε

/-- The fixed geometric bound supplies rates uniform in the opposing strategy. -/
def StrongValue (G : Game I J) (α : ℝ) : Prop :=
  (∃ (x : Mix I) (q : ℝ), (∀ i, 0 < x.p i) ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ c : Col I J, G.Control (fun _ => x) c α q ∧ G.Guarantees α q (fun _ => x) c) ∧
  (∃ (y : Mix J) (q : ℝ), (∀ j, 0 < y.p j) ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ r : Row I J, G.Control r (fun _ => y) α q ∧ G.Guarantees α q r (fun _ => y))

variable {G : Game I J} {α q : ℝ}

theorem Control.guarantees {r : Row I J} {c : Col I J} (H : G.Control r c α q) :
    G.Guarantees α q r c := by
  refine ⟨H.limit,H.tail,fun ε hε => ?_,fun ε hε => ?_⟩
  · have h : Tendsto (fun n : ℕ => |α| * (1-q)⁻¹ / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.eventually (gt_mem_nhds hε)).and
      (eventually_gt_atTop 0))
    exact ⟨N,fun n hn l => (H.uniform (hN n hn).2 l).trans_lt (hN n hn).1⟩
  · have h : Tendsto (fun t : ℝ => |α| * (1-q)⁻¹ * t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := |α| * (1-q)⁻¹)).mul (tendsto_id (x := (𝓝 (0:ℝ))))
    obtain ⟨a,ha,hb⟩ := Metric.eventually_nhds_iff.1 (h.eventually (gt_mem_nhds hε))
    refine ⟨min a 1,lt_min ha one_pos,fun δ hd hδ l => ?_⟩
    have T := H.discount hd (lt_min_iff.mp hδ).2.le l
    exact ⟨T.1,T.2.trans_lt (hb (by simpa [Real.dist_eq,abs_of_pos hd] using (lt_min_iff.mp hδ).1))⟩

theorem strong [Nonempty I] [Nonempty J] (H : G.Equalizers α) : G.StrongValue α := by
  obtain ⟨x,y,hx,hy⟩ := H
  obtain ⟨q,hq⟩ := row_control hx
  obtain ⟨p,hp⟩ := col_control hy
  have a := hq (fun _ => normalize y hy.1)
  have b := hp (fun _ => normalize x hx.1)
  exact ⟨⟨_,q,norm_pos x hx.1,a.nonneg,a.lt,fun c => ⟨hq c,(hq c).guarantees⟩⟩,
    ⟨_,p,norm_pos y hy.1,b.nonneg,b.lt,fun r => ⟨hp r,(hp r).guarantees⟩⟩⟩
end Game

end Graviterra.Absorption


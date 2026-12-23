module
public import TetraStereo.TransferSpan
@[expose] public section
/-! Graviterra · The first transfer from signed edge coordinates.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
namespace Graviterra.Transfer
open Graviterra.Simple Graviterra.Height
open scoped Classical
set_option maxHeartbeats 1200000

variable {L : AddSubgroup Point} {P H C : Finset Point} {q : Point}
  {g : Point → Point →ₗ[ℝ] ℝ} {p : ℕ} {a Q : V}



/-- The first descent step in the integer chart, including its matching digit. -/
theorem descend_digit (r : Geometry L P H C q g) (ch : Chart L p a)
    (eq : pt p Q = q) {f} (good : Correct L C p q a f) {y : V}
    (ly : pt p y ∈ L) (win : ∀ z ∈ C, 0 < g z (pt p y)) :
    below Q y ∧ below (f (code p a (diff y Q))) (diff y Q) := by
  have le : pt p Q ≤ pt p y := eq.symm ▸ (show q ≤ pt p y from descend r ly win)
  obtain ⟨u,hu,m,lm,hm⟩ := r.parity _ ly
  have large : q ≤ m := by
    apply descend r lm
    intro z hz
    have h := congrArg (g z) hm
    rw [map_add,map_add] at h
    linarith [win z hz,weak r hz hu]
  obtain ⟨w,hw,mw⟩ := represent r ch hu
  have diff_pt : pt p (diff y Q) = pt p y - q := by rw [pt_diff ch.pos le,eq]
  have lq := r.lattice _ (top_vertex _ _)
  have ld : pt p (diff y Q) ∈ L := diff_pt.symm ▸ L.sub_mem ly lq
  have ec : code p a (diff y Q) = code p a w := by
    apply (eqv ch ld mw.1).mpr
    have h : (2:ℝ)⁻¹ • (pt p (diff y Q) - pt p w) = m-q := by
      rw [diff_pt,hw,show pt p y - q - (q-u) = (m-q)+(m-q) by
        rw [show m-q+(m-q) = m+m-(q+q) by abel,hm];abel,
        ← two_smul ℝ,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
    rw [h]
    exact L.sub_mem lm lq
  refine ⟨(pt_le ch.pos _ _).mp le,(pt_le ch.pos _ _).mp ?_⟩
  rw [ec,lookup r ch good mw,hw,diff_pt]
  intro i
  have he := congrFun hm i
  simp only [Pi.add_apply] at he
  simp only [Pi.sub_apply]
  linarith [large i]

theorem selected (r : Geometry L P H C q g) (ch : Chart L p a)
    (eq : pt p Q = q) {f} (good : Correct L C p q a f)
    {k : ℕ} (hk : free p a Q k) :
    pt p (diff Q (f k)) ∈ C ∧ ∀ i, pt p (diff Q (f k)) ≠ q-unit i := by
  obtain ⟨v,ne⟩ := available ch eq good hk
  have le : pt p (f k) ≤ pt p Q := by
    rw [eq]
    exact sub_nonneg.mp (nn r (contact v))
  rw [pt_diff ch.pos le,eq]
  exact ⟨v,ne⟩

/-- Signed real contact geometry in a rank-one cyclic chart supplies all
finite sieve hypotheses concerning parity digits and positive mixtures. -/
theorem contacts (r : Geometry L P H C q g) (ch : Chart L p a)
    (eq : pt p Q = q) : ∃ f, Simple.Contacts p a Q f := by
  obtain ⟨f,good⟩ := have_correct r ch
  refine ⟨f,ch.pos,large_sum r ch eq,fixed r ch eq good,
      fun _ hk => bounded r ch eq good hk,?_,?_⟩
  · intro k hk d hd s h
    obtain ⟨hv,ne⟩ := selected r ch eq good hk
    exact no_extreme r ch eq hv ne hd h
  intro k hk y hy n d _ s h mix
  obtain ⟨hv,ne⟩ := selected r ch eq good hk
  exact descend_digit r ch eq good (on_lattice ch hy) (span_win r ch eq hv ne h mix)

end Graviterra.Transfer

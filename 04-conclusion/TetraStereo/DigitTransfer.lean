module
public import TetraStereo.TransferParity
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



theorem one_coord (r : Geometry L P H C q g) {u : Point}
    (hu : u ∈ C) (i : Fin 4) (ne : u ≠ q-unit i) : 1 ≤ u i := by
  have h := pair_dom r hu (r.axes i) ne i
  simp [unit] at h
  linarith

theorem positive (r : Geometry L P H C q g) {u : Point} (hu : u ∈ C)
    (i : Fin 4) : 0 < u i := by
  by_cases eq : u = q-unit i
  · simpa [eq,unit] using sub_pos.mpr (top_large r i)
  exact lt_of_lt_of_le zero_lt_one (one_coord r hu _ eq)

theorem nn (r : Geometry L P H C q g) {u : Point} (hu : u ∈ vertices C q) : 0 ≤ u := by
  simp only [vertices,Finset.mem_insert] at hu
  rcases hu with rfl|rfl|hu
  · exact le_rfl
  · exact fun i => le_trans zero_le_one (large₁ r i)
  exact fun i => (positive r hu i).le

private theorem null_le (r : Geometry L P H C q g) {u z : Point}
    (hz : z ∈ C) (hu : u ∈ vertices C q) (e : g z u = 0) : u ≤ z := by
  simp only [vertices,Finset.mem_insert] at hu
  rcases hu with rfl|rfl|hu
  · exact nn r (contact hz)
  · exact ((r.exposed _ hz).2.1.ne' e).elim
  by_cases ne : u = z
  · exact ne.le
  exact ((r.exposed _ hz).2.2 u hu ne).ne' e |>.elim

theorem same_mid (r : Geometry L P H C q g) {u v z : Point}
    (hu : u ∈ vertices C q) (hv : v ∈ vertices C q) (lz : z ∈ L)
    (mid : z + z = u + v) : u = v := by
  have hz : z ∈ vertices C q := r.empty z lz (by
    intro f b sup
    have e := congrArg f mid
    rw [map_add,map_add] at e
    linarith [sup _ hu,sup _ hv])
  simp only [vertices,Finset.mem_insert] at hz
  ext i
  have h := congrFun mid i
  simp only [Pi.add_apply] at h
  rcases hz with rfl|rfl|hz
  · simp only [Pi.zero_apply] at h
    linarith [show 0 ≤ u i from nn r hu i,show 0 ≤ v i from nn r hv i]
  · linarith [r.upper _ hu i,r.upper _ hv i]
  have e := congrArg (g z) mid
  rw [map_add,map_add,(r.exposed _ hz).1] at e
  have pu := weak r hz hu
  have pv := weak r hz hv
  linarith [null_le r hz hu (by linarith) i,null_le r hz hv (by linarith) i]

theorem digit_inj (r : Geometry L P H C q g) (ch : Chart L p a) {x y : V}
    (hx : Digit L C p q x) (hy : Digit L C p q y) (eq : code p a x = code p a y) :
    x = y := by
  have hl := L.add_mem (r.lattice _ hx.2) ((eqv ch hx.1 hy.1).mp eq)
  apply pt_inj ch.pos
  refine sub_right_inj.mp (same_mid r hx.2 hy.2 hl ?_)
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

def Correct (L : AddSubgroup Point) (C : Finset Point) (p : ℕ) (q : Point)
    (a : V) (f : ℕ → V) := ∀ k, k < 16 → Digit L C p q (f k) ∧ code p a (f k) = k

theorem have_correct (r : Geometry L P H C q g) (ch : Chart L p a) :
    ∃ f, Correct L C p q a f := by
  have e (k : ℕ) : ∃ y, k < 16 → Digit L C p q y ∧ code p a y = k := by
    by_cases h : k < 16
    · obtain ⟨y,hy⟩ := coverage r ch k h
      exact ⟨y,fun _ => hy⟩
    exact ⟨a,fun t => (h t).elim⟩
  choose f hf using e
  exact ⟨f,hf⟩

theorem lookup (r : Geometry L P H C q g) (ch : Chart L p a) {f : ℕ → V}
    (good : Correct L C p q a f) {x : V} (hx : Digit L C p q x) :
    f (code p a x) = x := by
  obtain ⟨h,e⟩ := good (code p a x) (by rw [code_formula]; omega)
  exact digit_inj r ch h hx e

end Graviterra.Transfer

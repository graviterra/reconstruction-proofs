module
public import TetraStereo.DigitTransfer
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



def axis (p : ℕ) (i : Fin 4) := pack (fun j => if j=i then p else 0)
def origin : V := ⟨0,0,0,0⟩
def start (p : ℕ) (Q : V) := [origin,axis p 0,axis p 1,axis p 2,axis p 3,Q]

theorem seed_spec (p : ℕ) (a Q : V) :
    seeds p a Q = (start p Q).map fun x => (code p a x,x) := by rfl

theorem pt_axis (ch : Chart L p a) (i : Fin 4) : pt p (axis p i) = unit i := by
  ext j
  simp [pt,axis,val_pack,unit,ite_div,(pos_real ch).ne']

theorem pt_origin (p : ℕ) : pt p origin = 0 := by
  ext i; fin_cases i <;> simp [pt,val,origin]

variable {f : ℕ → V}

theorem fixed (r : Geometry L P H C q g) (ch : Chart L p a)
    (eq : pt p Q = q) (good : Correct L C p q a f) :
    Known f (seeds p a Q) := by
  rw [seed_spec]
  rintro s hs
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
  apply lookup r ch good
  have e (i) : Digit L C p q (axis p i) := by
    rw [Digit,pt_axis ch]
    exact ⟨unit_in r i,contact (r.axes i)⟩
  simp only [start,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · simp [Digit,pt_origin,top_vertex]
  · exact e _
  · exact e _
  · exact e _
  · exact e _
  exact ⟨eq.symm ▸ r.lattice _ (top_vertex _ _),by simp [eq,vertices]⟩

theorem available (ch : Chart L p a)
    (eq : pt p Q = q) (good : Correct L C p q a f)
    {k : ℕ} (hk : free p a Q k) :
    q - pt p (f k) ∈ C ∧ ∀ i, q - pt p (f k) ≠ q - unit i := by
  simp only [free,seed_spec,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hk
  obtain ⟨hd,hc⟩ := good k hk.1
  have ne (x : V) (hx : x ∈ start p Q) : pt p (f k) ≠ pt p x := by
    intro he
    have z := hk.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have heq := pt_inj ch.pos he
    simp [← heq,hc] at z
  refine ⟨?_,fun i h => ne (axis p i) (by fin_cases i <;> simp [start])
    (by rw [pt_axis ch];exact sub_right_inj.mp h)⟩
  have hv := hd.2
  simp only [vertices,Finset.mem_insert] at hv
  rcases hv with h|h|h
  · exact (ne Q (by simp [start]) (by rw [eq];exact (sub_eq_zero.mp h).symm)).elim
  · exact (ne origin (by simp [start]) (by rw [pt_origin];exact sub_eq_self.mp h)).elim
  exact h

theorem digit_bounds (r : Geometry L P H C q g) (ch : Chart L p a)
    (eq : pt p Q = q) (good : Correct L C p q a f)
    {k : ℕ} (hk : free p a Q k) (i : Fin 4) :
    val (f k) i + p ≤ val Q i := by
  obtain ⟨hu,ne⟩ := available ch eq good hk
  have e := one_coord r hu i (ne i)
  rw [← eq,Pi.sub_apply,pt,pt] at e
  have h := pos_real ch
  field_simp at e
  exact_mod_cast (show (val (f k) i:ℝ) + p ≤ val Q i by linarith)

theorem large_sum (r : Geometry L P H C q g) (ch : Chart L p a)
    (eq : pt p Q = q) : p < wt Q := by
  have h := top_large r 0
  rw [← eq] at h
  change 1 < (Q.a:ℝ)/p at h
  rw [one_lt_div (pos_real ch)] at h
  have e : p < Q.a := by exact_mod_cast h
  unfold wt
  omega

end Graviterra.Transfer

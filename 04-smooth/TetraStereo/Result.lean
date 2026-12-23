module
public import TetraStereo.Join
public import TetraStereo.SmoothGeom
@[expose] public section
/-! Graviterra · The sharp bound, the three equality cases and the converse. -/
noncomputable section
namespace Graviterra.Smooth
open Finset
open Replication.Descent (value)
open Replication.Fourteen (P row)

def lattice (x : Q) : P := row x.a x.b x.c x.d
def table (k : Fin 3) := if k.val = 0 then row0.toFinset else if k.val = 1 then row1.toFinset else row2.toFinset
def unit : Q := ⟨1,1,1,1⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
theorem lower {N : ℕ} {w q : Q} {U : Finset Q} (h : Frame N w q U) :
    29 ≤ N ∧ (N ≤ 29 → N = 29 ∧ w = unit ∧ q = top ∧ ∃ k, U = table k) := by
  by_cases le : N ≤ 29
  · obtain ⟨rfl,e⟩ := checked q (top_mem h le) U (reduce h)
    have t := (cap h).2
    have cost30 : wt top = 30 := by rfl
    refine ⟨by omega,fun _ => ⟨by omega,price h (by omega),rfl,?_⟩⟩
    rcases e with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    exact ⟨2,e⟩
  exact ⟨by omega,fun l => (le l).elim⟩

private theorem injective : Function.Injective lattice := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ t
  have e0 : (a:ℤ) = e := congrFun t 0
  have e1 : (b:ℤ) = f := congrFun t 1
  have e2 : (c:ℤ) = g := congrFun t 2
  have e3 : (d:ℤ) = h := congrFun t 3
  congr 1 <;> omega

theorem identify (k : Fin 3) (x : Q) :
    x ∈ table k ↔ ∃ i, lattice x = Models.contact k i := by
  have fw : ∀ k : Fin 3, ∀ v ∈ table k, ∃ i : Fin 14, ∀ j, lattice v j = Models.contact k i j := by
    decide +kernel
  have bw : ∀ k : Fin 3, ∀ i : Fin 14, ∃ v ∈ table k, ∀ j, lattice v j = Models.contact k i j := by
    decide +kernel
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := fw k _ hx
    exact ⟨i,funext hi⟩
  rintro ⟨i,hi⟩
  obtain ⟨v,hv,eq⟩ := bw k i
  exact injective (hi.trans (funext eq).symm) ▸ hv

private theorem transfer (k : Fin 3) (x : Q) :
    x ∈ insert zero (insert top (table k)) ↔ lattice x ∈ Models.D k := by
  have z : lattice zero = 0 := by funext i; fin_cases i <;> rfl
  simp only [mem_insert,identify]
  constructor
  · rintro (rfl|rfl|⟨i,h⟩)
    · rw [z]; exact Models.zero_mem k
    · exact Models.top_mem k
    rw [h]
    exact Models.contact_mem k i
  intro hx
  rcases Models.decompose hx with a|a|a
  · exact .inr (.inr a)
  · exact .inr (.inl (injective a))
  exact .inl (injective (a.trans z.symm))


private def val (a : P) (x : Q) : ℝ := value a (lattice x)
private theorem lin (a : P) : Linear (val a) := by
  intro x y
  have e : lattice (plus x y) = lattice x + lattice y := by
    funext i
    fin_cases i <;> simp [lattice,plus,row]
  simp [val,e,value,mul_add,Finset.sum_add_distrib]

theorem frame (k : Fin 3) : Frame 29 unit top (table k) := by
  refine ⟨by decide,by unfold Pos; decide,by unfold Pos; decide,by decide,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (show ∀ k : Fin 3, ∀ x ∈ table k, 0 < cost unit x ∧ cost unit x ≤ 29 from by decide +kernel) k
  · exact (show ∀ k : Fin 3, (table k).card = 14 from by decide +kernel) k
  · exact (show ∀ k : Fin 3, ∀ x ∈ table k, Below x top from by unfold Below; decide +kernel) k
  · exact (show ∀ k : Fin 3, ∀ x ∈ anchors top, x ∈ table k from by decide +kernel) k
  · intro i hi
    exact (show ∀ k : Fin 3, ∀ i : Fin 16, ∃ x ∈ insert zero (insert top (table k)),
      code x = i.val from by decide +kernel) k ⟨i,hi⟩
  · intro x h
    apply (transfer k x).mpr
    apply (Models.empty_hull k _).mp
    intro a b hb
    have hl : Linear (fun y => -val a y) := by
      intro u v
      dsimp only
      rw [lin a u v]; ring
    have h' := h _ hl (-(b:ℝ)) (fun y hy => neg_le_neg (by
      unfold val
      exact_mod_cast hb _ ((transfer k y).mp hy)))
    have e : val a x ≤ (b:ℝ) := neg_le_neg_iff.mp h'
    unfold val at e
    exact_mod_cast e
  obtain ⟨g,hz,hp,hq⟩ := Models.exposure k
  have select : ∀ v, ∃ i, v ∈ table k → lattice v = Models.contact k i := by
    intro v
    by_cases hv : v ∈ table k
    · obtain ⟨i,hi⟩ := (identify k v).mp hv
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h => (hv h).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice select
  refine ⟨fun v => val (g (f v)), fun v hv => ⟨lin _,?_,?_,?_⟩⟩
  · simp [val,hf v hv,hz]
  · have eq : lattice top = Models.q := rfl
    dsimp only [val]
    rw [eq]
    exact_mod_cast hq (f v)
  intro u hu huv
  have ne : f v ≠ f u := by
    intro e
    apply huv
    apply injective
    rw [hf u hu,hf v hv,e]
  dsimp only [val]
  rw [hf u hu]
  exact_mod_cast hp _ _ ne

theorem sharp {N : ℕ} (w q : Q) (U : Finset Q) (capN : N ≤ 29) :
    Frame N w q U ↔ N = 29 ∧ w = unit ∧ q = top ∧ ∃! k, U = table k := by
  constructor
  · intro h
    obtain ⟨a,b,c,k,e⟩ := (lower h).2 capN
    have inj : ∀ j k : Fin 3, table j = table k → j = k := by decide +kernel
    exact ⟨a,b,c,k,e,fun y hy => inj _ _ (hy.symm.trans e)⟩
  rintro ⟨rfl,rfl,rfl,k,rfl,_⟩
  exact frame k

end Graviterra.Smooth

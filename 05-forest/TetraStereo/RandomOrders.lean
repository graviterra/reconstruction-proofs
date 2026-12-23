module
public import TetraStereo.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Graviterra · A product order law for both reductions of Lemma 5
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I]


variable {G : Graph I} {L w : I → I → ℝ} {d x : I → ℝ} {i j : I}


private theorem deterministic (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (cw : Coins G L d w) (no : ∀ i j, ¬ Mixed L i j) : Independent G x w := by
  have unit : step L x ≤ x := by
    intro i
    exact (add_le_add (h.pure i (no i)) le_rfl).trans_eq (congrFun he i)
  obtain ⟨z,hz,hzx,ez⟩ := fixed_below (fun i j => (h.form.2 i j).cell) hx unit
  obtain ⟨f,hf,rfl⟩ := sort_pure h.form hz ez no
  rw [order_eq_paths G f ez] at hzx
  refine ⟨PUnit.{u+1},inferInstance,fun _ => 1,fun _ => f,fun _ => zero_le_one,
    by simp,fun _ => hf,fun i => by simpa using hzx i,?_⟩
  intro D hd
  simp only [Fintype.sum_unique,one_mul]
  apply prod_congr rfl
  rintro ⟨a,b⟩ hab
  rw [(cw a b).2 (no a b)]
  have pos : (0:ℝ) < G.q a b := Nat.cast_pos.mpr (hd _ hab).1
  by_cases e : f b < f a <;> simp [ordered,e,pos]

private theorem reduce (n : ℕ) (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (cw : Coins G L d w) (bound : (active L).card ≤ n) : Independent G x w := by
  induction n using Nat.strong_induction_on generalizing L x d w with
  | ind n ih =>
    by_cases no : ∀ i j, ¬ Mixed L i j
    · exact deterministic h hx he cw no
    push Not at no
    obtain ⟨a,b,m⟩ := no
    obtain ⟨i,hi,mi⟩ := exists_min_image (active L) x ⟨a,(mem_active _).mpr ⟨b,m⟩⟩
    obtain ⟨j,mj⟩ := (mem_active i).mp hi
    have ne : i ≠ j := by
      rintro rfl
      exact mj.1.ne' (h.form.1 i)
    have rev : Mixed L j i := ⟨mj.2,mj.1⟩
    have best (a b : I) (r : Mixed L a b) : x i ≤ x a := mi a ((mem_active a).mpr ⟨b,r⟩)
    obtain ⟨y,z,pos,ny,nz,ey,ez,na,nb,one,cost⟩ := both h hx he cw mj best
    have left := ih _ ((decreases h hx he mj (G.q i j)).trans_le bound)
      (ready_turn h hx he mj) ny ey (cw.after ne pos) le_rfl
    have right := ih _ ((decreases h hx he rev (G.q j i)).trans_le bound)
      (ready_turn h hx he rev) nz ez (cw.after ne.symm (by rw [G.symm]; exact pos)) le_rfl
    exact Independent.merge left right na nb one cost

theorem product_orders (h : Ready G L d) (hx : 0 ≤ x) (hs : supply d L x ≤ x) :
    ∃ w, Coins G L d w ∧ Independent G x w := by
  obtain ⟨w,cw⟩ := coins_exist h
  obtain ⟨y,hy,le,ey⟩ := supply_below (fun a b => (h.form.2 a b).cell) h.pos hx hs
  obtain ⟨A,inst,p,f,np,one,inj,cost,factor⟩ := reduce _ h hy ey cw le_rfl
  exact ⟨w,cw,A,inst,p,f,np,one,inj,fun i => (cost i).trans (le i),factor⟩

/-- Independent pair rounding of the reduced table. The first statement
covers the real unit residual and the second a strictly winning integer vector. -/
theorem independent_rounding (G : Graph I) (L : I → I → ℝ) (h : Form G L) :
    (∀ x : I → ℝ, 0 ≤ x → (∀ i, 1 + (∑ j, L i j * x j) ≤ x i) →
      ∃ w, Coins G L (fun _ => 1) w ∧ Independent G x w) ∧
    (∀ n : I → ℕ, (∀ i, (∑ j, L i j * (n j:ℝ)) < n i) →
      ∃ d w, Coins G L d w ∧ Independent G (fun i => n i) w) := by
  refine ⟨fun _ hx hs => product_orders (unit_ready h) hx hs,?_⟩
  intro n win
  obtain ⟨d,hd,hm,hp,hs⟩ := seed n h win
  exact ⟨d,product_orders (x:=fun i => (n i:ℝ)) ⟨h,hd,hm,hp⟩ (fun _ => Nat.cast_nonneg _) hs⟩

#print axioms independent_rounding

end Graviterra.Delay.Prefix

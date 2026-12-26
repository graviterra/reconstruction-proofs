module
public import TetraStereo.SynthesisActual

@[expose] public section
/-! Graviterra · One binary game, its closure, and the exact coefficient on that same table. -/
noncomputable section
namespace Graviterra.Absorption.Binary
open Finset Matrix Filter Topology Game Module
open scoped Classical IntermediateField
variable {I : Type} [Fintype I] [Nonempty I] {G : Game I I}
  {u v : Mix I} {θ ε α : ℝ} {l b : ℚ}


open Graviterra.Cost Graviterra.Capped
variable {n p t : ℕ} {r μ : ℝ} {D Q : Matrix (Fin n) (Fin n) ℚ}
    {x y : Fin n → ℝ} {P N : Word n p}

def coefficient (G : Game I I) (u v : Mix I) (r : ℝ) :=
  (1+r)/(1-joint u v G.waiting)

def GameCost (G : Game I I) (u v : Mix I) (r ε : ℝ) :=
  let c := coefficient G u v r
  1+r ≤ c ∧ c ≤ (1+r)/(1-ε) ∧ c ∈ ℚ⟮r⟯ ∧
    (Irrational r → 1+r < c) ∧
    ∃ (C : Set (Option I) → Set (Option I)) (W : ℝ → ℕ),
      Implements C none some (wins G) (defeats G) ∧
      (∀ t : ℝ, 0 ≤ t → ((∃ k, Double.Guarantee C t k) ↔ t < r)) ∧
      (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, Double.Guarantee C (r-δ) k ↔ W δ ≤ k) ∧
      Tendsto (fun δ => δ*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 c)

theorem exact_cost {c : ℝ} (hr : 0 < r) (hu : ε < 1)
    (h : Realizes G u v (r/(1+r)) ε)
    (hc : coefficient G u v r = c)
    (d : Dual (signed (wins G) (defeats G) r) 1 c)
    (p : Primal (signed (wins G) (defeats G) r) 1 c) : GameCost G u v r ε := by
  obtain ⟨C,impl⟩ := implements_signs h.columns
  have bound : 1-ε ≤ 1-joint u v G.waiting := sub_le_sub_left (h.row_fast v) _
  have cp : 0 < c := by
    rw [←hc,coefficient]
    exact div_pos (by positivity) ((sub_pos.mpr hu).trans_le bound)
  obtain ⟨W,hw,ht⟩ := Cost.limit d p cp one_pos
  have eq (t : ℝ) (ht : 0 ≤ t) (k) :
      Double.Guarantee C t k ↔ budget (wins G) (defeats G) t k :=
    (impl.2 t ht (fun _ => 1) k).symm
  have cut (t : ℝ) (ht : 0 ≤ t) :
      (∃ k, Double.Guarantee C t k) ↔ t < r :=
    (exists_congr (eq t ht)).trans (threshold d p cp one_pos _)
  have least : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, Double.Guarantee C (r-δ) k ↔ W δ ≤ k := by
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hd k
    exact (eq _ (sub_nonneg.mpr hd.2.le) k).trans (hw _ hd.1 k)
  obtain ⟨_,_,_,mem,b⟩ := Cost.necessary (i:=none) (A:=Set.range some) impl.1 hr cp.ne'
    cut W least ht
  have up : c ≤ (1+r)/(1-ε) := by
    rw [←hc,coefficient]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hu) bound
  have h1 := b rfl
  unfold GameCost
  dsimp only
  rw [hc]
  exact ⟨h1.elim le_of_lt (fun e => e.1.ge),up,mem,
    fun hq => h1.resolve_right (fun e => hq e.2),C,W,impl,cut,least,by simpa using ht⟩

theorem both (ha : IsAlgebraic ℚ r) (hr : 0 < r)
    (he : 0 < ε) (hu : ε < 1) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (T : Game J J)
      (a b : Mix J), Realizes T a b (r/(1+r)) ε ∧ GameCost T a b r ε := by
  let θ := r/(1+r)
  have hθ := ratio_algebraic ha
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show 1 - ε/4 < 1 by linarith)
  have hm : (q:ℝ) ∈ ℚ⟮θ⟯ := by simp
  obtain ⟨n,hn,D,Q,x,y,hc⟩ := Pencil.coarse θ (ε/4) q hθ
    (by unfold θ;positivity) ((div_lt_one (by positivity)).mpr (by linarith))
    (by positivity) hm (by linarith) hq'
  let : NeZero n := ⟨hn.ne'⟩
  let := IntermediateField.adjoin.finiteDimensional hθ.isIntegral
  obtain ⟨B,hB⟩ := Graviterra.Cyclotomic.large ℚ⟮θ⟯
  obtain ⟨p,hp,t,hl,ht,P,N,cnt,cross⟩ := prime_words hc he hu hq hq' B
  have cnt' : Counts D Q P N ε t := cnt
  obtain ⟨s,u,v,hx,hy,H⟩ := concrete hc he hu (hB p hp.out hl) ht cnt' cross
  have hcoarse := relax hc (by linarith)
  obtain ⟨d,w⟩ := code_certificates ha hr hcoarse (by linarith) cnt' ht s
  refine ⟨Move n p,inferInstance,inferInstance,code P N s,u,v,H,exact_cost hr hu H ?_ d w⟩
  have eq : lossMass (code P N s) u v = (t:ℝ)/p * ((q:ℝ)/(1+r)) := by
    unfold lossMass
    rw [hx,hy,moved_joint cnt' s,(pencil_law hr hcoarse).mean]
  rw [coefficient,←loss_identity hr H he hu,eq]
  field_simp

end Graviterra.Absorption.Binary

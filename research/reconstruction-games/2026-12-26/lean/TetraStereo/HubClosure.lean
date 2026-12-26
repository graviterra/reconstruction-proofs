module
public import TetraStereo.HubIrrational
public import TetraStereo.RowSharp
/-! Graviterra · The integer penalty in the hub example of ONE. -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Graviterra.Capped.Hub
variable {k : ℕ} {r t δ a z ε : ℝ}

open Peel Graviterra.Endpoint

theorem price_eq (ht : 0 ≤ t) : price (P k) (N k) t = W k t := by
  apply congrArg sInf
  ext T
  exact budget ht

def Witness (k : ℕ) (r a : ℝ) :=
  ∃ C : Set (Option (Option (Fin k))) → Set (Option (Option (Fin k))),
    Implements C none some (P k) (N k) ∧
    (∀ t, 0 ≤ t → ((∃ j, Double.Guarantee C t j) ↔ t < r)) ∧
    (∀ t, 0 ≤ t → t < r → ∀ j, Double.Guarantee C t j ↔ W k t ≤ j) ∧
    (let A := Set.range (some : Option (Fin k) → Option (Option (Fin k)))
     let U := plus A (C:=C) (i:=none)
     let V := minus A (C:=C) (i:=none)
     Run U V r Set.univ 1 ∧ Leading U V r 1 a)

theorem Root.realize (h : Root k r)
    (l : Tendsto (fun δ => δ*W k (r-δ)) (𝓝[>] 0) (𝓝 a)) :
    Witness k r a := by
  have H : Row.SharpAt (P k) (N k) r 1 :=
    Row.Hub.exact h.pos (by linarith [h.id])
  obtain ⟨_,_,_,C,c,imp,ld,cut,least,hp⟩ := H
  have e : c = a := by
    apply tendsto_nhds_unique _ l
    apply ld.2.2.1.congr'
    filter_upwards [near h.pos] with δ he
    simp [scaled,price_eq he.2.1]
  subst c
  exact ⟨C,imp,cut,fun t ht lt j => by rw [least t ht lt j,price_eq ht],hp⟩

theorem persistent : Witness 4 (1/2) 3 ∧
    Tendsto (fun δ => δ*Q 4 (1/2-δ)) (𝓝[>] 0) (𝓝 (9/4)) ∧
    Tendsto (fun δ => W 4 (1/2-δ) / Q 4 (1/2-δ)) (𝓝[>] 0) (𝓝 (4/3)) := by
  refine ⟨four.realize integer_limit,?_,ratio⟩
  convert four.real_limit using 2
  norm_num [lead, main]

theorem no_penalty (hk : 0 < k) (ns : ¬IsSquare k) :
    let r := (Real.sqrt (k:ℝ))⁻¹
    Witness k r (lead k r) ∧ Tendsto (fun δ => δ*Q k (r-δ)) (𝓝[>] 0) (𝓝 (lead k r)) :=
  ⟨(root_sqrt hk).realize (nonsquare hk ns).1,(nonsquare hk ns).2⟩

end Graviterra.Capped.Hub

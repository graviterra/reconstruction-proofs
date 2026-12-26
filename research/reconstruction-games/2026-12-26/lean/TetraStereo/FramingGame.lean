module
public import TetraStereo.FramingFixed
/-! # Graviterra · Full support at value zero and the single-letter obstruction

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
namespace Graviterra.Isolation.Framing
variable {d k : ℕ} {g : Gaps d k} {x : Word d}
open Prefixes

def law {α : Type} [Fintype α] (u : α → ℝ) := (∀ i, 0 < u i) ∧ ∑ i, u i = 1

theorem normal {α : Type} [Fintype α] [Nonempty α] {u : α → ℝ}
    (hu : ∀ i, 0 < u i) : law (fun i => u i / ∑ j, u j) := by
  have h := sum_pos (s:=univ) (fun i _ => hu i) univ_nonempty
  exact ⟨fun i => div_pos (hu i) h,by rw [←sum_div,div_self h.ne']⟩

theorem game (hx : ∀ i, 0 < x i) : EqTest g x ↔
    ∃ (A : Idx d → Idx k → ℝ) (u : Idx k → ℝ) (v : Idx d → ℝ),
      (∀ i, rank (col g i) (A i)) ∧ law u ∧ law v ∧
      (∀ i, v i = (x i:ℝ)/∑ j, (x j:ℝ)) ∧
      (∀ i, 0 ≤ ∑ a, u a * A i a) ∧ (∀ a, ∑ i, A i a * v i ≤ 0) := by
  have hx' (i) : 0 < (x i:ℝ) := by exact_mod_cast hx i
  have hS := sum_pos (s:=univ) (fun i _ => hx' i) univ_nonempty
  rw [equilibrium]
  constructor
  · rintro ⟨u,hu,A,h,r,o⟩
    refine ⟨A,_,_,o,normal hu,normal hx',fun _ => rfl,fun i => ?_,fun a => ?_⟩
    · simp only [div_mul_eq_mul_div,←sum_div,h,zero_div,le_refl]
    · simp only [←mul_div_assoc,←sum_div,r,zero_div,le_refl]
  rintro ⟨A,u,v,o,hu,hv,hv',c,r⟩
  have e : ∑ i, (∑ a, u a * A i a) * v i = ∑ a, u a * ∑ i, A i a * v i := by
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have hl (i) := mul_nonneg (c i) (hv.1 i).le
  have hr (a) := mul_nonpos_of_nonneg_of_nonpos (hu.1 a).le (r a)
  have E := le_antisymm (e.le.trans (sum_nonpos (s:=univ) fun a _ => hr a))
    (sum_nonneg fun i _ => hl i)
  refine ⟨u,hu.1,A,fun i => ?_,fun a => ?_,o⟩
  · have eq := (sum_eq_zero_iff_of_nonneg fun i _ => hl i).mp E i (mem_univ _)
    exact (mul_eq_zero.mp eq).resolve_right (hv.1 i).ne'
  rw [e] at E
  have eq := (sum_eq_zero_iff_of_nonpos fun a _ => hr a).mp E a (mem_univ _)
  have H := (mul_eq_zero.mp eq).resolve_left (hu.1 a).ne'
  simp only [hv',←mul_div_assoc,←sum_div] at H
  exact (div_eq_zero_iff.mp H).resolve_right hS.ne'

theorem reweight {y : Word d} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    EqTest g x ↔ EqTest g y := by
  simp only [equilibrium,invariant hx,invariant hy]

theorem single {f : Gaps d k} {B : ℤ} (hB : 1 ≤ B)
    (ho : respects g f) (h : ∀ w, valid B w → (win f w ↔ ray x w))
    (hp : 0 < x none) (i : Fin d) (hi : x (some i) = 0)
    (hs : Function.Injective (ext g (some i))) :
    ∃ a, g a (some i) < 0 := by
  let w : Word d := fun j => if j = some i then 1 else 0
  have hv : valid B w := by
    refine ⟨fun j => by unfold w;split <;> omega,?_,?_⟩ <;> simp [size,w,hB]
  by_contra! hn
  have hw : win f w := by
    intro a
    have ha : g a (some i) ≠ 0 := fun e => by
      have : some a = none := hs (show ext g (some i) (some a) = ext g (some i) none from e)
      contradiction
    have hf : 0 < f a (some i) := ho _ none (some a) (lt_of_le_of_ne (hn a) ha.symm)
    simpa [score,w] using hf
  have hh := (h w hv).mp hw i
  simp [w,hi] at hh
  exact hp.ne' hh

end Graviterra.Isolation.Framing


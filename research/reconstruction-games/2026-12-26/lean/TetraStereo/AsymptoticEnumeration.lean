module
public import TetraStereo.AsymptoticProject
public import TetraStereo.AsymptoticPositive
public import Mathlib.Data.Int.Interval
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Poly
variable {K : IntermediateField ℚ ℝ} {X I J : Type}

open Transfer
variable {F : Forms K X}

theorem Test.integral_bound {f : X → ℝ} (hf : F.Is f) {p : X → Prop}
    (hp : Test F p) (C : ℝ) (b : ∀ x, p x → |f x| ≤ C) :
    Test F (fun x => p x ∧ ∃ n : ℤ, f x = n) := by
  let s := Icc (-⌈C⌉) ⌈C⌉
  refine (hp.conj (Test.some_mem s (p:=fun x n => f x = n)
    (fun n _ => Test.eq hf (F.const (K.intCast_mem n))))).iff ?_
  intro x
  refine and_congr_right fun hx => ⟨fun ⟨n,_,e⟩ => ⟨n,e⟩,?_⟩
  rintro ⟨n,e⟩
  have le := abs_le.mp ((b x hx).trans (Int.le_ceil C))
  rw [e] at le
  exact ⟨n,mem_Icc.mpr (by exact_mod_cast le),e⟩

theorem Test.box [Fintype I] {f : X → I → ℝ} (hf : ∀ i, F.Is fun x => f x i) (m : ℕ) :
    Test F (fun x => ∀ i, |f x i| ≤ m) := by
  simp only [abs_le]
  exact Test.all fun i => (Test.le (F.const (neg_mem (K.natCast_mem m))) (hf i)).conj
    (Test.le (hf i) (F.const (K.natCast_mem m)))

theorem Test.naturals [Fintype I] {f : X → I → ℝ} (hf : ∀ i, F.Is fun x => f x i) (m : ℕ) :
    Test F (fun x => ∀ i, ∃ n : ℕ, n ≤ m ∧ f x i = n) := by
  apply Test.all
  intro i
  simpa using Test.some_mem (range (m+1)) (p:=fun x n => f x i = n)
    (fun n _ => Test.eq (hf i) (F.const (K.natCast_mem n)))

theorem Forms.eval [Fintype I] {A : J → I → ℝ} (ha : ∀ j i, A j i ∈ K) {f : X → I → ℝ}
    (hf : ∀ i, F.Is fun x => f x i) (j) : F.Is fun x => evalR A (f x) j :=
  Forms.total (f:=fun x i => A j i*f x i) fun i => F.mul (ha j i) (hf i)

/-- On any prescribed box the integer conditions are finite disjunctions. -/
theorem Test.image [Fintype I] [Fintype J] (r : ℝ) (h : IsAlgebraic ℚ r)
    {F : Forms ℚ⟮r⟯ X} (A : I → J → ℚ⟮r⟯) (m : ℕ) {f : X → I → ℝ}
    (hf : ∀ i, F.Is fun x => f x i) :
    Test F (fun x => (∀ i, |f x i| ≤ m) ∧
      f x ∈ closure (lattice fun i j => (A i j:ℝ))) := by
  obtain ⟨T,inst,φ,P,s,H⟩ := finite_description r h A
  let V i j := (P i j : ℝ)
  let W i k := (A i (φ k) : ℝ)
  let v (x : X) := evalR V (f x)
  have hv (k) : F.Is fun x => v x k :=
    Forms.eval (A:=V) (fun i j => (P i j).property) hf k
  have heq : Test F (fun x => evalR W (v x) = f x) := by
    simp only [funext_iff]
    exact Test.all fun i => Test.eq (Forms.eval (A:=W) (fun i j => (A i (φ j)).property) hv i)
      (hf i)
  let g x (u : T → ℤ) := ∑ k, (u k:ℝ) * v x k
  let box x := ∀ i, |f x i| ≤ m
  have hb : Test F box := Test.box hf m
  have ok : Test F (fun x => ∀ u ∈ s, box x ∧ ∃ n : ℤ, g x u = n) := by
    refine Test.all_mem s fun u _ => ?_
    have hg : F.Is fun x => g x u :=
      Forms.total (f:=fun x k => (u k:ℝ)*v x k) fun k => F.mul
        (IntermediateField.intCast_mem _ _) (hv k)
    apply Test.integral_bound hg hb ((∑ k, |(u k:ℝ)|)*(size V * m))
    intro x hbox
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa using growth V (f x) zero_le_one (Nat.cast_nonneg m) (fun i => by simpa using hbox i) k
  refine (hb.conj (heq.conj ok)).iff fun x => ?_
  rw [H]
  exact and_congr_right fun hx => and_congr_right fun _ =>
    ⟨fun e u hu => (e u hu).2,fun e u hu => ⟨hx,e u hu⟩⟩

end Graviterra.Poly

module

public import TetraStereo.Replication.Bounds

/-!
# Graviterra · Bounded column multiplicities and subsets of positions

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

@[expose] public section
noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I J : Type*} [Fintype J]

/-- Pair tests may use only the available copies of each column. -/
structure Limited (G : Graph I) (g : I → J → ℝ) (w : J → ℕ) : Prop where
  cap : ∀ i j, g i j ≤ 1
  single : ∀ i k j, 0 < g i j → 0 < g k j → i = k
  block : ∀ i k, i ≠ k → ∀ v : J → ℕ, (∑ j, v j) ≤ G.q i k + 1 → v ≤ w →
    (∑ j, g i j * (v j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j:ℝ)) ≤ 0

/-- A test on expanded positions can use each position at most once. -/
abbrev Once (G : Graph I) (g : I → J → ℝ) := Limited G g (fun _ => 1)

theorem Limited.mono {G : Graph I} {g : I → J → ℝ} {w v : J → ℕ}
    (hg : Limited G g w) (le : v ≤ w) : Limited G g v :=
  ⟨hg.cap,hg.single,fun i k ne p len hp => hg.block i k ne p len (hp.trans le)⟩

theorem Legal.limited {G : Graph I} {g : I → J → ℝ} (hg : Legal G g) (w : J → ℕ) :
    Limited G g w := ⟨hg.cap,hg.single,fun i k ne p len _ => hg.block i k ne p len⟩

theorem once_block (G : Graph I) (g : I → J → ℝ) (hg : Once G g)
    (i k : I) (e : i ≠ k) (V : Finset J) (h : V.card ≤ G.q i k + 1) :
    (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0 := by
  classical
  let v := fun w => if w ∈ V then 1 else (0:ℕ)
  have he : univ.filter (fun w => w ∈ V) = V := by ext; simp
  have hc : (∑ w, v w) = V.card := by
    unfold v
    rw [← sum_filter,he]
    simp
  have ht (r : I) : (∑ w, g r w * (v w:ℝ)) = ∑ w ∈ V, g r w := by
    simp only [v,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,he]
  have le : ∀ j, v j ≤ 1 := by intro j; unfold v; split <;> omega
  simpa only [ht] using hg.block i k e v (hc.trans_le h) le

theorem Once.of_subsets {G : Graph I} {g : I → J → ℝ}
    (cap : ∀ i j, g i j ≤ 1)
    (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (block : ∀ i k, i ≠ k → ∀ V : Finset J, V.card ≤ G.q i k + 1 →
      (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0) : Once G g := by
  refine ⟨cap,single,?_⟩
  intro i k ne v len le
  let V := univ.filter fun j => v j = 1
  have eq (j : J) : (if v j = 1 then 1 else 0) = v j := by
    have b : v j ≤ 1 := le j
    split <;> omega
  have size : V.card = ∑ j, v j := by
    rw [card_eq_sum_ones,sum_filter]
    exact sum_congr rfl fun j _ => eq j
  have val (a) : (∑ j ∈ V, g a j) = ∑ j, g a j * (v j:ℝ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    conv_rhs => rw [←eq j]
    simp [mul_ite]
  simpa only [val] using block i k ne V (size.trans_le len)

theorem limited_positions (G : Graph I) (g : I → J → ℝ) (w : J → ℕ)
    (hg : Limited G g w) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    Once G (fun i (a : Σ j, Fin (w j)) => g i a.1) ∧
    (∀ i, 0 < ∑ a : (Σ j, Fin (w j)), g i a.1) ∧
    Fintype.card (Σ j, Fin (w j)) = ∑ j, w j := by
  refine ⟨⟨fun i a => hg.cap i a.1, fun i k a => hg.single i k a.1, ?_⟩, ?_, ?_⟩
  · intro i k e p hp bound
    rw [Fintype.sum_sigma] at hp
    have b (j : J) : (∑ a : Fin (w j), p ⟨j,a⟩) ≤ w j := by
      simpa using (sum_le_sum (s := univ) (f := fun a : Fin (w j) => p ⟨j,a⟩)
        (g := fun _ => 1) (fun a _ => bound ⟨j,a⟩))
    simpa only [Fintype.sum_sigma,Nat.cast_sum,mul_sum] using
      hg.block i k e (fun j => ∑ a : Fin (w j), p ⟨j,a⟩) hp b
  · intro i
    simpa [Fintype.sum_sigma,mul_comm] using hw i
  · simp [Fintype.card_sigma]

#print axioms once_block
#print axioms Once.of_subsets
#print axioms limited_positions
end Replication.GraphMargin

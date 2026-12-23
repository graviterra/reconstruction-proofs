module
public import TetraStereo.OrderSample
public import TetraStereo.OncePrice
public import TetraStereo.OncePrune
@[expose] public section
/-!
# Graviterra · Simultaneous expected counts from subset tests alone
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
noncomputable section
open Finset Replication.GraphMargin
namespace Graviterra.Delay.Prefix

theorem prices_available {I J : Type*} [Fintype I] [Fintype J]
    (G : Graph I) (r : I → ℕ) : OncePrices G r J :=
  fun c g w h win => limited_priced_lower I J G r c g w h win

theorem general_win {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (q : I → I → ℕ) (r : I → ℕ) (g : I → J → ℝ)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (cap : ∀ i j, g i j ≤ 1)
    (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (block : ∀ i k, i ≠ k → ∀ V : Finset J, V.card ≤ q i k + 1 →
       (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    let V := fun i => univ.filter fun w => 0 < g i w
    let B := fun i => univ.filter fun k => 0 < q i k
    let D := fun i => (r i : ℝ) + ∑ k ∈ B i, -(∑ w ∈ V k, g i w)
    ∃ M : I → ℕ, ∃ n : ℕ, ∃ p : (I → Fin n) → ℝ, ∃ f x : (I → Fin n) → I → ℕ,
      (∀ i, (∃ U ⊆ V i, U.card = M i ∧ D i < ∑ w ∈ U, g i w) ∧
         ∀ U ⊆ V i, U.card < M i → ∑ w ∈ U, g i w ≤ D i) ∧
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧ (∀ a, Function.Injective (f a)) ∧
      (∀ a i, x a i = (1 + r i) + ∑ k, if f a k < f a i then q k i * x a k else 0) ∧
      (∀ i, (∑ a, p a * x a i) ≤ M i ∧ M i ≤ (V i).card) ∧
      ∀ c : I → ℕ, ∃ a, p a ≠ 0 ∧
        (∑ i, c i * x a i) ≤ ∑ i, c i * M i := by
  let G : Graph I := ⟨q,symm,diag⟩
  have leg : Once G g := Once.of_subsets cap single block
  obtain ⟨M,hM,law⟩ := once_simultaneous G g r (prices_available G r) leg hw
  have bound : ∀ i, M i ≤ (P g i).card := by
    intro i
    obtain ⟨U,sub,card,_⟩ := (hM i).1
    exact card.symm.trans_le (card_le_card sub)
  obtain ⟨n,p,f,x,np,mass,inj,recurs,cost,price⟩ := detailed G g r M law bound
  exact ⟨M,n,p,f,x,hM,np,mass,inj,recurs,cost,price⟩


theorem limited_expected {I J : Type*} [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (r : I → ℕ) (w : J → ℕ)
    (leg : Limited G g w) (win : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) :
    ∃ t : I → ℕ, OnceLocalBudget G (fun i (a : Σ j, Fin (w j)) => g i a.1) r t ∧
      Law G r (fun i => t i) ∧ ∀ i, 1 + r i ≤ t i ∧ t i ≤ hits g w i := by
  exact once_limited_word G g r w (prices_available G r) leg win

end Graviterra.Delay.Prefix

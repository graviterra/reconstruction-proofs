module
public import TetraStereo.Primal

/-!
# Graviterra · Four-contact arithmetic and coordinates relative to three contacts
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Frontier
open Graviterra.Criterion
variable {I D : Type}

def SectorCircuit (w : I → D → ℕ) : Prop :=
  ∀ {r s x y : I}, [r,s,x,y].Nodup → ∀ {p q a b : ℕ},
    0 < p → 0 < q → 0 < a → 0 < b →
    (p:ℝ) • counts (w r) + (q:ℝ) • counts (w s) =
      (a:ℝ) • counts (w x) + (b:ℝ) • counts (w y) →
    (p+q = a+b → p=q ∧ p=a ∧ p=b) ∧
    (a+b < p+q →
      min p q ∣ p ∧ min p q ∣ q ∧ min p q ∣ a ∧ min p q ∣ b ∧
      min p q = min a (min b (p+q-(a+b))) ∧ max a b < max p q ∧
      Nat.Coprime (max p q / min p q) (a / min p q) ∧
      Nat.Coprime (max p q / min p q) (b / min p q))

structure SectorLaw (w : I → D → ℕ) : Prop where
  expose : ∀ r : I, ∃ f : (D → ℝ) →ₗ[ℝ] ℝ, f (counts (w r)) = 0 ∧
    ∀ i, r ≠ i → 0 < f (counts (w i))
  circuit : SectorCircuit w

structure SectorRow (w : I → D → ℕ) (R X Y Z : I) where
  P : ℕ
  b : ℕ
  c : ℕ
  posP : 0 < P
  posb : 0 < b
  posc : 0 < c
  ble : b ≤ P
  cle : c ≤ P
  sumle : b+c ≤ P+1
  unit : b = 1 ∨ c = 1 ∨ b+c=P
  gcdB : P.Coprime b
  gcdC : P.Coprime c
  eq : (P:ℝ) • counts (w R) + counts (w X) =
    (b:ℝ) • counts (w Y) + (c:ℝ) • counts (w Z)

def Placed (w : I → D → ℕ) (R X Y Z : I) : Prop :=
  Nonempty (SectorRow w R X Y Z) ∨ Nonempty (SectorRow w R Y X Z) ∨
    Nonempty (SectorRow w R Z X Y)

end Graviterra.Frontier
end

module
public import TetraStereo.SmoothFrame

/-!
# Graviterra · Three exact lattice hulls
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
namespace Graviterra.Models
open Replication.Descent
open Replication.Fourteen (P row dot val4 axis ones len length4)
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

/- Four coordinates of widths 2,2,2,3 and their negatives. -/
def base : Fin 8 → P :=
  ![row (-1) (-1) 0 1, row 1 0 1 (-1), row 1 1 (-1) 0, row (-2) 1 0 0,
    row 1 1 0 (-1), row (-1) 0 (-1) 1, row (-1) (-1) 1 0, row 2 (-1) 0 0]
def width : Fin 8 → ℤ := ![2,2,2,3,0,0,0,0]

def extra (k : Fin 3) : Fin 7 → P :=
  ![ones, row (-1) 3 (-1) (-1), row (-6) (-6) (-5) 9, row 3 1 (-2) 0,
    (if k = 0 then row 0 (-7) 12 (-6) else row (-2) 4 1 (-3)),
    (if k = 1 then row 1 (-4) 6 (-3) else if k = 2 then row 0 (-1) 3 (-2) else 0),
    (if k = 2 then row (-2) 0 3 (-2) else 0)]

def rhs (k : Fin 3) : Fin 7 → ℤ :=
  ![30,0,0,0,(if k = 0 then 0 else 1),0,(if k = 2 then 1 else 0)]

def forward (a b c d : ℤ) : P :=
  row (a+b+c) (2*a+2*b+2*c+d) (3*a+3*b+2*c+d) (4*a+3*b+3*c+d)

lemma base_ok : ∀ k i j, dot (base j) (digit k i) ≤ width j := by decide

lemma extra_ok : ∀ k i j, dot (extra k j) (digit k i) ≤ rhs k j := by decide

set_option maxHeartbeats 12000000 in
lemma box : ∀ (k : Fin 3) (a b c : Fin 3) (d : Fin 4),
    (∀ j, dot (extra k j) (forward a.val b.val c.val d.val) ≤ rhs k j) →
    ∃ i : Fin 16, ∀ j, digit k i j = forward a.val b.val c.val d.val j := by decide

lemma classify (k : Fin 3) (x : P) (h : ∀ j, value (base j) x ≤ width j)
    (g : ∀ j, value (extra k j) x ≤ rhs k j) : x ∈ D k := by
  let a := -x 0 - x 1 + x 3
  let b := x 0 + x 2 - x 3
  let c := x 0 + x 1 - x 2
  let d := -2 * x 0 + x 1
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp [val4, dot, base, row, width] at h0 h1 h2 h3 h4 h5 h6 h7
  have bound : 0 ≤ a ∧ a < 3 ∧ 0 ≤ b ∧ b < 3 ∧ 0 ≤ c ∧ c < 3 ∧ 0 ≤ d ∧ d < 4 := by
    dsimp [a,b,c,d]
    omega
  have back : forward a b c d = x := by
    funext j
    fin_cases j <;> simp [forward,row,a,b,c,d] <;> ring
  have za : (a.toNat : ℤ) = a := by omega
  have zb : (b.toNat : ℤ) = b := by omega
  have zc : (c.toNat : ℤ) = c := by omega
  have zd : (d.toNat : ℤ) = d := by omega
  have test := box k ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩ ⟨c.toNat,by omega⟩ ⟨d.toNat,by omega⟩
  rw [za,zb,zc,zd,back] at test
  simp only [val4] at g
  obtain ⟨i,e⟩ := test g
  exact ⟨i,funext e⟩

theorem cut_exact (k : Fin 3) :
    Cuts (D k) (Sum.elim base (extra k)) (Sum.elim width (rhs k)) := by
  intro x
  constructor
  · rintro ⟨i,rfl⟩ (j|j)
    · rw [val4]; exact base_ok k i j
    · rw [val4]; exact extra_ok k i j
  intro h
  exact classify k x (fun j => h (.inl j)) (fun j => h (.inr j))

theorem empty_hull (k : Fin 3) (x : P) : InHull k x ↔ x ∈ D k := by
  constructor
  · intro hx
    apply (cut_exact k x).mpr
    exact fun j => hx _ _ (fun y hy => (cut_exact k y).mp hy j)
  exact fun hx _ _ h => h x hx

#print axioms empty_hull

end Graviterra.Models


module
public import TetraStereo.InfiniteTriple
/-! # Graviterra · Exact formula at every denominator in all depths

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

variable {r q : ℕ}

theorem Triple.price (r : ℕ) (hq : 0 < q) (hl : q ≤ l+1) :
    (Triple.deck r hq).price l (1 + (l+1) + (l+1)*(r*(l+1) ⌈/⌉ q)) := by
  let M := l+1
  let H := r*M ⌈/⌉ q
  have pos : 0 < M := by unfold M;omega
  have cap : r*M ≤ q*H := (ceilDiv_le_iff_le_mul hq).mp le_rfl
  have : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  have cost (x : Col r q → ℕ) : ∑ j, x j =
      x none + (x (some none) + ∑ i, ∑ j, x (some (some (i,j)))) := by
    rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_prod_type]
  intro T
  change Budget gain loss l T ↔ 1 + M + M*H ≤ T
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨h₁,h₂,h₃⟩ := (split x l).mp (fun a => he a (Set.mem_univ _))
    let v := fun i j => x (some (some (i,j)))
    let row := fun i => ∑ j, v i j
    have h₄ : M ≤ 1+l*x (some none) := by unfold M;nlinarith
    have h₅ : r*M ≤ ∑ i, row i := by
      unfold row v;rw [sum_comm]
      simpa using (sum_le_sum (s:=univ) (fun j _ => h₄.trans (h₂ j)))
    obtain ⟨a,_,ha⟩ := exists_max_image univ row univ_nonempty
    have h₆ : H ≤ row a := by
      apply (ceilDiv_le_iff_le_mul hq).mpr
      apply h₅.trans
      simpa using sum_le_sum (s:=univ) (fun i _ => ha i (mem_univ _))
    have h₇ := (Nat.add_le_add h₄ (Nat.mul_le_mul_left M h₆)).trans (h₃ a)
    rw [cost] at hx
    omega
  · intro hT
    obtain ⟨z,hz,hu,_⟩ := slots hq cap
    let S := ∑ i, ∑ j, z i j
    have hs : S = r*M := by unfold S;rw [sum_comm];simp [hz]
    have hb : S ≤ M*H := hs.le.trans (cap.trans (Nat.mul_le_mul_right H hl))
    let x : Col r q → ℕ
      | none => M + M*H - S
      | some none => 1
      | some (some j) => z j.1 j.2
    refine ⟨x,(cost x).le.trans ?_,fun a _ => (split x l).mpr ?_ a⟩
    · change M + M*H - S + (1 + S) ≤ T
      omega
    refine ⟨le_rfl,fun b => ?_,fun i => ?_⟩
    · simpa [x,M,Nat.add_comm] using (hz b).ge
    · have he := Nat.mul_le_mul_left M (hu i)
      change 1+l*1+M*(∑ j, z i j) ≤ M + M*H - S + S
      unfold M at *
      omega

def formula (r q M d : ℕ) :=
  (∑ j ∈ range (d+1), M^j) + M^d*(r*M ⌈/⌉ q)

theorem recurrence (r q M d : ℕ) :
    formula r q M (d+1) = 1 + M*formula r q M d := by
  unfold formula
  rw [sum_range_succ',mul_add,mul_sum]
  simp only [pow_succ']
  ring

theorem spectrum (hr : 0 < r) (hq : 0 < q) (d : ℕ) (hd : d = 0 → q ≤ r) :
    ∃ (D : Deck) (p : List ℕ), p.length = d+2 ∧ D.layers p ∧
      ∀ l, q ≤ l+1 → D.price l (formula r q (l+1) d) := by
  induction d with
  | zero =>
    obtain ⟨D,h,h'⟩ := Tile.two hq (hd rfl)
    exact ⟨D,_,rfl,h,fun l _ => by simpa [formula] using h' l⟩
  | succ d ih =>
    by_cases e : d = 0
    · subst d
      refine ⟨Triple.deck r hq,[q,r,1],rfl,Triple.layers hr hq,fun l h => ?_⟩
      simpa [formula,sum_range_succ] using Triple.price r hq h
    obtain ⟨D,p,hp,he,ht⟩ := ih (fun h => (e h).elim)
    let U := Tile.single 1 zero_lt_one
    refine ⟨U.join D,_,?_,Tile.profile U D he,fun l h => ?_⟩
    · simp [hp]
    rw [recurrence]
    convert Tile.cost U D (ht l h) (Tile.single_cost zero_lt_one _) using 1
    ring

end Graviterra.Capped.Depth

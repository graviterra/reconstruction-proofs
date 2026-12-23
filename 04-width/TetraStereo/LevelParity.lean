module
public import TetraStereo.Extremal
public import Mathlib.Algebra.BigOperators.ModEq

@[expose] public section
/-!
# Graviterra · The upper level in a complete three-dimensional parity system
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Frontier
open Graviterra.Criterion Replication.FiniteBudget Finset
open scoped Classical

namespace Level
abbrev V := Fin 3 → Fin 2
def plane (h : V) := univ.filter fun v : V =>
  (∑ i, (v i).val * ((h i).val : ℤ)) % 2 = 1

set_option maxHeartbeats 2500000 in
lemma planes : ∀ h : V, (plane h).card ≤ 4 ∧
    ∀ j, (∑ v ∈ plane h, (v j).val) % 2 = 0 := by decide

variable {I D : Type} [Fintype D] {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
def bits (e : Fin 3 ≃ D) (x : D → ℕ) : V :=
  fun i => ⟨x (e i) % 2,by omega⟩

def residue (e : Fin 3 ≃ D) (h : D → ℤ) : V :=
  fun i => ⟨(h (e i) % 2).toNat,by omega⟩

lemma on_plane (e : Fin 3 ≃ D) (h : D → ℤ) (x : D → ℕ)
    (height : total (fun j => (h j:ℝ)) x = 1) :
    bits e x ∈ plane (residue e h) := by
  have hh : (∑ j, (x j:ℤ) * h j) = 1 := by
    have lift : ((∑ j, (x j:ℤ) * h j : ℤ) : ℝ) = 1 := by push_cast; exact height
    exact_mod_cast lift
  rw [← Equiv.sum_comp e] at hh
  have rel : (∑ i, ((bits e x i).val : ℤ) * (residue e h i).val) ≡
      (∑ i, (x (e i) : ℤ) * h (e i)) [ZMOD 2] := by
    apply Int.ModEq.sum
    intro i _
    apply Int.ModEq.mul
    · unfold Int.ModEq bits
      dsimp; omega
    unfold Int.ModEq residue
    dsimp; omega
  rw [hh] at rel
  exact mem_filter.mpr ⟨mem_univ _,rel⟩

lemma distinct [Fintype I] (d : Fintype.card D = 3) (n : Fintype.card I = 6)
    (cfg : Config N w q) (e : Fin 3 ≃ D) : Function.Injective (fun i => bits e (w i)) := by
  let p : Option (Option I) → Finset D := fun i =>
    i.elim (oddSet (0:D → ℕ)) (fun j => j.elim (oddSet q) (fun k => oddSet (w k)))
  have sur : Function.Surjective p := by
    intro S
    obtain ⟨x,h,rfl⟩ := cfg.2.2.1 S
    rcases h with rfl|rfl|⟨i,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some none,rfl⟩
    exact ⟨some (some i),rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card p).mpr ⟨sur,by simp [n,d]⟩
  intro i j eq
  have odd : oddSet (w i) = oddSet (w j) := by
    ext a
    obtain ⟨k,rfl⟩ := e.surjective a
    have b : w i (e k) % 2 = w j (e k) % 2 := congrArg Fin.val (congrFun eq k)
    simp [oddSet,b]
  have eq' : p (some (some i)) = p (some (some j)) := odd
  exact Option.some.inj (Option.some.inj (bij.1 eq'))

end Level

theorem upper_four {I D : Type} [Fintype I] [Fintype D]
    (d : Fintype.card D = 3) (n : Fintype.card I = 6)
    {N : ℕ} {w : I → D → ℕ} {q : D → ℕ} (cfg : Config N w q)
    (h : D → ℤ)
    (level : ∀ x ∈ Graviterra.Criterion.D w q,
      total (fun j => (h j:ℝ)) x = 0 ∨ total (fun j => (h j:ℝ)) x = 1)
    (low : ∀ a : Fin 3 → I, Function.Injective a →
      ∃ i, total (fun j => (h j:ℝ)) (w (a i)) ≠ 0) :
    ∃ (a : Fin 4 → I) (b : I), Function.Injective a ∧
      (∀ i, total (fun j => (h j:ℝ)) (w (a i)) = 1) ∧
      total (fun j => (h j:ℝ)) (w b) = 0 ∧
      (∀ j, (∑ i, w (a i) j) % 2 = 0) := by
  let e := (Fintype.equivFinOfCardEq d).symm
  let val := fun i => total (fun j => (h j:ℝ)) (w i)
  let A := univ.filter (fun i => val i = 1)
  let B := univ.filter (fun i => ¬ val i = 1)
  have back (i) (hi : i ∈ B) : val i = 0 :=
    (level (w i) (Or.inr (Or.inr ⟨i,rfl⟩))).resolve_right (mem_filter.mp hi).2
  have small : B.card ≤ 2 := by
    by_contra! big
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3) ≤ Fintype.card B by simp; omega)
    obtain ⟨i,hi⟩ := low (fun j => (a j).val) (Subtype.val_injective.comp a.injective)
    exact hi (back _ (a i).property)
  let S := Level.plane (Level.residue e h)
  let f : A → S := fun i =>
    ⟨Level.bits e (w i.val),Level.on_plane e h _ (mem_filter.mp i.property).2⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact Subtype.ext (Level.distinct d n cfg e (congrArg Subtype.val eq))
  have up : A.card ≤ S.card := by simpa using Fintype.card_le_of_injective f inj
  have lim : S.card ≤ 4 := (Level.planes _).1
  have sum : A.card + B.card = 6 :=
    (card_filter_add_card_filter_not (s := univ) (fun i => val i = 1)).trans (by simp [n])
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  let g : Fin 4 ≃ A := (Fintype.equivFinOfCardEq (by simp; omega : Fintype.card A = 4)).symm
  let a := fun i => (g i).val
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp; omega⟩
  let iso := g.trans (Equiv.ofBijective f bij)
  refine ⟨a,b,Subtype.val_injective.comp g.injective,
    fun i => (mem_filter.mp (g i).property).2,back b hb,?_⟩
  intro j
  obtain ⟨k,rfl⟩ := e.surjective j
  have z : (∑ i, ((iso i).val k).val) = ∑ v ∈ S, (v k).val := by
    rw [Equiv.sum_comp iso (fun v : S => (v.val k).val)]
    exact Finset.sum_attach S (fun v => (v k).val)
  have congr : (∑ i, w (a i) (e k)) ≡ ∑ i, ((iso i).val k).val [MOD 2] := by
    apply Nat.ModEq.sum
    intro i _
    change w (a i) (e k) % 2 = (w (a i) (e k) % 2) % 2
    omega
  change (∑ i, w (a i) (e k)) % 2 = (∑ i, ((iso i).val k).val) % 2 at congr
  rw [congr,z]
  exact (Level.planes _).2 k

end Graviterra.Frontier

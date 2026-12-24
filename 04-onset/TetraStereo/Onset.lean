module
public import TetraStereo.SmoothFrame
public import TetraStereo.Uniform

@[expose] public section

/-!
# Graviterra · The third smooth table and four-probe budgets
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Onset
open Replication.FiniteBudget Replication.Fourteen Replication.Descent Finset
open Graviterra.Uniform (Exits le_J upper)
open scoped Classical

def reorder (x : P) : P := row (x ⟨2,by decide⟩) (x ⟨1,by decide⟩) (x ⟨3,by decide⟩) (x ⟨0,by decide⟩)

def reindex : Fin 16 → Fin 16 := ![⟨6,by decide⟩,
    ⟨8,by decide⟩,
    ⟨7,by decide⟩,
    ⟨11,by decide⟩,
    ⟨9,by decide⟩,
    ⟨13,by decide⟩,
    ⟨12,by decide⟩,
    ⟨2,by decide⟩,
    ⟨4,by decide⟩,
    ⟨5,by decide⟩,
    ⟨1,by decide⟩,
    ⟨0,by decide⟩,
    ⟨3,by decide⟩,
    ⟨10,by decide⟩,
    ⟨14,by decide⟩,
    ⟨15,by decide⟩]

theorem third_table :
    Function.Bijective reindex ∧
    (∀ i, reorder (digits i) = Smooth.digit 2 (reindex i)) ∧
    reorder q = Smooth.q ∧ reorder '' D = Smooth.D 2 := by
  have bij : Function.Bijective reindex :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => (by decide : ∀ a b, reindex a = reindex b → a = b) i j h,rfl⟩
  have eq (i) : reorder (digits i) = Smooth.digit 2 (reindex i) :=
    funext ((by decide : ∀ a b, reorder (digits a) b = Smooth.digit 2 (reindex a) b) i)
  refine ⟨bij,eq,rfl,?_⟩
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨reindex i,(eq i).symm⟩
  rintro ⟨i,rfl⟩
  obtain ⟨j,rfl⟩ := bij.2 i
  exact ⟨digits j,⟨j,rfl⟩,eq j⟩

theorem offset_spectrum (N : ℕ) :
    (∃ a b c : ℕ, N = 29 + 11*a + 7*b + 3*c) ↔
    N = 29 ∨ N = 32 ∨ N = 35 ∨ N = 36 ∨ 38 ≤ N := by
  constructor
  · rintro ⟨a,b,c,rfl⟩
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · omega
      by_cases hc : c = 0 <;> omega
    omega
  rintro (rfl|rfl|rfl|rfl|h)
  · exact ⟨0,0,0,rfl⟩
  · exact ⟨0,0,1,rfl⟩
  · exact ⟨0,0,2,rfl⟩
  · exact ⟨0,1,0,rfl⟩
  by_cases h0 : (N-29)%3 = 0
  · exact ⟨0,0,(N-29)/3,by omega⟩
  by_cases h1 : (N-29)%3 = 1
  · exact ⟨0,1,(N-36)/3,by omega⟩
  exact ⟨1,0,(N-40)/3,by omega⟩

def rowReal (a b c : ℕ) (i : Fin 14) (j : Fin 4) : ℝ := score a b c i j

lemma val_real (a b c : ℕ) (i : Fin 14) (x : Fin 4 → ℕ) :
    total (rowReal a b c i) x = (value (score a b c i) (fun j => x j) : ℝ) := by
  simp only [total,rowReal,value,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_comm]

lemma len_cast (x : Fin 4 → ℕ) : len (fun j => x j) = (cost x : ℤ) := by
  simp [length4,cost,Fin.sum_univ_succ]
  ring

lemma from_signed (x : P) (hx : ∀ i, 0 < x i) :
    ∃ y : Fin 4 → ℕ, (fun j => (y j : ℤ)) = x ∧ (cost y : ℤ) = len x := by
  let y := fun i => (x i).toNat
  have e : (fun j => (y j : ℤ)) = x := funext fun j => Int.toNat_of_nonneg (hx j).le
  exact ⟨y,e,(len_cast y).symm.trans (congrArg len e)⟩

theorem explicit_exit (N a b c : ℕ) (he : N = 29 + 11*a + 7*b + 3*c) :
    Exits N (rowReal a b c) := by
  obtain ⟨wpos,wlen,win,privateWins,none⟩ := fourteen a b c
  have htime : T a b c = (N:ℤ)+1 := by unfold T; omega
  refine ⟨?_,?_,?_⟩
  · intro w
    by_contra! all
    have h := w.property
    let x : P := fun j => w.val j
    have lenx : len x = (cost w.val : ℤ) := len_cast _
    have e : x = move a b c q := (none x (by omega) (by omega)).2.2 (fun i => by
      have l := all i
      rw [val_real] at l
      exact_mod_cast l.le)
    rw [e,wlen] at lenx
    omega
  · intro i
    obtain ⟨hpos,hlo,hhi,own,other⟩ := privateWins i
    obtain ⟨y,hy,ly⟩ := from_signed _ hpos
    refine ⟨⟨y,by omega,by omega⟩,?_,?_⟩
    · change total (rowReal a b c i) y < 0
      rw [val_real,hy]
      exact_mod_cast own
    intro j ne
    change 0 < total (rowReal a b c j) y
    rw [val_real,hy]
    exact_mod_cast other _ ne
  obtain ⟨y,hy,ly⟩ := from_signed _ wpos
  refine ⟨y,by omega,fun i => ?_⟩
  rw [val_real,hy]
  exact_mod_cast win i

/-- No upper cost restriction. Nonnegative adjusted comparisons imply
strict comparisons on the original rows since priorities are positive. -/
theorem shifted_floor (a b c : ℕ) (x : P) (pos : 0 < len x)
    (win : ∀ i, 0 ≤ value (score a b c i) x) : ∀ j, move a b c q j ≤ x j := by
  have h : Strict gain (back a b c x) := by
    intro i
    have hle := win i
    rw [score,value_adjust,shift_eq] at hle
    have pr : 0 < priority i * value ones x :=
      mul_pos (show 0 < priority i by unfold priority; omega) pos
    have pm : 0 ≤ mult a b c := by unfold mult T; omega
    by_contra! bad
    exact (mul_nonpos_of_nonneg_of_nonpos pm bad).not_gt
      (pr.trans_le (sub_nonneg.mp hle))
  have bound := move_mono a b c (coordinate_minimum h)
  rwa [move_back] at bound

theorem upper_four (N : ℕ) : Uniform.H 4 N ≤ 14 := by
  apply csSup_le'
  rintro n ⟨I,D,_,_,g,d,rfl,hp⟩
  by_cases hn : 1 < Fintype.card I
  · let _ := Fintype.one_lt_card_iff_nontrivial.mp hn
    have hm : Minimal (avg (N := N) g) := by
      constructor
      · intro w h
        obtain ⟨i,le⟩ := hp.1 w
        exact le.not_gt ((div_pos_iff_of_pos_right (pos_cost w)).mp (h i))
      intro i
      obtain ⟨w,h⟩ := hp.2 i
      exact ⟨w,fun j ne => div_pos (h j ne) (pos_cost w)⟩
    have b := strict_parity hm
    rw [d] at b
    omega
  omega

theorem four_onset (N : ℕ) (h : N = 29 ∨ N = 32 ∨ N = 35 ∨ N = 36 ∨ 38 ≤ N) :
    Uniform.J 4 N = 14 ∧ Uniform.H 4 N = 14 := by
  obtain ⟨a,b,c,e⟩ := (offset_spectrum N).mpr h
  have lo : 14 ≤ Uniform.J 4 N := by simpa using le_J _ (explicit_exit N a b c e)
  have hi := upper_four N
  have cmp := (upper 4 N).1
  omega

/-- For each budget, compare the two rival counts. At every budget in the
offset family, the bound is an attained maximum in both classes. -/
theorem rival_maxima (N : ℕ) :
    Uniform.J 4 N ≤ Uniform.H 4 N ∧ Uniform.H 4 N ≤ 14 ∧
    ((N = 29 ∨ N = 32 ∨ N = 35 ∨ N = 36 ∨ 38 ≤ N) →
      IsGreatest {n : ℕ | ∃ g : Fin n → Fin 4 → ℝ, Uniform.Premise N g} 14 ∧
      IsGreatest {n : ℕ | ∃ g : Fin n → Fin 4 → ℝ, Exits N g} 14) := by
  refine ⟨(upper 4 N).1, upper_four N, fun h => ?_⟩
  obtain ⟨a, b, c, e⟩ := (offset_spectrum N).mpr h
  have witness := explicit_exit N a b c e
  have bound : ∀ n : ℕ, ∀ g : Fin n → Fin 4 → ℝ, Uniform.Premise N g → n ≤ 14 := by
    intro n g hg
    have hn : n ≤ Uniform.H 4 N := by simpa using Uniform.le_H g hg
    exact hn.trans (upper_four N)
  constructor
  · refine ⟨⟨rowReal a b c, Uniform.basic _ witness⟩, ?_⟩
    rintro n ⟨g, hg⟩
    exact bound n g hg
  · refine ⟨⟨rowReal a b c, witness⟩, ?_⟩
    rintro n ⟨g, hg⟩
    exact bound n g (Uniform.basic g hg)

end Graviterra.Onset
end

module
public import TetraStereo.GameCost
public import TetraStereo.ClosureDoubling

/-! Graviterra · A cyclic terminal table and its exact realization with every rival. -/
@[expose] public noncomputable section
open Finset Graviterra.Absorption Graviterra.Capped
namespace Graviterra.Endpoint

variable {b p q : ℕ} [NeZero b]

def table (b p : ℕ) [NeZero b] : Game (Fin b) (Fin b) where
  loop _ _ := False
  reward i j := if (i+j).val < p then 1 else 0

theorem terminal (i j : Fin b) : ¬(table b p).loop i j := by simp [table]

theorem binary (i j : Fin b) : (table b p).reward i j = 0 ∨ (table b p).reward i j = 1 := by
  simp only [table]
  split <;> simp

theorem wins (h : p ≤ b) (j : Fin b) :
    ∑ i, ((table b p).reward i j : ℝ) = (p:ℝ) := by
  have e : ∑ i : Fin b, bit p (i+j).val = (p:ℝ) :=
    (Equiv.sum_comp (Equiv.addRight j) (fun i => bit p i.val)).trans (bit_sum h)
  simpa only [bit,table,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero] using e

theorem column (h : p+q = b) (t : ℝ) (j : Fin b) :
    ∑ i, (table b p).score t i j = p - t * q := by
  have hb : (b:ℝ) = p + (q:ℝ) := by exact_mod_cast h.symm
  simp only [Game.score,terminal,↓reduceIte,sum_sub_distrib,← mul_sum,
    wins (show p ≤ b by omega),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hb]
  ring

theorem row (h : p+q = b) (t : ℝ) (i : Fin b) :
    ∑ j, (table b p).score t i j = p - t * q := by
  rw [← column h t i]
  exact sum_congr rfl fun j _ => by simp [Game.score,table,add_comm]

theorem cut (h : p+q = b) {t : ℝ} (ht : (p:ℝ) ≤ t * q) : (table b p).cut t := by
  rintro ⟨y,hy⟩
  have pos := sum_pos (s := univ) (fun i _ => hy i) univ_nonempty
  rw [sum_comm] at pos
  simp only [← mul_sum,column h t,← sum_mul,y.prob,one_mul] at pos
  exact (sub_nonpos.mpr ht).not_gt pos

def gain (p : ℕ) (j : Fin b) := {i | (table b p).reward i j = 1}

theorem antichain (h : p ≤ b) (e f : Fin b) (sub : gain p e ⊆ gain p f) :
    gain p f ⊆ gain p e := by
  intro i hi
  by_contra miss
  have mono (a : Fin b) (_ : a ∈ univ) :
      ((table b p).reward a e : ℝ) ≤ (table b p).reward a f := by
    rcases binary (p:=p) a e with ha|ha
    · rcases binary (p:=p) a f with hb|hb <;> simp [ha,hb]
    · have hb : (table b p).reward a f = 1 := sub ha
      simp [ha,hb]
  have he : (table b p).reward i e = 0 := (binary i e).resolve_right miss
  have hf : (table b p).reward i f = 1 := hi
  have bad := sum_lt_sum mono ⟨i,mem_univ _,by simp [he,hf]⟩
  rw [wins h,wins h] at bad
  exact (lt_irrefl _) bad

def Encodes {I : Type} [Fintype I] (C : Set (Option I) → Set (Option I)) (G : Game I I) :=
  Closed C ∧ ∀ t : ℝ, 0 ≤ t → ∀ k, Double.Guarantee C t k ↔
    ∃ z : I → ℕ, (∑ j, z j) ≤ k ∧ G.word t z

theorem realization (h : p ≤ b) : ∃ C, Encodes C (table b p) := by
  let P : Fin b → Set (Fin b) := gain p
  let N : Fin b → Set (Fin b) := fun e => (P e)ᶜ
  have bridge (e f : Fin b) (hd : Disjoint (P e) (N f)) : N f ⊆ N e := by
    have sub : P e ⊆ P f := fun i hi => by_contra fun hn => Set.disjoint_left.mp hd hi hn
    exact fun _ hn he => hn (sub he)
  obtain ⟨C,hc,he⟩ := no_markers P N (fun _ => disjoint_compl_right) (antichain h) bridge
  refine ⟨C,hc,fun t ht k => ?_⟩
  have eq : rowGap P N t = (table b p).score t := by
    funext i j
    rcases binary (p:=p) i j with hu|hu <;>
      simp [rowGap,P,N,gain,Game.score,terminal,hu]
  unfold Double.Guarantee
  rw [← he t ht (fun _ => 1) k,eq]
  simp [Feasible,Game.word]

end Graviterra.Endpoint

module
public import TetraStereo.Gaussian.AbstractCutoff

/-!
# Graviterra · Complete observation catalogues in rank distance
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The ambient objects here are actual additive subgroups. The observed
family is closed under finite joins and intersections and complete for
the rank distance. Its chains have ranked order limits, as required by
the optimization and residual constructions.
-/

@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
open Filter Topology
variable {V : Type} [AddCommGroup V]

def distance (N : Rank V) (X Y : AddSubgroup V) :=
  N.r X + N.r Y - 2 * N.r (X ⊓ Y)

structure Catalogue (N : Rank V) where
  old : AddSubgroup V → Prop
  named : ∀ {P}, old P → N.good P
  top : old ⊤
  zero : old ⊥
  meet : ∀ {P Q}, old P → old Q → old (P ⊓ Q)
  join : ∀ {P Q}, old P → old Q → old (P ⊔ Q)
  complete : ∀ Y : ℕ → AddSubgroup V, (∀ n, old (Y n)) →
    (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, distance N (Y m) (Y n) < ε) →
    ∃ Z, old Z ∧ Tendsto (fun n => distance N (Y n) Z) atTop (𝓝 0)

variable {N : Rank V} {P Q Z : AddSubgroup V} {Y : ℕ → AddSubgroup V}

lemma Rank.variation (a : N.good P) (b : N.good Q) :
    |N.r P - N.r Q| ≤ distance N P Q := by
  have h := N.meet a b
  unfold distance
  exact abs_le.mpr ⟨by linarith only [N.mono h a inf_le_left],
    by linarith only [N.mono h b inf_le_right]⟩

lemma Rank.continuity (h : ∀ n, N.good (Y n)) (z : N.good Z)
    (t : Tendsto (fun n => distance N (Y n) Z) atTop (𝓝 0)) :
    Tendsto (fun n => N.r (Y n)) atTop (𝓝 (N.r Z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [t.eventually (gt_mem_nhds hp)] with n hn
  rw [Real.dist_eq]
  exact (Rank.variation (h n) z).trans_lt hn

lemma Rank.above (p : N.good P) (h : ∀ n, N.good (Y n)) (z : N.good Z)
    (t : Tendsto (fun n => distance N (Y n) Z) atTop (𝓝 0))
    (le : ∀ᶠ n in atTop, P ≤ Y n) : P ≤ Z := by
  have bound : N.r (P ⊔ Z) - N.r Z ≤ 0 := by
    apply ge_of_tendsto t
    filter_upwards [le] with n hn
    have a := h n
    have b := N.mono (N.join p z) (N.join a z) (sup_le_sup hn le_rfl)
    have c := N.mono (N.meet a z) z inf_le_right
    unfold distance
    linarith only [N.modular a z,b,c]
  exact le_sup_left.trans (N.identify z (N.join p z) le_sup_right (sub_nonpos.mp bound)).ge

lemma Rank.below (p : N.good P) (h : ∀ n, N.good (Y n)) (z : N.good Z)
    (t : Tendsto (fun n => distance N (Y n) Z) atTop (𝓝 0))
    (le : ∀ᶠ n in atTop, Y n ≤ P) : Z ≤ P := by
  have bound : N.r Z - N.r (P ⊓ Z) ≤ 0 := by
    apply ge_of_tendsto t
    filter_upwards [le] with n hn
    have a := h n
    have b := N.mono (N.meet a z) (N.meet p z) (inf_le_inf hn le_rfl)
    have c := N.mono (N.meet a z) a inf_le_left
    unfold distance
    linarith only [b,c]
  exact (N.identify (N.meet p z) z inf_le_right (sub_nonpos.mp bound)).ge.trans inf_le_left

namespace Catalogue
variable (D : Catalogue N)

lemma chains {r : ℝ} (h : ∀ n, D.old (Y n))
    (cmp : ∀ i j, Y i ≤ Y j ∨ Y j ≤ Y i)
    (t : Tendsto (fun n => N.r (Y n)) atTop (𝓝 r)) :
    ∃ Z, D.old Z ∧ Tendsto (fun n => distance N (Y n) Z) atTop (𝓝 0) := by
  apply D.complete Y h
  intro ε hp
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp t (ε/2) (half_pos hp))
  refine ⟨k,fun m hm n hn => ?_⟩
  have a := hk m hm
  have b := hk n hn
  rw [Real.dist_eq,abs_lt] at a b
  unfold distance
  rcases cmp m n with l|l
  · rw [inf_eq_left.mpr l]
    linarith
  rw [inf_eq_right.mpr l]
  linarith

lemma limit (h : ∀ n, D.old (Y n)) (inc : Monotone Y) :
    ∃ Z, D.old Z ∧ Limit N Y Z ∧ Tendsto (fun n => N.r (Y n)) atTop (𝓝 (N.r Z)) := by
  have a (n) := D.named (h n)
  have m : Monotone (fun n => N.r (Y n)) :=
    fun i j u => N.mono (a i) (a j) (inc u)
  have bd : BddAbove (Set.range fun n => N.r (Y n)) :=
    ⟨N.r ⊤,by rintro _ ⟨n,rfl⟩; exact N.mono (a n) (D.named D.top) le_top⟩
  obtain ⟨Z,z,t⟩ := D.chains h
    (fun i j => (le_total i j).imp (fun u => inc u) (fun u => inc u)) (tendsto_atTop_ciSup m bd)
  have g := D.named z
  have c := Rank.continuity a g t
  refine ⟨Z,z,⟨a,g,?_,?_⟩,c⟩
  · exact fun n => Rank.above (a n) a g t ((eventually_ge_atTop n).mono fun _ l => inc l)
  exact fun _ b => le_of_tendsto c (Eventually.of_forall b)

lemma descending (h : ∀ n, D.old (Y n)) (dec : Antitone Y) :
    ∃ Z, D.old Z ∧ (∀ n, Z ≤ Y n) ∧
      (∀ P, D.old P → (∀ n, P ≤ Y n) → P ≤ Z) ∧
      Tendsto (fun n => N.r (Y n)) atTop (𝓝 (N.r Z)) := by
  have a (n) := D.named (h n)
  have m : Antitone (fun n => N.r (Y n)) :=
    fun i j u => N.mono (a j) (a i) (dec u)
  have bd : BddBelow (Set.range fun n => N.r (Y n)) :=
    ⟨N.r ⊥,by rintro _ ⟨n,rfl⟩; exact N.mono N.base (a n) bot_le⟩
  obtain ⟨Z,z,t⟩ := D.chains h
    (fun i j => (le_total j i).imp (fun u => dec u) (fun u => dec u)) (tendsto_atTop_ciInf m bd)
  have g := D.named z
  exact ⟨Z,z,(fun n => Rank.below (a n) a g t ((eventually_ge_atTop n).mono fun _ l => dec l)),
    (fun _ p b => Rank.above (D.named p) a g t (Eventually.of_forall b)),Rank.continuity a g t⟩

#print axioms limit
#print axioms descending
end Catalogue
end Graviterra.General.Reach
end

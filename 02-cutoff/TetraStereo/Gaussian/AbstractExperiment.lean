module
public import TetraStereo.Gaussian.AbstractResidual
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Graviterra · Operational prediction on ranked experiments

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The comparison mark avoids every nonzero agreement modulo the reachable
space. All rates are defined by the actual quotient success fractions.
-/

@[expose] public section
noncomputable section
namespace Graviterra.General.Reach

structure Experiment where
  E : Type
  V : Type
  [ge : AddCommGroup E]
  [gv : AddCommGroup V]
  M : Rank E
  N : Rank V
  P : AddSubgroup E
  B : E →+ V
  A : E →+ V
  Z : AddSubgroup V
  p : M.good P
  b : Linear M N B
  a : Linear M N A
  l : Limit N (chain P B A) Z
  T : V →+ V
  U : V →+ V
  linear : ∀ f, f = T ∨ f = U → Linear M N (A - f.comp B)
  preserves : ∀ f, f = T ∨ f = U → ∀ n, ∀ v ∈ chain P B A n, f v ∈ chain P B A n
  keep : ∀ f, f = T ∨ f = U → ∀ v ∈ Z, f v ∈ Z
  avoids : ∀ x, test P B A Z x (U x) → x ∈ Z

attribute [instance] Experiment.ge Experiment.gv
namespace Experiment

variable (d : Experiment)

def input := d.N.r (d.P.map d.B)
def budget := d.N.r (d.P.map d.B ⊔ d.Z) - d.N.r d.Z
def wins := excess d.N d.P d.B d.A d.Z d.T
def score (f : d.V →+ d.V) := d.M.r (success d.P d.B d.A f)
def verticalRank := d.M.r (d.P ⊓ d.B.ker)
def reachable := d.M.r (part d.P d.B d.Z)

lemma compare (f : d.V →+ d.V) (h : f = d.T ∨ f = d.U) :
    (∀ x, test d.P d.B d.A d.Z x (f x) ↔ x ∈ (success d.P d.B d.A f).map d.B ⊔ d.Z) ∧
    d.score f = d.reachable - d.N.r d.Z + excess d.N d.P d.B d.A d.Z f :=
  (d.l.quotient d.p d.b d.a).2.2.2 f (d.linear f h) (d.preserves f h) (d.keep f h)

lemma avoided : d.score d.U = d.reachable - d.N.r d.Z := by
  obtain ⟨t,e⟩ := d.compare d.U (.inr rfl)
  have h : (success d.P d.B d.A d.U).map d.B ⊔ d.Z = d.Z :=
    le_antisymm (fun x hx => d.avoids x ((t x).mpr hx)) le_sup_right
  rw [e,excess,h,sub_self,add_zero]

lemma increment : d.score d.T = d.score d.U + d.wins := by
  rw [d.avoided]
  exact (d.compare d.T (.inl rfl)).2

lemma cost : d.budget = d.M.r d.P - d.reachable :=
  d.b.restricted d.p d.l.good

lemma free : d.score d.U ≤ d.verticalRank := by
  have h := d.N.mono (d.b.image d.p) (d.N.join (d.b.image d.p) d.l.good) le_sup_left
  have e := d.cost
  unfold budget at e
  rw [d.avoided]
  unfold verticalRank
  linarith only [e,h,d.b.nullity d.p]

lemma bounded : 0 ≤ d.wins ∧ d.wins ≤ d.budget ∧ d.budget ≤ d.input := by
  have k : d.M.good (success d.P d.B d.A d.T) :=
    d.M.meet d.p (d.linear d.T (.inl rfl)).kernel
  have g := d.N.join (d.b.image k) d.l.good
  exact ⟨sub_nonneg.mpr (d.N.mono d.l.good g le_sup_right),
    sub_le_sub (d.N.mono g (d.N.join (d.b.image d.p) d.l.good)
      (sup_le_sup (AddSubgroup.map_mono inf_le_left) le_rfl)) le_rfl,
    domain_budget d.p d.b d.l.good⟩

lemma positive : 0 ≤ d.budget := d.bounded.1.trans d.bounded.2.1

end Experiment

variable {I : Type*} (F : I → Experiment)

def feasible := {a : ℝ | 0 ≤ a ∧ ∀ i, (F i).wins ≤ a * (F i).budget}
def rate := sInf (feasible F)

lemma unit_feasible : 1 ∈ feasible F :=
  ⟨zero_le_one,fun i => by rw [one_mul]; exact (F i).bounded.2.1⟩

lemma optimal : IsLeast (feasible F) (rate F) := by
  have b : BddBelow (feasible F) := ⟨0,fun _ h => h.1⟩
  have n := Set.nonempty_of_mem (unit_feasible F)
  have h : 0 ≤ rate F := le_csInf n fun _ e => e.1
  refine ⟨⟨h,?_⟩,fun _ e => csInf_le b e⟩
  intro i
  rcases (F i).positive.eq_or_lt with e|e
  · simpa only [← e,mul_zero] using (F i).bounded.2.1
  apply (div_le_iff₀ e).mp
  exact le_csInf n fun _ t => (div_le_iff₀ e).mpr (t.2 i)

lemma dual (q : ℝ) (hq : 0 < q) :
    q * rate F ≤ 1 ↔ ∀ i, q * (F i).wins ≤ (F i).budget := by
  constructor
  · intro h i
    have k := mul_le_mul_of_nonneg_left ((optimal F).1.2 i) hq.le
    rw [← mul_assoc] at k
    exact k.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h (F i).positive)
  intro h
  rw [mul_comm,← le_div_iff₀ hq]
  apply (optimal F).2
  refine ⟨div_nonneg zero_le_one hq.le,fun i => ?_⟩
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hq,mul_comm]
  exact h i

#print axioms dual
end Graviterra.General.Reach
end

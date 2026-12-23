module
public import TetraStereo.Gaussian.AbstractMetric
public import Mathlib.Topology.Order.IsLUB

/-!
# Graviterra · Completeness from finite observations and closedness
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A minimal-rank common upper bound is the join of the entire family.
The rank distance of two near minimizers is controlled by the sum of
their errors. The ambient arithmetic collection need not be complete.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
open Filter Topology

variable {V : Type} [AddCommGroup V] {N : Rank V}

namespace Catalogue
variable (D : Catalogue N)

abbrev Item := {P // D.old P}

theorem lub (S : Set D.Item) : ∃ Z, IsLUB S Z := by
  let u (P : AddSubgroup V) := D.old P ∧ ∀ p ∈ S, p.val ≤ P
  let R := N.r '' {P | u P}
  have ne : R.Nonempty := ⟨_,⊤,⟨D.top,fun _ _ => le_top⟩,rfl⟩
  have bd : BddBelow R := by
    refine ⟨N.r ⊥,?_⟩
    rintro _ ⟨P,p,rfl⟩
    exact N.mono N.base (D.named p.1) bot_le
  obtain ⟨t,_,ht,h⟩ := exists_seq_tendsto_sInf ne bd
  choose Y y e using h
  have a (n) : D.old (Y n) := (y n).1
  have b (n) (p) (hp : p ∈ S) : p.val ≤ Y n := (y n).2 p hp
  have bound {P Q} (p : u P) (q : u Q) : sInf R ≤ N.r (P ⊓ Q) :=
    csInf_le bd ⟨P ⊓ Q,⟨D.meet p.1 q.1,fun i hi => le_inf (p.2 i hi) (q.2 i hi)⟩,rfl⟩
  have cau : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, distance N (Y m) (Y n) < ε := by
    intro ε hp
    obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
      (show sInf R < sInf R + ε/2 from lt_add_of_pos_right _ (half_pos hp))))
    refine ⟨k,fun m hm n hn => ?_⟩
    unfold distance
    rw [e m,e n]
    linarith only [hk m hm,hk n hn,bound (y m) (y n)]
  obtain ⟨Z,z,conv⟩ := D.complete Y a cau
  have g := D.named z
  have f (n) := D.named (a n)
  have l (p) (hp : p ∈ S) := Rank.above (D.named p.property) f g conv
    (Eventually.of_forall fun n => b n p hp)
  have m := Rank.continuity f g conv
  have r : N.r Z = sInf R := tendsto_nhds_unique m (by simpa only [funext e] using ht)
  refine ⟨⟨Z,z⟩,l,?_⟩
  intro P p
  have q : N.r Z ≤ N.r (Z ⊓ P.val) := r.le.trans (bound ⟨z,l⟩ ⟨P.property,p⟩)
  exact (N.identify (N.meet g (D.named P.property)) g inf_le_left q).ge.trans inf_le_right

instance lattice : CompleteLattice D.Item :=
  letI : SupSet D.Item := ⟨fun S => (D.lub S).choose⟩
  completeLatticeOfSup D.Item fun S => (D.lub S).choose_spec


theorem continuity : Primary.Minimum.ContinuousOrder (fun p : D.Item => N.r p.val) := by
  constructor
  · intro u hu
    obtain ⟨Z,z,l,t⟩ := D.limit (Y := fun n => (u n).val) (fun n => (u n).property)
      (fun _ _ h => hu h)
    have e : ⨆ n, u n = (⟨Z,z⟩ : D.Item) := le_antisymm
      (iSup_le fun n => l.upper n) (l.dense (D.named (iSup u).property) (fun n => le_iSup u n))
    rw [e]
    exact t
  intro u hu
  obtain ⟨Z,z,l,k,t⟩ := D.descending (Y := fun n => (u n).val) (fun n => (u n).property)
    (fun _ _ h => hu h)
  have e : ⨅ n, u n = (⟨Z,z⟩ : D.Item) := le_antisymm
    (k _ (iInf u).property (fun n => iInf_le u n)) (le_iInf fun n => l n)
  rw [e]
  exact t

theorem bottom : (⊥ : D.Item).val = ⊥ :=
  le_bot_iff.mp (show (⊥ : D.Item) ≤ ⟨⊥,D.zero⟩ from bot_le)

theorem inter (p q : D.Item) : (p ⊓ q).val = p.val ⊓ q.val :=
  le_antisymm (le_inf (show p ⊓ q ≤ p from inf_le_left) (show p ⊓ q ≤ q from inf_le_right))
    (show (⟨_,D.meet p.property q.property⟩ : D.Item) ≤ p ⊓ q from le_inf
      (show p.val ⊓ q.val ≤ p.val from inf_le_left) (show p.val ⊓ q.val ≤ q.val from inf_le_right))

theorem sum (p q : D.Item) : (p ⊔ q).val = p.val ⊔ q.val :=
  le_antisymm (show p ⊔ q ≤ (⟨_,D.join p.property q.property⟩ : D.Item) from sup_le
    (show p.val ≤ p.val ⊔ q.val from le_sup_left) (show q.val ≤ p.val ⊔ q.val from le_sup_right))
    (sup_le (show p ≤ p ⊔ q from le_sup_left) (show q ≤ p ⊔ q from le_sup_right))

end Catalogue
end Graviterra.General.Reach
end

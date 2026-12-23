module
public import TetraStereo.Gaussian.AbstractComplete

/-!
# Graviterra · The canonical optimization layer and the reachable relation
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {E V : Type} [AddCommGroup E] [AddCommGroup V] {M : Rank E} {N : Rank V}

abbrev Rank.Space (N : Rank V) := {P // N.good P}
instance (N : Rank V) : Lattice N.Space where
  sup p q := ⟨_, N.join p.property q.property⟩
  inf p q := ⟨_, N.meet p.property q.property⟩
  le_sup_left p q := show p.val ≤ p.val ⊔ q.val from le_sup_left
  le_sup_right p q := show q.val ≤ p.val ⊔ q.val from le_sup_right
  sup_le p q r h k := show p.val ⊔ q.val ≤ r.val from sup_le h k
  inf_le_left p q := show p.val ⊓ q.val ≤ p.val from inf_le_left
  inf_le_right p q := show p.val ⊓ q.val ≤ q.val from inf_le_right
  le_inf p q r h k := show p.val ≤ q.val ⊓ r.val from le_inf h k

instance (N : Rank V) : OrderBot N.Space where
  bot := ⟨_,N.base⟩
  bot_le p := show (⊥ : AddSubgroup V) ≤ p.val from bot_le

def Rank.view (N : Rank V) : N.Space ↪o Set V where
  toFun p := p.val
  inj' := fun _ _ h => Subtype.ext (SetLike.coe_injective h)
  map_rel_iff' := Iff.rfl

def Catalogue.layer (D : Catalogue N) (T K : AddSubgroup V) (t : N.good T) (k : N.good K)
    (bound : N.r T ≤ 1) (disjoint : T ⊓ K = ⊥) : Layer where
  A := N.Space
  X := D.Item
  e := { toFun := fun p => ⟨_,D.named p.property⟩
         inj' := fun _ _ h => Subtype.ext (congrArg (fun p : N.Space => p.val) h)
         map_rel_iff' := Iff.rfl }
  zero_eq := Subtype.ext D.bottom
  cap p q := Subtype.ext (D.inter p q)
  join p q := Subtype.ext (D.sum p q)
  r p := N.r p.val
  strict := fun p q h => N.strict p.property q.property h
  base := N.zero
  valuation p q := N.modular p.property q.property
  chain := D.continuity
  T := ⟨T,t⟩
  K := ⟨K,k⟩
  bound := bound
  disjoint := Subtype.ext disjoint

structure Map (C : Catalogue M) (D : Catalogue N) (f : E →+ V) : Prop extends Linear M N f where
  project : ∀ {P}, C.old P → D.old (P.map f)
  pull : ∀ {Q}, D.old Q → C.old (Q.comap f)

variable {C : Catalogue M} {D : Catalogue N} {B A : E →+ V} {P : AddSubgroup E}

lemma stages (p : C.old P) (b : Map C D B) (a : Map C D A) :
    ∀ n, D.old (chain P B A n) := by
  intro n
  induction n with
  | zero => exact D.zero
  | succ n h => exact a.project (C.meet p (b.pull h))

theorem reached (p : C.old P) (b : Map C D B) (a : Map C D A) :
    ∃ Z, D.old Z ∧ Limit N (chain P B A) Z ∧ (part P B Z).map A = Z := by
  obtain ⟨Z,z,l,_⟩ := D.limit (stages p b a) (chain_mono P B A)
  exact ⟨Z,z,l,l.invariant (C.named p) b.toLinear a.toLinear⟩

end Graviterra.General.Reach
end

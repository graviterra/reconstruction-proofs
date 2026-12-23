module
public import TetraStereo.ContactPrice
public import TetraStereo.Connect
@[expose] public section
/-! Graviterra · A formulation using only canonical representatives,
weight bounds on the anchors, primitivity and contact conditions. -/
namespace Graviterra.Join

def Weighted :=
  ∀ p, 2 ≤ p → p ≤ 6 → ∀ a : Residues.V, (p,a) ∈ Residues.reps →
  ∀ k < p, ∀ q, Residues.Above p q →
  Residues.residue p q 1 = Residues.residue p a k → Residues.Ordered a q →
  Sieve.Eligible p (cv a) (cv q) → Sieve.Primitive p (cv a) (cv q) →
  ∀ f, ¬ Simple.Contacts p
    (finalV (Sieve.swap (cv a) (cv a))) (finalV (Sieve.swap (cv a) (cv q))) f

theorem of_excluded (h : Excluded) : Weighted := by
  intro p lo hi a ha k hk q hq hr ord prices prim f contacts
  have axis : (cv a).a = 1 ∨ (cv a).b = 1 := by
    have m := List.all_eq_true.mp Residues.catalogue.2.2.2.2.1 _ ha
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at m
    exact m.2
  have cap := Sieve.total_bound (p:=p) (a:=cv a) (q:=cv q) hq prices
  have poss := Sieve.possible_of_contacts (p:=p) (a:=cv a) (q:=cv q) axis hq prices prim contacts
  exact h p lo hi a ha k hk q hq cap hr ord poss f contacts

end Graviterra.Join

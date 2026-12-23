module
public import TetraStereo.Bridge
public import TetraStereo.Layers
public import TetraStereo.Sieve
@[expose] public section
/-! Graviterra · Joining the three finite reductions in simple edge coordinates. -/
namespace Graviterra.Join
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def cv (v : Residues.V) : Sieve.V := ⟨v.a,v.b,v.c,v.d⟩
def cr (r : Residues.Root) : Sieve.Root := ⟨r.p,cv r.a,cv r.u,r.n⟩
def finalV (v : Sieve.V) : Simple.V := ⟨v.a,v.b,v.c,v.d⟩

theorem same_roots : Residues.roots.map cr = Sieve.roots := by rfl

theorem in_layer {r : Residues.Root} {i : ℕ} {q : Residues.V}
    (hq : q ∈ Residues.layer r i) : cv q ∈ Sieve.layer (cr r) i := by
  unfold Residues.layer at hq
  obtain ⟨b,hb,v⟩ := List.mem_flatMap.mp hq
  obtain ⟨c,hc,v⟩ := List.mem_flatMap.mp v
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp v
  exact List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩⟩

def Bounded (x : Sieve.V) := x.a < 1000 ∧ x.b < 1000 ∧ x.c < 1000 ∧ x.d < 1000

theorem sb {a x : Sieve.V} (h : Bounded x) : Bounded (Sieve.swap a x) := by
  unfold Sieve.swap
  split
  · exact ⟨h.2.1,h.1,h.2.2⟩
  · exact h

theorem unpacked (a q : Sieve.V) (p : ℕ) (ha : Bounded a) (hq : Bounded q) :
    let l := p * 1000000000000000000000000 + 1000000000000 * Sieve.encode a + Sieve.encode q
    l/1000000000000000000000000 = p ∧ Simple.atIndex (l/1000000000000) = finalV a ∧
    Simple.atIndex l = finalV q := by
  unfold Simple.atIndex finalV Sieve.encode
  simp only [Simple.V.mk.injEq]
  unfold Bounded at ha hq
  omega

def Conditions (p : ℕ) (a q : Residues.V) :=
  Sieve.Possible ⟨p,cv a,cv q,0⟩ (cv q)

def Excluded :=
  ∀ p, 2 ≤ p → p ≤ 6 → ∀ a : Residues.V, (p,a) ∈ Residues.reps →
  ∀ k < p, ∀ q, Residues.Above p q → Residues.wt q ≤ 30*p →
  Residues.residue p q 1 = Residues.residue p a k → Residues.Ordered a q →
  Conditions p a q → ∀ f, ¬ Simple.Contacts p
    (finalV (Sieve.swap (cv a) (cv a))) (finalV (Sieve.swap (cv a) (cv q))) f

theorem of_reduction (h : ∀ s ∈ Sieve.roots, Sieve.Reduced s) : Excluded := by
  intro p lo hi a ha k hk q hq cap hr ord ok
  obtain ⟨s,hs,rfl,i,ib,mem⟩ := Residues.canonical_layers p a ha (by omega) k hk q hq cap hr ord
  have member := List.mem_map_of_mem (f:=cr) hs
  rw [same_roots] at member
  have m := h _ member i ib _ (in_layer mem) ok
  have b : ∀ x ∈ Residues.reps, Bounded (cv x.2) := by
    unfold Bounded
    decide +kernel
  have qok : Bounded (cv q) := by
    unfold Residues.wt at cap
    simp only [Bounded,cv]
    omega
  have res := Simple.contacts_exclusion _ m
  obtain ⟨e1,e2,e3⟩ := unpacked _ _ p (sb (a:=cv a) (b _ ha)) (sb (a:=cv a) qok)
  simp only [Sieve.label,cr,Residues.make] at res
  rw [e1,e2,e3] at res
  exact res

end Graviterra.Join


module
public import TetraStereo.Bridge
public import TetraStereo.PriceCell
@[expose] public section
/-! Graviterra · Recover anchor descent from the ordinary contact hypotheses. -/
namespace Graviterra.Sieve
set_option maxHeartbeats 900000

def pivot (a v : V) : Simple.V :=
  let x := swap a v
  ⟨x.a,x.b,x.c,x.d⟩

private theorem unused (p : ℕ) (a q : Simple.V) : ∃ k, Simple.free p a q k := by
  let labels := (Simple.seeds p a q).map Prod.fst
  have length : labels.length = 6 := by simp [labels,Simple.seeds]
  by_contra deny
  have sub : List.range 16 ⊆ labels := by
    intro k hk
    by_contra absent
    apply deny
    refine ⟨k,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (List.mem_range.mp hk),
      List.all_eq_true.mpr ?_⟩⟩
    intro s hs
    have neq : s.1 ≠ k := fun e => absent (List.mem_map.mpr ⟨s,hs,e⟩)
    simp [neq]
  have impossible := List.Nodup.length_le_of_subset List.nodup_range sub
  rw [length,List.length_range] at impossible
  omega

private theorem mods (p x b k a : ℕ) (u : b%p = k%p) (v : x%p = k*a%p) :
    x%p = a*b%p := by
  rw [v,Nat.mul_mod,Nat.mul_mod a b,u,Nat.mul_comm (k%p)]

theorem lattice_on {p : ℕ} {a y : V} (ha : a.a = 1 ∨ a.b = 1) (h : lattice p a y) :
    Simple.on p (pivot a a) (pivot a y) := by
  obtain ⟨k,A,B,C,D⟩ := h
  by_cases first : a.a = 1
  · rw [first,Nat.mul_one] at A
    simp only [Simple.on,pivot,swap,beq_iff_eq,first,ite_true,Bool.and_eq_true]
    exact ⟨⟨mods _ _ _ _ _ A B,mods _ _ _ _ _ A C⟩,mods _ _ _ _ _ A D⟩
  · have second := ha.resolve_left first
    rw [second,Nat.mul_one] at B
    simp only [Simple.on,pivot,swap,beq_iff_eq,first,Bool.and_eq_true]
    exact ⟨⟨mods _ _ _ _ _ B A,mods _ _ _ _ _ B C⟩,mods _ _ _ _ _ B D⟩

theorem anchor_descent {p : ℕ} {a q : V} {f : ℕ → Simple.V}
    (ha : a.a = 1 ∨ a.b = 1)
    (h : Simple.Contacts p (pivot a a) (pivot a q) f) : Dominates p a q := by
  obtain ⟨k,hk⟩ := unused p (pivot a a) (pivot a q)
  intro y lat d hd s many eq
  have spread' : Simple.Spread (pivot a s) := by
    unfold spread wt at many
    by_cases e : a.a = 1
    · simp [Simple.Spread,Simple.wt,pivot,swap,e]; omega
    · simp [Simple.Spread,Simple.wt,pivot,swap,e]; omega
  have span : Simple.Span p (pivot a q) (Simple.diff (pivot a q) (f k))
      (pivot a y) 0 d (pivot a s) := by
    simp only [plus,times,V.mk.injEq,wt] at eq
    simp only [Simple.Span,Simple.add,Simple.mul,Nat.zero_mul,Nat.zero_add,Simple.V.mk.injEq,
      pivot,swap,Simple.wt]
    split
    · simp only [Nat.add_comm s.b s.a]
      exact ⟨eq.2.1,eq.1,eq.2.2.1,eq.2.2.2⟩
    · exact eq
  have b := (h.descent _ hk _ (lattice_on ha lat) 0 d hd _ span (Or.inl spread')).1
  unfold under
  by_cases e : a.a = 1
  · simp [Simple.below,pivot,swap,e] at b; omega
  · simp [Simple.below,pivot,swap,e] at b; omega

theorem possible_of_contacts {p : ℕ} {a q : V} {f : ℕ → Simple.V}
    (ha : a.a = 1 ∨ a.b = 1) (hq : above p q)
    (prices : Eligible p a q) (prim : Primitive p a q)
    (h : Simple.Contacts p (pivot a a) (pivot a q) f) :
    Possible ⟨p,a,q,0⟩ q :=
  possible h.index hq prices prim (anchor_descent ha h)

end Graviterra.Sieve

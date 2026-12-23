module
public import TetraStereo.Classes
@[expose] public section
/-! Graviterra · The exact input layers of the four-coordinate sieve. -/
namespace Graviterra.Residues
set_option maxHeartbeats 1500000

def steps (x y t n : ℕ) :=
  let lo := if x == y then t else 0
  List.range' lo (n+1-lo)

def layer (s : Root) (i : ℕ) :=
  (steps s.a.a s.a.b i (s.n-i)).flatMap fun j =>
  (steps s.a.b s.a.c j (s.n-i-j)).flatMap fun k =>
  (steps s.a.c s.a.d k (s.n-i-j-k)).map fun l =>
    V.mk (s.u.a+i*s.p) (s.u.b+j*s.p) (s.u.c+k*s.p) (s.u.d+l*s.p)

def Ordered (a q : V) :=
  (a.a = a.b → q.a ≤ q.b) ∧ (a.b = a.c → q.b ≤ q.c) ∧ (a.c = a.d → q.c ≤ q.d)

private theorem step {x y t n i : ℕ} (hi : i ≤ n) (ord : x = y → t ≤ i) :
    i ∈ steps x y t n := by
  unfold steps
  simp only [List.mem_range'_1]
  split
  · rename_i h
    have := ord (eq_of_beq h)
    omega
  · omega

theorem canonical_layers (p : ℕ) (a : V) (ha : (p,a) ∈ reps) (hp : 0 < p)
    (k : ℕ) (hk : k < p) (q : V) (hq : Above p q) (cap : wt q ≤ 30*p)
    (hr : residue p q 1 = residue p a k) (ord : Ordered a q) :
    ∃ r ∈ roots, r = make p a k ∧ ∃ i ≤ r.n, q ∈ layer r i := by
  obtain ⟨r,h,rfl,t,st,lt⟩ := all_shifts p a ha hp k hk q hq cap hr
  rw [← st] at ord ⊢
  unfold wt at lt
  refine ⟨_,h,rfl,t.a,by omega,?_⟩
  obtain ⟨ab,bc,cd⟩ := ord
  unfold layer
  refine List.mem_flatMap.mpr ⟨t.b,step (by omega) ?_,List.mem_flatMap.mpr
    ⟨t.c,step (by omega) ?_,List.mem_map.mpr ⟨t.d,step (by omega) ?_,rfl⟩⟩⟩
  · intro e
    change a.a = a.b at e
    have s := ab e
    simp only [Shift,make,residue,e,Nat.add_le_add_iff_left] at s
    exact Nat.le_of_mul_le_mul_right s hp
  · intro e
    change a.b = a.c at e
    have s := bc e
    simp only [Shift,make,residue,e,Nat.add_le_add_iff_left] at s
    exact Nat.le_of_mul_le_mul_right s hp
  · intro e
    change a.c = a.d at e
    have s := cd e
    simp only [Shift,make,residue,e,Nat.add_le_add_iff_left] at s
    exact Nat.le_of_mul_le_mul_right s hp
end Graviterra.Residues

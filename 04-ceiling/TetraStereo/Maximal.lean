module
public import TetraStereo.Expose
public import TetraStereo.Transport
public import TetraStereo.Parity
public import TetraStereo.Dyadic
public import TetraStereo.SeedFour

@[expose] public section
/-!
# Graviterra · Constructing maximal premises for every sufficiently late budget
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ceiling
open Finset
open Graviterra.Extension
set_option maxHeartbeats 900000

theorem five_seed (n k : ℕ) (T : ℤ) (dim : 5 ≤ n) (pos : 0 < T)
    (off : ∃ a b c : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (k:ℤ) ≤ c ∧
      9*(n:ℤ) + 12 + 11*a + 7*b + 3*c = T) :
    Layer T n (2^n-2) 1 k := by
  let J := Fin (n - 5)
  have e : 5 + Fintype.card J = n := by simp only [J,Fintype.card_fin]; omega
  have o : ∃ a b c : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (k:ℤ) ≤ c ∧
      9*(↑(5+Fintype.card J : ℕ):ℤ) + 12 + 11*a + 7*b + 3*c = T := by rwa [e]
  have h := seed_offsets (J:=J) T k pos o card_contacts
    (signed population pairs (lattice_empty population) (exposed_rays population))
  rwa [e] at h

theorem one_seed (n k : ℕ) (T : ℤ) (dim : 4 ≤ n) (time : 9*((n:ℤ)+k)+21 ≤ T) :
    Layer T n (2^n-2) 1 k := by
  by_cases h : n = 4
  · subst n; exact seed_four T k (by omega)
  exact five_seed n k T (by omega) (by omega) (Transport.offsets time)

theorem maximal_offsets (n a b c : ℕ) (dim : 5 ≤ n) :
    Realized (9*(n:ℤ) + 12 + 11*a + 7*b + 3*c) n (2^n-2) 1 := by
  apply realize (k:=0) (by omega) (by decide)
  exact five_seed n 0 _ dim (by omega) ⟨a,b,c,by omega⟩

theorem eventual (n : ℕ) (T : ℤ) (dim : 4 ≤ n) (time : 9*(n:ℤ)+21 ≤ T) :
    Realized T n (2^n-2) 1 := by
  exact realize (by omega) (by decide) (one_seed n 0 T dim (by omega))

#print axioms maximal_offsets
#print axioms eventual

end Graviterra.Ceiling

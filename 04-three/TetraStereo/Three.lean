module
public import TetraStereo.Arrange
public import TetraStereo.Circuit
public import TetraStereo.EmptyContacts
public import TetraStereo.Sectors
public import TetraStereo.Band

@[expose] public section
/-!
# Graviterra · The exact three-probe maximum without a width hypothesis
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Frontier
open Finset Replication.FiniteBudget Graviterra.Criterion
open scoped Classical
variable {I D : Type} [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
set_option maxHeartbeats 1600000


open Graviterra.Uniform

theorem contact_law [Fintype I] (cfg : Config N w q) : SectorLaw w := by
  obtain ⟨g,z,cross,_⟩ := cfg.2.2.2.2
  have inj : Function.Injective w := by
    intro i j eq
    by_contra ne
    have p := cross i j ne
    rw [← eq,z] at p
    exact p.false
  have nz (i) : w i ≠ 0 := by
    intro e
    have := (cfg.1 i).1
    simp [e,cost] at this
  exact ⟨fun r => ⟨evalF (g r),z r, cross r⟩,
    sector_circuit (fun z h => contact_empty cfg z h) inj nz⟩

theorem no_six [Fintype I] (d : Fintype.card D = 3)
    (n : Fintype.card I = 6) (cfg : Config N w q) : False := by
  have law := contact_law cfg
  obtain ⟨X,Y,Z,R,S,T,dis,r,s,t⟩ := six_placed law n d
  exact sectors law X Y Z R S T dis r s t

theorem direct_bound (N : ℕ) : H 3 N ≤ 5 := by
  have b := (upper_limit (d:=3) (by decide) N).2
  by_contra! high
  have eq : H 3 N = 2^3-2 := by omega
  obtain ⟨I,D,_,_,v,x,d,n,g,_⟩ := (H_iff 3 N (by decide)).mp eq
  exact no_six d (by omega) (primal_iff.mpr g)

theorem three_exact (N : ℕ) (time : 0 < N) :
    J 3 N = H 3 N ∧ H 3 N = min (N + 2) 5 := by
  by_cases early1 : N = 1
  · subst N
    obtain ⟨h,e⟩ := one 3 (by decide)
    exact ⟨h.trans e.symm,e⟩
  by_cases early2 : N = 2
  · subst N
    exact ⟨early 3 2 (by decide),(Graviterra.Uniform.two 3 (by decide)).trans (by decide)⟩
  have b := cube 3 N 2 (by decide) (by decide) (by omega)
  have eq : B (3-(2*2-1)) (N-(2*2-2)) = 1 := by simp [B]
  rw [eq] at b
  have lo : 5 ≤ J 3 N := b
  have mid := (upper 3 N).1
  have hi := direct_bound N
  omega

theorem three_constant :
    IsGreatest {m | ∃ N : ℕ, 0 < N ∧ H 3 N = m} 5 := by
  refine ⟨⟨3,by decide,(three_exact 3 (by decide)).2⟩,?_⟩
  rintro m ⟨N,_,rfl⟩
  exact direct_bound N

#print axioms no_six
#print axioms three_exact
#print axioms three_constant

end Graviterra.Frontier
end

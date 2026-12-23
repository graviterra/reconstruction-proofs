module
public import TetraStereo.Connect
public import TetraStereo.Weighted
public import TetraStereo.All0
public import TetraStereo.All1
public import TetraStereo.All2
public import TetraStereo.All3
public import TetraStereo.All4
public import TetraStereo.All5
public import TetraStereo.All6
public import TetraStereo.All7
public import TetraStereo.All8
public import TetraStereo.All9
public import TetraStereo.All10
public import TetraStereo.All11
@[expose] public section
/-! Graviterra · Every canonical simple top of index 2 through 6 is excluded. -/
namespace Graviterra.Join
open Sieve
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

deriving instance DecidableEq for Sieve.V
deriving instance DecidableEq for Sieve.Root

def batches := [subset0, subset1, subset2, subset3, subset4, subset5, subset6, subset7, subset8, subset9, subset10, subset11]

theorem reduction : ∀ s ∈ Sieve.roots, Sieve.Reduced s := by
  have covers : ∀ s ∈ Sieve.roots, ∃ b ∈ batches, s ∈ b := by decide +kernel
  intro s hs
  obtain ⟨b, hb, mem⟩ := covers s hs
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sieve00 _ mem
  · exact sieve01 _ mem
  · exact sieve02 _ mem
  · exact sieve03 _ mem
  · exact sieve04 _ mem
  · exact sieve05 _ mem
  · exact sieve06 _ mem
  · exact sieve07 _ mem
  · exact sieve08 _ mem
  · exact sieve09 _ mem
  · exact sieve10 _ mem
  · exact sieve11 _ mem

/-- Under the stated canonical coordinate hypotheses there is no feasible
contact configuration at indices two through six and budget at most 29. -/
theorem weighted_exclusion : Weighted := of_excluded (of_reduction reduction)

#print axioms weighted_exclusion
end Graviterra.Join


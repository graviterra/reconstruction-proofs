module
public import TetraStereo.Residue0
public import TetraStereo.Residue1
public import TetraStereo.Residue2
public import TetraStereo.Residue3
public import TetraStereo.Residue4
public import TetraStereo.Residue5
public import TetraStereo.Residue6
public import TetraStereo.Residue7
public import TetraStereo.Residue8
public import TetraStereo.Residue9
public import TetraStereo.Residue10
public import TetraStereo.Residue11
public import TetraStereo.Residue12
public import TetraStereo.Residue13
public import TetraStereo.Residue14
public import TetraStereo.Residue15
public import TetraStereo.Residue16
public import TetraStereo.Residue17
public import TetraStereo.Residue18
public import TetraStereo.Residue19
public import TetraStereo.Residue20
@[expose] public section
/-! Graviterra · Scaled residue frames. -/
namespace Graviterra.Simple
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def residual : List ℕ := ((((group0 ++ group1) ++ (group2 ++ (group3 ++ group4))) ++ ((group5 ++ group6) ++ (group7 ++ (group8 ++ group9)))) ++ (((group10 ++ group11) ++ (group12 ++ (group13 ++ group14))) ++ ((group15 ++ (group16 ++ group17)) ++ (group18 ++ (group19 ++ group20)))))
theorem residual_exclusion : ∀ i ∈ residual, Impossible i := (joined (joined (joined (joined done0 done1) (joined done2 (joined done3 done4))) (joined (joined done5 done6) (joined done7 (joined done8 done9)))) (joined (joined (joined done10 done11) (joined done12 (joined done13 done14))) (joined (joined done15 (joined done16 done17)) (joined done18 (joined done19 done20)))))
end Graviterra.Simple

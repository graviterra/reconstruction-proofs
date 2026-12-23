module
public import TetraStereo.Batch0
public import TetraStereo.Batch1
public import TetraStereo.Batch2
public import TetraStereo.Batch3
public import TetraStereo.Batch4
public import TetraStereo.Batch5
public import TetraStereo.Batch6
public import TetraStereo.Batch7
public import TetraStereo.Batch8
public import TetraStereo.Batch9
public import TetraStereo.Batch10
public import TetraStereo.Batch11
public import TetraStereo.Batch12
public import TetraStereo.Batch13
public import TetraStereo.Batch14
public import TetraStereo.Batch15
public import TetraStereo.Batch16
public import TetraStereo.Batch17
public import TetraStereo.Batch18
public import TetraStereo.Batch19
@[expose] public section
/-! Graviterra · All top coordinates through budget 29. -/
namespace Graviterra.Smooth
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
private theorem completeList : tops = ((((group0 ++ group1) ++ (group2 ++ (group3 ++ group4))) ++ ((group5 ++ group6) ++ (group7 ++ (group8 ++ group9)))) ++ (((group10 ++ group11) ++ (group12 ++ (group13 ++ group14))) ++ ((group15 ++ group16) ++ (group17 ++ (group18 ++ group19))))) := by decide +kernel

theorem checked : Covered tops := by
  rw [completeList]
  exact (join (join (join (join checked0 checked1) (join checked2 (join checked3 checked4))) (join (join checked5 checked6) (join checked7 (join checked8 checked9)))) (join (join (join checked10 checked11) (join checked12 (join checked13 checked14))) (join (join checked15 checked16) (join checked17 (join checked18 checked19)))))

end Graviterra.Smooth

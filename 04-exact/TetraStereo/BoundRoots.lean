module
public import TetraStereo.Part10_1_1_0
public import TetraStereo.Part10_1_1_20
public import TetraStereo.Part10_15_15_0
public import TetraStereo.Part10_3_3_0
public import TetraStereo.Part10_7_7_0
public import TetraStereo.Part10_7_7_20
public import TetraStereo.Part10_7_7_40
public import TetraStereo.Part11_1_1_0
public import TetraStereo.Part11_1_1_20
public import TetraStereo.Part11_15_15_0
public import TetraStereo.Part11_15_15_20
public import TetraStereo.Part11_15_15_40
public import TetraStereo.Part11_15_15_60
public import TetraStereo.Part11_15_15_80
public import TetraStereo.Part11_15_15_100
public import TetraStereo.Part11_15_15_120
public import TetraStereo.Part11_15_15_140
public import TetraStereo.Part11_15_15_160
public import TetraStereo.Part11_15_15_180
public import TetraStereo.Part11_15_15_200
public import TetraStereo.Part11_15_15_220
public import TetraStereo.Part11_15_15_240
public import TetraStereo.Part11_15_15_260
public import TetraStereo.Part11_15_15_280
public import TetraStereo.Part11_15_15_300
public import TetraStereo.Part11_3_3_0
public import TetraStereo.Part11_3_3_20
public import TetraStereo.Part11_3_3_40
public import TetraStereo.Part11_3_3_60
public import TetraStereo.Part11_3_3_80
public import TetraStereo.Part11_3_3_100
public import TetraStereo.Part11_3_3_120
public import TetraStereo.Part11_3_3_140
public import TetraStereo.Part11_3_3_160
public import TetraStereo.Part11_3_3_180
public import TetraStereo.Part11_3_3_200
public import TetraStereo.Part11_3_3_220
public import TetraStereo.Part11_3_3_240
public import TetraStereo.Part11_3_3_260
public import TetraStereo.Part11_7_7_0
public import TetraStereo.Part11_7_7_20
public import TetraStereo.Part8_1_14_0
public import TetraStereo.Part8_1_15_0
public import TetraStereo.Part8_1_2_0
public import TetraStereo.Part8_1_3_0
public import TetraStereo.Part8_1_6_0
public import TetraStereo.Part8_1_7_0
public import TetraStereo.Part8_3_12_0
public import TetraStereo.Part8_3_13_0
public import TetraStereo.Part8_3_15_0
public import TetraStereo.Part8_3_5_0
public import TetraStereo.Part8_3_7_0
public import TetraStereo.Part8_7_11_0
public import TetraStereo.Part8_7_11_20
public import TetraStereo.Part8_7_15_0
public import TetraStereo.Part9_1_1_0
public import TetraStereo.Part9_15_15_0
public import TetraStereo.Part9_3_3_0
public import TetraStereo.Part9_7_7_0
/-! Graviterra · The omitted parity classes at budgets eight through eleven. -/
@[expose] public section
namespace Graviterra.Four
open Bits Bits.Scan

theorem ub_10_1_1 : ¬ Attains 10 1 1 :=
  Span.finish (Span.join part_Part10_1_1_0 part_Part10_1_1_20) (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_10_15_15 : ¬ Attains 10 15 15 :=
  Span.finish part_Part10_15_15_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_10_3_3 : ¬ Attains 10 3 3 :=
  Span.finish part_Part10_3_3_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_10_7_7 : ¬ Attains 10 7 7 :=
  Span.finish (Span.join part_Part10_7_7_0 (Span.join part_Part10_7_7_20 part_Part10_7_7_40)) (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_11_1_1 : ¬ Attains 11 1 1 :=
  Span.finish (Span.join part_Part11_1_1_0 part_Part11_1_1_20) (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_11_15_15 : ¬ Attains 11 15 15 :=
  Span.finish (Span.join (Span.join (Span.join (Span.join part_Part11_15_15_0 part_Part11_15_15_20) (Span.join part_Part11_15_15_40 part_Part11_15_15_60)) (Span.join (Span.join part_Part11_15_15_80 part_Part11_15_15_100) (Span.join part_Part11_15_15_120 part_Part11_15_15_140))) (Span.join (Span.join (Span.join part_Part11_15_15_160 part_Part11_15_15_180) (Span.join part_Part11_15_15_200 part_Part11_15_15_220)) (Span.join (Span.join part_Part11_15_15_240 part_Part11_15_15_260) (Span.join part_Part11_15_15_280 part_Part11_15_15_300)))) (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_11_3_3 : ¬ Attains 11 3 3 :=
  Span.finish (Span.join (Span.join (Span.join part_Part11_3_3_0 (Span.join part_Part11_3_3_20 part_Part11_3_3_40)) (Span.join (Span.join part_Part11_3_3_60 part_Part11_3_3_80) (Span.join part_Part11_3_3_100 part_Part11_3_3_120))) (Span.join (Span.join part_Part11_3_3_140 (Span.join part_Part11_3_3_160 part_Part11_3_3_180)) (Span.join (Span.join part_Part11_3_3_200 part_Part11_3_3_220) (Span.join part_Part11_3_3_240 part_Part11_3_3_260)))) (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_11_7_7 : ¬ Attains 11 7 7 :=
  Span.finish (Span.join part_Part11_7_7_0 part_Part11_7_7_20) (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_1_14 : ¬ Attains 8 1 14 :=
  Span.finish part_Part8_1_14_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_1_15 : ¬ Attains 8 1 15 :=
  Span.finish part_Part8_1_15_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_1_2 : ¬ Attains 8 1 2 :=
  Span.finish part_Part8_1_2_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_1_3 : ¬ Attains 8 1 3 :=
  Span.finish part_Part8_1_3_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_1_6 : ¬ Attains 8 1 6 :=
  Span.finish part_Part8_1_6_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_1_7 : ¬ Attains 8 1 7 :=
  Span.finish part_Part8_1_7_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_3_12 : ¬ Attains 8 3 12 :=
  Span.finish part_Part8_3_12_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_3_13 : ¬ Attains 8 3 13 :=
  Span.finish part_Part8_3_13_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_3_15 : ¬ Attains 8 3 15 :=
  Span.finish part_Part8_3_15_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_3_5 : ¬ Attains 8 3 5 :=
  Span.finish part_Part8_3_5_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_3_7 : ¬ Attains 8 3 7 :=
  Span.finish part_Part8_3_7_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_7_11 : ¬ Attains 8 7 11 :=
  Span.finish (Span.join part_Part8_7_11_0 part_Part8_7_11_20) (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_8_7_15 : ¬ Attains 8 7 15 :=
  Span.finish part_Part8_7_15_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_9_1_1 : ¬ Attains 9 1 1 :=
  Span.finish part_Part9_1_1_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_9_15_15 : ¬ Attains 9 15 15 :=
  Span.finish part_Part9_15_15_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_9_3_3 : ¬ Attains 9 3 3 :=
  Span.finish part_Part9_3_3_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)

theorem ub_9_7_7 : ¬ Attains 9 7 7 :=
  Span.finish part_Part9_7_7_0 (by decide) (by decide)
    (by unfold First; decide +kernel) (by unfold Last; decide +kernel)
end Graviterra.Four

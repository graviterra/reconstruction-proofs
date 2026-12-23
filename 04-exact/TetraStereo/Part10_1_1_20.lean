module
public import TetraStereo.Scan
import TetraStereo.Literal

/-! Graviterra · Certified path intervals, Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
namespace Graviterra.Four
open Bits Bits.Scan
set_option maxHeartbeats 80000000
set_option maxRecDepth 8000

private noncomputable def data20 : B := planes! "Data/10-1-1/b0020.bin" 3993

private theorem block20 : Span 10 1 1 [⟨6,1,1,1⟩,⟨5,1,1,1⟩,⟨3,1,1,2⟩,⟨0,4,0,5⟩,⟨1,1,0,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] [⟨6,1,1,1⟩,⟨7,1,1,1⟩,⟨7,1,1,0⟩,⟨8,0,0,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] :=
  packed 10 1 1 31936 data20 _ _ (by decide +kernel)

theorem part_Part10_1_1_20 : Span 10 1 1 [⟨6,1,1,1⟩,⟨5,1,1,1⟩,⟨3,1,1,2⟩,⟨0,4,0,5⟩,⟨1,1,0,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] [⟨6,1,1,1⟩,⟨7,1,1,1⟩,⟨7,1,1,0⟩,⟨8,0,0,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] :=
  block20
end Graviterra.Four

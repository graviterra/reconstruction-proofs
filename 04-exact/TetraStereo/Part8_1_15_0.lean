module
public import TetraStereo.Scan
import TetraStereo.Literal

/-! Graviterra · Certified path intervals, Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
namespace Graviterra.Four
open Bits Bits.Scan
set_option maxHeartbeats 80000000
set_option maxRecDepth 8000

private noncomputable def data0 : B := planes! "Data/8-1-15/b0000.bin" 5551

private theorem block0 : Span 8 1 15 [⟨0,1,1,1⟩,⟨1,1,1,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] [⟨4,1,1,1⟩,⟨5,1,1,0⟩,⟨7,0,0,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] :=
  packed 8 1 15 44402 data0 _ _ (by decide +kernel)

theorem part_Part8_1_15_0 : Span 8 1 15 [⟨0,1,1,1⟩,⟨1,1,1,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] [⟨4,1,1,1⟩,⟨5,1,1,0⟩,⟨7,0,0,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] :=
  block0
end Graviterra.Four

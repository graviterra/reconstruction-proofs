module
public import TetraStereo.Scan
import TetraStereo.Literal

/-! Graviterra · Certified path intervals, Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
namespace Graviterra.Four
open Bits Bits.Scan
set_option maxHeartbeats 80000000
set_option maxRecDepth 8000

private noncomputable def data20 : B := planes! "Data/11-1-1/b0020.bin" 8192

private theorem block20 : Span 11 1 1 [⟨7,1,1,1⟩,⟨6,1,1,1⟩,⟨3,3,2,0⟩,⟨0,4,3,3⟩,⟨3,2,1,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] [⟨7,1,1,1⟩,⟨8,1,1,1⟩,⟨5,3,2,0⟩,⟨4,1,2,1⟩,⟨4,6,0,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] :=
  packed 11 1 1 65535 data20 _ _ (by decide +kernel)

private noncomputable def data21 : B := planes! "Data/11-1-1/b0021.bin" 928

private theorem block21 : Span 11 1 1 [⟨7,1,1,1⟩,⟨8,1,1,1⟩,⟨5,3,2,0⟩,⟨4,1,2,1⟩,⟨4,6,0,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] [⟨7,1,1,1⟩,⟨8,1,1,1⟩,⟨9,1,0,0⟩,⟨8,0,1,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] :=
  packed 11 1 1 7423 data21 _ _ (by decide +kernel)

theorem part_Part11_1_1_20 : Span 11 1 1 [⟨7,1,1,1⟩,⟨6,1,1,1⟩,⟨3,3,2,0⟩,⟨0,4,3,3⟩,⟨3,2,1,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] [⟨7,1,1,1⟩,⟨8,1,1,1⟩,⟨9,1,0,0⟩,⟨8,0,1,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] :=
  (Span.join block20 block21)
end Graviterra.Four

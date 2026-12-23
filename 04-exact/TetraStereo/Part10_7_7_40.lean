module
public import TetraStereo.Scan
import TetraStereo.Literal

/-! Graviterra · Certified path intervals, Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
namespace Graviterra.Four
open Bits Bits.Scan
set_option maxHeartbeats 80000000
set_option maxRecDepth 8000

private noncomputable def data40 : B := planes! "Data/10-7-7/b0040.bin" 8192

private theorem block40 : Span 10 7 7 [⟨7,1,1,1⟩,⟨6,1,1,1⟩,⟨7,1,0,1⟩,⟨1,0,3,3⟩,⟨7,1,0,2⟩,⟨6,1,0,2⟩,⟨6,1,1,2⟩,⟨6,1,0,1⟩,⟨1,0,4,4⟩,⟨2,0,3,2⟩,⟨1,0,3,6⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] [⟨7,1,1,1⟩,⟨6,1,1,1⟩,⟨7,1,0,1⟩,⟨5,0,1,1⟩,⟨6,1,1,2⟩,⟨6,1,0,2⟩,⟨3,1,0,6⟩,⟨3,0,4,2⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] :=
  packed 10 7 7 65535 data40 _ _ (by decide +kernel)

private noncomputable def data41 : B := planes! "Data/10-7-7/b0041.bin" 2217

private theorem block41 : Span 10 7 7 [⟨7,1,1,1⟩,⟨6,1,1,1⟩,⟨7,1,0,1⟩,⟨5,0,1,1⟩,⟨6,1,1,2⟩,⟨6,1,0,2⟩,⟨3,1,0,6⟩,⟨3,0,4,2⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] [⟨7,1,1,1⟩,⟨6,1,1,1⟩,⟨7,1,0,1⟩,⟨7,0,1,1⟩,⟨8,1,1,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] :=
  packed 10 7 7 17731 data41 _ _ (by decide +kernel)

theorem part_Part10_7_7_40 : Span 10 7 7 [⟨7,1,1,1⟩,⟨6,1,1,1⟩,⟨7,1,0,1⟩,⟨1,0,3,3⟩,⟨7,1,0,2⟩,⟨6,1,0,2⟩,⟨6,1,1,2⟩,⟨6,1,0,1⟩,⟨1,0,4,4⟩,⟨2,0,3,2⟩,⟨1,0,3,6⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] [⟨7,1,1,1⟩,⟨6,1,1,1⟩,⟨7,1,0,1⟩,⟨7,0,1,1⟩,⟨8,1,1,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩] :=
  (Span.join block40 block41)
end Graviterra.Four

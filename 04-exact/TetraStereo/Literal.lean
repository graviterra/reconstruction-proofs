module
public meta import Lean.Elab.Term
public meta import Init.Data.ByteArray.Extra
public meta import Lean.Meta.AppBuilder

/-!
# Graviterra · Literal bit planes from finite input files
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

`planes! "file.bin" 1024` emits a list of raw natural number literals.
The reader opens the matching .gz file with gzip. The stream consists of equal-length little-endian unsigned integers, with
the width given in bytes. Large inputs are built from 2048-bit literals
using natural addition and a left shift to keep decimal export practical. The reader emits data only. The kernel checks
the mathematical conditions on those numbers. Keep the data immutable
and use fresh module names when regenerating a certificate.
-/

namespace Graviterra.PlaneInput
open Lean

private meta partial def little (bs : ByteArray) (start n : Nat) : Nat := Id.run do
  if n ≤ 128 then
    let mut a := 0
    let r := n % 8
    for j in [0:r] do
      a := (a <<< 8) ||| bs[start + n - 1 - j]!.toNat
    for j in [0:n/8] do
      let endPos := start + n - r - 8*j
      a := (a <<< 64) ||| (bs.extract (endPos-8) endPos).toUInt64LE!.toNat
    return a
  let k := n / 2
  return little bs start k ||| (little bs (start+k) (n-k) <<< (8*k))

@[expose] public def limb (lo hi : Nat) : Nat := lo + (hi <<< 2048)

private meta def planeExpr (bs : ByteArray) (start bytes : Nat) : Expr := Id.run do
  let count := (bytes + 255) / 256
  let mut n := mkRawNatLit 0
  let mut high := false
  for i in [0:count] do
    let off := 256 * (count - 1 - i)
    let part := little bs (start + off) (min 256 (bytes - off))
    if high then
      n := mkApp2 (mkConst ``limb) (mkRawNatLit part) n
    else if part != 0 then
      n := mkRawNatLit part
      high := true
  return n

public meta def readPlanes (path : System.FilePath) (bytes : Nat) : IO Expr := do
  if bytes == 0 then throw (IO.userError "the number of bytes per plane must be positive")
  if bytes > 8192 then throw (IO.userError "lane count exceeds 65536")
  let proc ← IO.Process.spawn {
    cmd := "gzip"
    args := #["-dc", "--", path.toString ++ ".gz"]
    stdout := .piped
    stdin := .null }
  let bs ← proc.stdout.readBinToEnd
  let rc ← proc.wait
  if rc != 0 || bs.size != 364 * bytes then throw (IO.userError "invalid bit plane stream")
  let cons := mkApp (mkConst ``List.cons [.zero]) (mkConst ``Nat)
  let mut term := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  let n := bs.size / bytes
  for i in [0:n] do
    let start := (n - 1 - i) * bytes
    term := mkApp2 cons (planeExpr bs start bytes) term
  return term

public section
elab "planes! " path:str bytes:num : term => do
  readPlanes path.getString bytes.getNat

end
end Graviterra.PlaneInput



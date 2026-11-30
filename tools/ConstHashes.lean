/-
Fingerprint every constant of a built entry, to compare two builds of the same proof.

    LEAN_PATH=<package libs>:<build lib folder> LEAN_SYSROOT=<toolchain> \
      lean --run ConstHashes.lean <modules.txt> > constants.tsv

One line per constant that the listed modules define, sorted: name, kind, a hash of its type, a
hash of its value (0 if it has none) and its universe parameters. `Expr.hash` is structural, so two
builds that print the same list define the same constants, with the same types and the same values
(proofs included), in the same modules. It reads each module's .olean directly; nothing is
elaborated and nothing is replayed (JudgeReplay.lean does that).
-/
import Lean
open Lean

def readLines (path : System.FilePath) : IO (Array String) :=
  return ((← IO.FS.readFile path).splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· ≠ "")).toArray

unsafe def main (args : List String) : IO UInt32 := do
  let [modulesPath] := args
    | IO.eprintln "usage: lean --run ConstHashes.lean <modules.txt>"; return 2
  initSearchPath (← findSysroot)
  let mods := (← readLines modulesPath).map (·.toName)
  let mut lines : Array String := #[]
  for m in mods do
    let (data, _) ← readModuleData (← findOLean m)
    for name in data.constNames, ci in data.constants do
      let kind := match ci with
        | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      let v := match ci.value? (allowOpaque := true) with
        | some e => e.hash
        | none => 0
      lines := lines.push s!"{name}\t{m}\t{kind}\t{ci.type.hash}\t{v}\t{ci.levelParams}"
  for l in lines.qsort (· < ·) do
    IO.println l
  return 0

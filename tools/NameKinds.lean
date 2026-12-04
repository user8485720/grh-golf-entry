/-
The kind of each listed constant in an environment (for the constants of Mathlib and Lean that the
entry references).

    LEAN_PATH=<package libs> LEAN_SYSROOT=<toolchain> lean --run NameKinds.lean <names.txt> [Module ...]

Imports the given modules (default `Mathlib`) and prints one line per listed name: name, kind
(`theorem`, `def`, ..., or `missing`), then flags `prot` (protected), `inst` (an instance),
`proj` (a structure field), `elim` (`@[elab_as_elim]`), `noexp` (`@[elab_without_expected_type]`), `levels=N` (universe
parameters).
-/
import Lean
open Lean Meta

def readLines (path : System.FilePath) : IO (Array String) :=
  return ((← IO.FS.readFile path).splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· ≠ "")).toArray

unsafe def main (args : List String) : IO UInt32 := do
  let namesPath :: mods := args
    | IO.eprintln "usage: lean --run NameKinds.lean <names.txt> [Module ...]"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := if mods.isEmpty then [`Mathlib] else mods.map (·.toName)
  let env ← importModules (mods.toArray.map ({ module := · })) {} (loadExts := true)
  for s in (← readLines namesPath) do
    let n := s.toName
    match env.find? n with
    | none => IO.println s!"{s}\tmissing\t"
    | some ci =>
      let kind := match ci with
        | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      let mut flags : Array String := #[]
      if isProtected env n then flags := flags.push "prot"
      if isInstanceCore env n then flags := flags.push "inst"
      if env.isProjectionFn n then flags := flags.push "proj"
      -- attributes that change how an application of the constant is elaborated: an alias would
      -- not have them
      if Lean.Elab.Term.elabAsElim.hasTag env n then flags := flags.push "elim"
      if Lean.Elab.Term.hasElabWithoutExpectedType env n then flags := flags.push "noexp"
      flags := flags.push s!"levels={ci.levelParams.length}"
      IO.println s!"{s}\t{kind}\t{",".intercalate flags.toList}"
  return 0

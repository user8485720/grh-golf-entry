/-
What each constant of a built entry is, as far as renaming it is concerned.

    LEAN_PATH=<package libs>:<build lib folder> LEAN_SYSROOT=<toolchain> \
      lean --run ConstKinds.lean <modules.txt> > kinds.tsv

Imports the entry's modules (with their environment extensions) and prints one line per constant
they define: name, module, kind, then flags: `proj` (a structure field's projection), `inst` (an
instance), `struct` / `class` (a structure or class), `auxrec` (casesOn, recOn, below, ...),
`noconf` (noConfusion), `matcher`, `prot` (protected), `priv` (private), `rec` (a recursor).
Nothing is elaborated or replayed.
-/
import Lean
open Lean Meta

def readLines (path : System.FilePath) : IO (Array String) :=
  return ((← IO.FS.readFile path).splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· ≠ "")).toArray

unsafe def main (args : List String) : IO UInt32 := do
  let [modulesPath] := args
    | IO.eprintln "usage: lean --run ConstKinds.lean <modules.txt>"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := (← readLines modulesPath).map (·.toName)
  let modSet : NameSet := mods.foldl (·.insert ·) {}
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := true)
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless modSet.contains m do continue
    let kind := match ci with
      | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
    let mut flags : Array String := #[]
    if env.isProjectionFn n then flags := flags.push "proj"
    if isInstanceCore env n then flags := flags.push "inst"
    if isStructure env n then flags := flags.push "struct"
    if isClass env n then flags := flags.push "class"
    if isAuxRecursor env n then flags := flags.push "auxrec"
    if isNoConfusion env n then flags := flags.push "noconf"
    if isMatcherCore env n then flags := flags.push "matcher"
    if isProtected env n then flags := flags.push "prot"
    if isPrivateName n then flags := flags.push "priv"
    if isRecCore env n then flags := flags.push "rec"
    lines := lines.push s!"{n}\t{m}\t{kind}\t{",".intercalate flags.toList}"
  for l in lines.qsort (· < ·) do
    IO.println l
  return 0

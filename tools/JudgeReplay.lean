/-
A local stand-in for the challenge's judge, on a tree you built yourself.

    LEAN_PATH=<package libs>:<your build's lib folder> LEAN_SYSROOT=<toolchain> \
      lean --run JudgeReplay.lean <modules.txt> <imports.txt>

It follows harness/Judge.lean of the challenge step by step, with one difference: the entry's
constants are read from the entry's own .olean files instead of from a text export.

1. The base environment is imported from the trusted modules only (imports.txt: `Mathlib` and
   `Statements`, plus `Init`).
2. Every constant of every entry module (modules.txt) is collected. A constant whose name is
   already in the base environment is dropped: the trusted one stands.
3. All the remaining constants are replayed into the base environment through Lean's kernel
   (`Lean.Kernel.Environment.replay`, the function the judge and `leanchecker` use).
4. In the replayed environment each of the five theorems must be a theorem with no universe
   parameters whose type is exactly its statement constant, the statement must come from its home
   module, and every axiom it depends on must be one of the three permitted ones.

Prints one `[replay]` line per step and exits 0 only if both tracks are proved.
ci_text_checks.py --lists-to writes modules.txt and imports.txt.
-/
import Lean
import Lean.Replay
open Lean

def judgeSpecs : Array (Name × Name × Name) :=
  #[(`riemannHypothesis, `RiemannHypothesis, `Mathlib),
    (`riemannZeta_eq_zero_re, `RiemannZetaZerosOnLine, `Statements),
    (`LFunction_ne_zero_of_half_lt_re, `DirichletLNonvanishingRightOfHalf, `Statements),
    (`LFunction_eq_zero_re, `DirichletLZerosOnLine, `Statements),
    (`LFunction_eq_zero_re_of_isPrimitive, `PrimitiveDirichletLZerosOnLine, `Statements)]

def permittedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]

def say (msg : String) : IO Unit := do
  IO.println s!"[replay] {msg}"
  (← IO.getStdout).flush

def readLines (path : System.FilePath) : IO (Array String) :=
  return ((← IO.FS.readFile path).splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· ≠ "")).toArray

/-- All axioms that `root` depends on, walking types, values and constructors in `env`. -/
def axiomsOf (env : Kernel.Environment) (root : Name) : Except String (Array Name) := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut axs : NameSet := {}
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | return .error s!"{root} depends on {c}, which is not in the environment"
    if ci matches .axiomInfo _ then axs := axs.insert c
    todo := todo ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      todo := todo ++ v.getUsedConstants
    if let .inductInfo v := ci then
      todo := todo ++ v.ctors.toArray
  return .ok (axs.toArray.qsort Name.lt)

def theoremProblem (base : Environment) (env : Kernel.Environment) (thm stmt home : Name) : Option String := Id.run do
  let some ci := env.find? thm | return some "not found"
  let .thmInfo v := ci | return some "not a theorem"
  unless v.levelParams.isEmpty do return some "has universe parameters"
  unless v.type == .const stmt [] do return some s!"its type is not exactly {stmt}"
  let some idx := base.getModuleIdxFor? stmt | return some s!"{stmt} is not defined by a trusted module"
  let homeMod := base.header.moduleNames[idx.toNat]!
  unless home.isPrefixOf homeMod do return some s!"{stmt} comes from {homeMod}, not {home}"
  return none

unsafe def main (args : List String) : IO UInt32 := do
  let [modulesPath, importsPath] := args
    | IO.eprintln "usage: lean --run JudgeReplay.lean <modules.txt> <imports.txt>"; return 2
  initSearchPath (← findSysroot)
  -- 1. the trusted base
  let imports := (#["Init"] ++ (← readLines importsPath)).map fun m => ({ module := m.toName } : Import)
  say s!"importing {imports.size} trusted modules: {imports.map (·.module)}"
  let base ← importModules imports {} (loadExts := false)
  -- 2. the entry's constants, from its .olean files
  let mods := (← readLines modulesPath).map (·.toName)
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut total := 0
  let mut regions := #[]
  for m in mods do
    let (data, region) ← readModuleData (← findOLean m)
    regions := regions.push region
    for name in data.constNames, ci in data.constants do
      total := total + 1
      if base.contains name then skipped := skipped + 1 else newConsts := newConsts.insert name ci
  say s!"{mods.size} entry modules hold {total} constants; {skipped} already in the trusted base (dropped), {newConsts.size} to replay"
  let mut kinds : Std.HashMap String Nat := {}
  for (_, ci) in newConsts do
    let k := match ci with
      | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
    kinds := kinds.insert k (kinds.getD k 0 + 1)
  say s!"by kind: {kinds.toList}"
  let unchecked := newConsts.fold (fun n _ ci => if ci.isUnsafe || ci.isPartial then n + 1 else n) 0
  say s!"unsafe or partial constants (the replay skips these, as the judge does): {unchecked}"
  -- 3. replay through the kernel
  let start ← IO.monoMsNow
  let env ← base.toKernelEnv.replay newConsts
  say s!"the kernel accepted all of them in {((← IO.monoMsNow) - start) / 1000} s"
  -- 4. statements and axioms
  let mut proved : NameSet := {}
  for (thm, stmt, home) in judgeSpecs do
    match theoremProblem base env thm stmt home with
    | some p => say s!"{thm}: NOT proved: {p}"
    | none =>
      match axiomsOf env thm with
      | .error e => say s!"{thm}: NOT proved: {e}"
      | .ok axs =>
        let bad := axs.filter (!permittedAxioms.contains ·)
        if bad.isEmpty then
          proved := proved.insert thm
          say s!"{thm} : {stmt}: proved; axioms {axs}"
        else
          say s!"{thm}: NOT proved: axioms outside the permitted ones: {bad}"
  let rh := proved.contains `riemannHypothesis
  let grh := judgeSpecs.all fun (t, _, _) => proved.contains t
  say s!"tracks: rh {rh}, grh {grh}"
  return if rh && grh then 0 else 1

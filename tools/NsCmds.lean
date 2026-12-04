/-
Where the entry's files name namespaces, and which namespace each such name denotes.

    LEAN_PATH=<package libs>:<build lib> LEAN_SYSROOT=<toolchain> lean --run NsCmds.lean LISTFILE [Main]

LISTFILE holds one path per line. Parses each file with Lean's parser, elaborating only the
commands that change name resolution (`namespace`, `section`, `end`, `open`), as ParseCmp.lean
does. Prints, tab separated (byte offsets into the file):
  NS    <file#> <start> <end> <namespace opened>          for the identifier of `namespace X`
  END   <file#> <start> <end> <namespaces closed>         for `end X` (innermost first, `,`-joined;
                                                            a closed section is listed as `-`)
  OPEN  <file#> <start> <end> <resolved namespaces>       for each namespace named in `open ...` or
                                                            `export X (...)` (`,`-joined candidates)
  ONAME <file#> <start> <end> <namespace> <name>          for the names in `open X (a b)`,
                                                            `open X hiding a`, `open X renaming a → b`
                                                            and `export X (a b)`
  F     <file#> <commands> <parseErrors>
-/
import Lean
open Lean Elab Parser

def scopingKinds : List Name :=
  [``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
   ``Lean.Parser.Command.open]

def runCmd (cmd : Syntax) (st : Command.State) (ictx : InputContext) : IO (Option Command.State) := do
  let ctx : Command.Context :=
    { fileName := ictx.fileName, fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
  let st0 := { st with messages := {} }
  match (← EIO.toIO' <| (Command.elabCommand cmd ctx).run st0) with
  | .ok (_, st') => if st'.messages.hasErrors then pure none else pure (some st')
  | .error _ => pure none

partial def idents : Syntax → Array Syntax
  | stx@(.ident ..) => #[stx]
  | .node _ _ args => args.foldl (fun acc a => acc ++ idents a) #[]
  | _ => #[]

def posOf (stx : Syntax) : Nat × Nat :=
  ((stx.getPos?.map (·.byteIdx)).getD 0, (stx.getTailPos?.map (·.byteIdx)).getD 0)

def nsList (xs : List Name) : String := ",".intercalate (xs.map toString)

/-- The records for one `open` declaration body (`openDecl`) or an `export` command. -/
def openRecords (pre : String) (env : Environment) (scope : Command.Scope) (decl : Syntax) (isExport : Bool) :
    Array String := Id.run do
  let resolve (id : Name) := ResolveName.resolveNamespace env scope.currNamespace scope.openDecls id
  let mut out := #[]
  let k := decl.getKind
  -- the namespace identifiers, and the names listed after the namespace
  let (nss, names) : Array Syntax × Array Syntax :=
    if isExport then (#[decl[1]], idents decl[3])
    else if k == ``Lean.Parser.Command.openSimple then (idents decl[0], #[])
    else if k == ``Lean.Parser.Command.openScoped then (idents decl[1], #[])
    else if k == ``Lean.Parser.Command.openOnly then (#[decl[0]], idents decl[2])
    else if k == ``Lean.Parser.Command.openHiding then (#[decl[0]], idents decl[2])
    else if k == ``Lean.Parser.Command.openRenaming then
      (#[decl[0]], (decl[2].getSepArgs.map (·[0])))
    else (#[], #[])
  for ns in nss do
    let (a, b) := posOf ns
    let rs := resolve ns.getId
    out := out.push s!"OPEN\t{pre}\t{a}\t{b}\t{nsList rs}"
    if let [r] := rs then
      for n in names do
        let (x, y) := posOf n
        out := out.push s!"ONAME\t{pre}\t{x}\t{y}\t{r}\t{n.getId}"
  return out

partial def cmdRecords (pre : String) (env : Environment) (st : Command.State) (cmd : Syntax) : Array String := Id.run do
  let scope := st.scopes.head!
  let k := cmd.getKind
  if k == ``Lean.Parser.Command.namespace then
    let id := cmd[1]
    let (a, b) := posOf id
    return #[s!"NS\t{pre}\t{a}\t{b}\t{scope.currNamespace ++ id.getId}"]
  else if k == ``Lean.Parser.Command.end then
    if cmd[1].getNumArgs == 0 then return #[]
    let id := cmd[1][0]
    let n := id.getId.getNumParts
    let scopes := st.scopes.toArray
    let mut closed : Array String := #[]
    for i in [0:n] do
      if h : i + 1 < scopes.size then
        let s := scopes[i]
        let parent := scopes[i + 1]
        closed := closed.push (if s.currNamespace != parent.currNamespace then toString s.currNamespace else "-")
    let (a, b) := posOf id
    return #[s!"END\t{pre}\t{a}\t{b}\t{",".intercalate closed.toList}"]
  else if k == ``Lean.Parser.Command.open then
    return openRecords pre env scope cmd[1] false
  else if k == ``Lean.Parser.Command.export then
    return openRecords pre env scope cmd true
  else if k == ``Lean.Parser.Command.in then
    -- `open X in cmd`, `set_option ... in cmd`, possibly nested
    return cmdRecords pre env st cmd[0] ++ cmdRecords pre env st cmd[2]
  else
    return #[]

def openEach (cmd : Syntax) (st : Command.State) (ictx : InputContext) : IO Command.State := do
  let decl := cmd[1]
  let isScoped := decl.getKind == ``Lean.Parser.Command.openScoped
  let simple := decl.getKind == ``Lean.Parser.Command.openSimple || isScoped
  let ids := (idents decl).map (·.getId)
  let ids := if simple then ids else ids.extract 0 1
  let mut st := st
  for id in ids do
    let src := (if isScoped then "open scoped " else "open ") ++ id.toString
    match Parser.runParserCategory st.env `command src with
    | .ok stx =>
      if let some st' ← runCmd stx st ictx then st := st'
    | .error _ => pure ()
  return st

def processFile (env : Environment) (idx : Nat) (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  let ictx := Parser.mkInputContext text path
  let (_, ps0, msgs0) ← Parser.parseHeader ictx
  let mut st := Command.mkState env {} {}
  let mut ps := ps0
  let mut msgs := msgs0
  let mut i := 0
  repeat
    let scope := st.scopes.head!
    let pmctx : ParserModuleContext :=
      { env := st.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let (cmd, ps', msgs') := Parser.parseCommand ictx pmctx ps msgs
    ps := ps'
    msgs := msgs'
    if Parser.isTerminalCommand cmd then break
    for line in cmdRecords s!"{idx}" st.env st cmd do
      IO.println line
    if scopingKinds.contains cmd.getKind then
      match ← runCmd cmd st ictx with
      | some st' => st := st'
      | none =>
        if cmd.getKind == ``Lean.Parser.Command.open then
          st ← openEach cmd st ictx
    i := i + 1
  let errs := msgs.toList.filter (·.severity == .error)
  IO.println s!"F\t{idx}\t{i}\t{errs.length}"

unsafe def main (args : List String) : IO UInt32 := do
  let listFile := args.head!
  -- the environment names resolve in: give the entry's root module (`Main`, with the build's lib on
  -- LEAN_PATH) so that the entry's own namespaces exist; default Mathlib
  -- a module name, or a file listing module names
  let roots : Array Name ← match (args.drop 1).head? with
    | none => pure #[`Mathlib]
    | some s =>
      if ← System.FilePath.pathExists s then
        pure (((← IO.FS.lines s).filter (· != "")).map (·.toName))
      else pure #[s.toName]
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (roots.map ({ module := · })) {} (trustLevel := 0) (loadExts := true)
  let paths := (← IO.FS.lines listFile).filter (· != "")
  let mut idx := 0
  for p in paths do
    try
      processFile env idx p
    catch e =>
      IO.println s!"F\t{idx}\t0\t1\tharness exception: {e}"
    idx := idx + 1
  (← IO.getStdout).flush
  return 0

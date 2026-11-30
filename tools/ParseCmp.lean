/-
Parse-only fingerprinting of Lean files, for checking that a re-layout did not change how Lean
reads them. Nothing is elaborated except the commands that change what the parser sees
(`namespace`, `section`, `end`, `open`), so no proof and no tactic from the files is ever run.

Run:  LEAN_PATH=<package libs> lean --run ParseCmp.lean LISTFILE [events] [tokens] [hashes] [lambda]
LISTFILE holds one path per line. Output, tab separated:
  C <file#> <cmd#> <startByte> <endByte> <kind> <exact> <tokens> <normalised>
  F <file#> <commands> <parseErrors> <first error>
and, with `events`:
  S <file#> <cmd#> <byte> <prevStart> <prevEnd> <t|c|h>
        a line break acting as a separator; <byte> is the start of the token after it and
        <prevStart>..<prevEnd> the element before it (t: tactic sequence, c: conv sequence,
        h: term-level have/let/suffices, where only <prevEnd> is meaningful)
  B <file#> <cmd#> <start> <end> <by|other> <byStart>
        an unbraced tactic (or conv) sequence; for the block of a `by` term, <byStart> is the
        byte of the `by` keyword
  P <file#> <cmd#> <nameStart> <end> <0|1> <start,end;...>
        a plain structure field `x : T`; 1 when it is the last field of its structure; then the
        binders written as bare names after the field's name (`x a b : T`)
with `tokens`:
  T <file#> <cmd#> <start>,<end>,<flags>;...
        every token of the command (see `toks` for the flags; `S` means the space before the token
        can go as far as Lean's tokenizer is concerned; `lambda` asks that for `λ` in place of `fun`)
with `hashes`:
  H <file#> <cmd#> <hash> ...
        one hash per token, of the token and its place in the tree
  E <file#> <byte>
        where a parse error was reported

<exact> hashes the command's syntax tree (node kinds, atoms, identifiers) ignoring all position and
whitespace information: two files that Lean parses identically give identical lists. The keyword of
a `fun` hashes the same whether it is written `fun` or `λ`: the parser takes either for that atom.
<normalised> additionally ignores `;` separators, treats a parenthesised tactic group `(a; b)`
inside a tactic sequence as its contents, treats `(by tacs)` as `by tacs`, treats a structure
field `(x : T)` with one name as the plain field `x : T`, and, in a structure field's binders,
treats `(a : _)` as the bare binder `a`. Lean evaluates these the same way (`evalParen` is plain
`evalTactic`; term parentheses are transparent; the structure elaborator rewrites a plain field
into the parenthesised form itself; see `normFieldSig` for the binders), so equal normalised
fingerprints mean the same tactics in the same nesting. A typeless binder `(a)` is never treated
as `a`: in a field Lean reads it as a binder-kind update of a parameter named `a`. Braces `{ tacs }` are NOT normalised away: Lean makes a
braced block close its goal, which changes `try`, `all_goals` etc.
-/
import Lean
open Lean Elab Parser

def seqIndented : List Name := [`Lean.Parser.Tactic.tacticSeq1Indented, `Lean.Parser.Tactic.Conv.convSeq1Indented]
def seqBracketed : List Name := [`Lean.Parser.Tactic.tacticSeqBracketed, `Lean.Parser.Tactic.Conv.convSeqBracketed]
def termSepKinds : List Name :=
  [`Lean.Parser.Term.have, `Lean.Parser.Term.let, `Lean.Parser.Term.suffices, `Lean.Parser.Term.haveI,
   `Lean.Parser.Term.letI, `Lean.Parser.Term.letrec]

def funKind : Name := `Lean.Parser.Term.fun
def simpleFieldKind : Name := `Lean.Parser.Command.structSimpleBinder
def explicitFieldKind : Name := `Lean.Parser.Command.structExplicitBinder
def litKinds : List Name :=
  [strLitKind, charLitKind, numLitKind, scientificLitKind, nameLitKind, fieldIdxKind, interpolatedStrLitKind]

/-- The keyword of a `fun`: Lean's parser takes `fun` or `λ` for the same atom of the same node. -/
def isFunAtom : Syntax → Bool
  | .atom _ v => v == "fun" || v == "λ"
  | _ => false
def funAtomHash : UInt64 := mixHash 13 (hash "fun")

partial def fp : Syntax → UInt64
  | .missing => 7
  | .node _ k args =>
    if k == funKind && args.size > 0 && isFunAtom args[0]! then
      (args.extract 1 args.size).foldl (fun h a => mixHash h (fp a)) (mixHash (mixHash 11 (hash k)) funAtomHash)
    else args.foldl (fun h a => mixHash h (fp a)) (mixHash 11 (hash k))
  | .atom _ v => mixHash 13 (hash v)
  | .ident _ raw v _ => mixHash 17 (mixHash (hash raw.toString) (hash v))

/-- A binder `(a : _)`: one name, the type a bare `_`, no default or tactic. -/
def isHoleTypedBinder (b : Syntax) : Bool :=
  b.getKind == `Lean.Parser.Term.explicitBinder && b.getNumArgs == 5 && b[1].getNumArgs == 1
    && b[2].getNumArgs == 2 && b[2][1].getKind == `Lean.Parser.Term.hole && b[3].getNumArgs == 0

/-- A structure field's signature (`optDeclSig`) with every binder `(a : _)` written as the bare
binder `a`. In a field's binders the two are the same to Lean: neither is a typeless bracketed
binder, so neither is read as a parameter binder-kind update (Lean.Elab.MutualInductive,
elabParamInfoUpdates), and both give a binder whose type is a hole (Lean.Elab.Binders,
toBinderViews). A typeless `(a)` is NOT the same: it updates the binder kind of a parameter `a`. -/
def normFieldSig (sig : Syntax) : Syntax :=
  if sig.getNumArgs == 0 then sig
  else sig.setArg 0 (mkNullNode (sig[0].getArgs.map fun b => if isHoleTypedBinder b then b[1][0] else b))

partial def skippable : Syntax → Bool
  | .atom _ v => v == ";"
  | .node _ k args => k == nullKind && args.all skippable
  | .missing => true
  | _ => false

mutual
/-- Normalised element fingerprints of a tactic sequence list, parenthesised groups spliced in. -/
partial def seqElems (lst : Syntax) : Array UInt64 := Id.run do
  let a := lst.getArgs
  let mut out := #[]
  for i in [0:a.size] do
    if i % 2 == 0 then
      let e := a[i]!
      let inner := e[1][0]
      if e.getKind == `Lean.Parser.Tactic.paren && inner.getKind == `Lean.Parser.Tactic.tacticSeq1Indented then
        out := out ++ seqElems inner[0]
      else
        out := out.push (fpN e)
  return out

partial def fpN : Syntax → UInt64
  | .missing => 7
  | .node _ k args =>
    if k == `Lean.Parser.Tactic.tacticSeq1Indented then
      (seqElems args[0]!).foldl mixHash (mixHash 11 (hash k))
    else if k == `Lean.Parser.Tactic.tacticSeqBracketed then
      (seqElems args[1]!).foldl mixHash (mixHash 11 (hash k))
    else if k == `Lean.Parser.Term.paren && args.size == 3 &&
        (args[1]!.getKind == `Lean.Parser.Term.byTactic) then
      fpN args[1]!
    else if k == funKind && args.size > 0 && isFunAtom args[0]! then
      (args.extract 1 args.size).foldl (fun h a => if skippable a then h else mixHash h (fpN a))
        (mixHash (mixHash 11 (hash k)) funAtomHash)
    else if k == explicitFieldKind && args.size == 6 && args[2]!.getNumArgs == 1 then
      -- a structure field `(x sig default)` with one name is what Lean turns the plain field
      -- `x sig default` into before elaborating it (Lean.Elab.Structure, expandFields)
      #[args[0]!, args[2]![0], normFieldSig args[3]!, args[4]!].foldl
        (fun h a => if skippable a then h else mixHash h (fpN a)) (mixHash 11 (hash simpleFieldKind))
    else if k == simpleFieldKind && args.size ≥ 3 then
      (args.set! 2 (normFieldSig args[2]!)).foldl
        (fun h a => if skippable a then h else mixHash h (fpN a)) (mixHash 11 (hash k))
    else
      args.foldl (fun h a => if skippable a then h else mixHash h (fpN a)) (mixHash 11 (hash k))
  | .atom _ v => mixHash 13 (hash v)
  | .ident _ raw v _ => mixHash 17 (mixHash (hash raw.toString) (hash v))
end

partial def ntok : Syntax → Nat
  | .node _ _ args => args.foldl (fun n a => n + ntok a) 0
  | .atom .. => 1
  | .ident .. => 1
  | .missing => 0

partial def idents : Syntax → Array Name
  | .node _ _ args => args.foldl (fun acc a => acc ++ idents a) #[]
  | .ident _ _ v _ => #[v]
  | _ => #[]

def sepOfList (lst : Syntax) (acc : Array String) (pre : String) (tag : String) : Array String := Id.run do
  let a := lst.getArgs
  let mut acc := acc
  for i in [0:a.size] do
    if i % 2 == 1 && a[i]!.isNone && i + 1 < a.size then
      if let some p := a[i+1]!.getPos? then
        let ps := (a[i-1]!.getPos?.map (·.byteIdx)).getD 0
        let pe := (a[i-1]!.getTailPos?.map (·.byteIdx)).getD 0
        acc := acc.push s!"S\t{pre}\t{p.byteIdx}\t{ps}\t{pe}\t{tag}"
  return acc

/-- `ctx`/`byStart` describe the node that owns the tactic sequence being visited. -/
partial def events (pre : String) (stx : Syntax) (ctx : String) (byStart : Nat) (acc : Array String) : Array String :=
  match stx with
  | .node _ k args =>
    let isConv := k == `Lean.Parser.Tactic.Conv.convSeq1Indented || k == `Lean.Parser.Tactic.Conv.convSeqBracketed
    let acc :=
      if seqIndented.contains k then
        let acc := match stx.getPos?, stx.getTailPos? with
          | some a, some b => acc.push s!"B\t{pre}\t{a.byteIdx}\t{b.byteIdx}\t{ctx}\t{byStart}"
          | _, _ => acc
        sepOfList args[0]! acc pre (if isConv then "c" else "t")
      else if seqBracketed.contains k then
        sepOfList args[1]! acc pre (if isConv then "c" else "t")
      else if termSepKinds.contains k && args.size ≥ 3 && args[args.size - 2]!.isNone then
        let pe := ((mkNullNode (args.extract 0 (args.size - 2))).getTailPos?.map (·.byteIdx)).getD 0
        match args[args.size - 1]!.getPos? with
        | some p => acc.push s!"S\t{pre}\t{p.byteIdx}\t0\t{pe}\th"
        | none => acc
      else if k == `Lean.Parser.Command.structFields && args.size > 0 then Id.run do
        -- plain structure fields: where the name starts, where the field ends, whether it is the last
        let fs := args[0]!.getArgs
        let mut acc := acc
        for j in [0:fs.size] do
          let f := fs[j]!
          if f.getKind == simpleFieldKind then
            if let (some a, some b) := (f[1].getPos?, f.getTailPos?) then
              -- binders written as bare names between the field's name and its type: `x a b : T`
              let mut bs := ""
              for bnd in f[2][0].getArgs do
                if bnd.isIdent || bnd.getKind == `Lean.Parser.Term.hole then
                  if let (some p, some q) := (bnd.getPos?, bnd.getTailPos?) then
                    bs := bs ++ s!"{p.byteIdx},{q.byteIdx};"
              acc := acc.push s!"P\t{pre}\t{a.byteIdx}\t{b.byteIdx}\t{if j + 1 == fs.size then 1 else 0}\t{bs}"
        return acc
      else acc
    let isBy := k == `Lean.Parser.Term.byTactic || k == `Lean.Parser.Term.byTactic'
    let (ctx', byStart') :=
      if isBy then ("by", (stx.getPos?.map (·.byteIdx)).getD 0)
      else if k == `Lean.Parser.Tactic.tacticSeq then (ctx, byStart)
      else ("other", 0)
    args.foldl (fun acc a => events pre a ctx' byStart' acc) acc
  | _ => acc

/-- One token of a command, for the space-removal pass (squeeze_ws.py). -/
structure Tok where
  s : Nat
  e : Nat
  text : String
  flags : String
  h : UInt64
  deriving Inhabited

/-- The tokens of `stx` in order. Flags: `i` identifier, `a` atom, `l` literal; `I` a piece of an
interpolated string; `A` the first token of an application argument (Lean requires whitespace
before it); `F` the keyword `fun` of a `fun` term. `h` hashes the token together with its place in
the tree, so that two token lists can be compared position by position. With `lam`, the text of a
`fun` keyword is taken to be `λ`. The Bool of the state says "the next token starts an argument". -/
partial def toks (lam : Bool) (stx : Syntax) (parent : Name) (idx : Nat) (path : UInt64)
    (st : Array Tok × Bool) : Array Tok × Bool :=
  match stx with
  | .missing => st
  | .node _ k args =>
    let path' := mixHash path (mixHash (hash k) (hash idx))
    if k == choiceKind && args.size > 0 then Id.run do
      -- an ambiguous notation: each reading covers the same tokens. Walk the first reading, and
      -- give its tokens the `A` and `I` flags of the others (an argument start in any reading
      -- must keep its space).
      let n0 := st.1.size
      let mut (acc, _) := toks lam args[0]! parent idx path st
      for alt in args.extract 1 args.size do
        let other := (toks lam alt parent idx path (#[], st.2)).1
        for o in other do
          for j in [n0:acc.size] do
            let t := acc[j]!
            if t.s == o.s && t.e == o.e then
              let extra := (if o.flags.contains 'A' && !t.flags.contains 'A' then "A" else "")
                ++ (if o.flags.contains 'I' && !t.flags.contains 'I' then "I" else "")
              if extra != "" then acc := acc.set! j { t with flags := t.flags ++ extra }
      return (acc, false)
    else if (k == `Lean.Parser.Term.app && args.size == 2) || (k == `Lean.Parser.Term.pipeProj && args.size == 5) then Id.run do
      -- `f a b` and `e |>.f a b`: the last child holds the arguments, each read by Lean's
      -- `argument` parser, which requires whitespace before it
      let last := args.size - 1
      let mut st := st
      for j in [0:last] do
        st := toks lam args[j]! k j path' st
      let an := args[last]!
      let pathA := mixHash path' (mixHash (hash an.getKind) (hash last))
      let mut j := 0
      for a in an.getArgs do
        st := toks lam a an.getKind j pathA (st.1, true)
        st := (st.1, false)
        j := j + 1
      return st
    else Id.run do
      let mut st := st
      let mut j := 0
      for a in args do
        st := toks lam a k j path' st
        j := j + 1
      return st
  | .atom _ v =>
    match stx.getPos?, stx.getTailPos? with
    | some a, some b =>
      let isFun := parent == funKind && idx == 0 && (v == "fun" || v == "λ")
      let flags := (if litKinds.contains parent then "l" else "a")
        ++ (if parent == interpolatedStrLitKind then "I" else "")
        ++ (if st.2 then "A" else "") ++ (if isFun && v == "fun" then "F" else "")
      let hv := if isFun then hash "fun" else hash v
      (st.1.push { s := a.byteIdx, e := b.byteIdx, text := if isFun && lam then "λ" else v, flags,
                   h := mixHash (mixHash 13 hv) (mixHash path (hash idx)) }, false)
    | _, _ => st
  | .ident _ raw v _ =>
    match stx.getPos?, stx.getTailPos? with
    | some a, some b =>
      (st.1.push { s := a.byteIdx, e := b.byteIdx, text := raw.toString, flags := "i" ++ (if st.2 then "A" else ""),
                   h := mixHash (mixHash 17 (mixHash (hash raw.toString) (hash v))) (mixHash path (hash idx)) }, false)
    | _, _ => st

/-- The length in bytes of the first token Lean's tokenizer reads from `text`, if it reads one. -/
def firstTokenLen (pmctx : ParserModuleContext) (tokens : TokenTable) (text : String) : Option Nat :=
  let ictx := Parser.mkInputContext text "<gap>"
  let s := (Parser.tokenFn []).run ictx pmctx tokens (Parser.mkParserState text)
  if s.hasError then none
  else
    let stx := s.stxStack.back
    match stx.getPos?, stx.getTailPos? with
    | some a, some b => some (b.byteIdx - a.byteIdx)
    | _, _ => none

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

/-- `open A B C` where some namespace does not exist in this environment: open the others. -/
def openEach (cmd : Syntax) (st : Command.State) (ictx : InputContext) : IO Command.State := do
  let decl := cmd[1]
  let isScoped := decl.getKind == ``Lean.Parser.Command.openScoped
  let simple := decl.getKind == ``Lean.Parser.Command.openSimple || isScoped
  let ids := idents decl
  let ids := if simple then ids else ids.extract 0 1
  let mut st := st
  for id in ids do
    let src := (if isScoped then "open scoped " else "open ") ++ id.toString
    match Parser.runParserCategory st.env `command src with
    | .ok stx =>
      if let some st' ← runCmd stx st ictx then st := st'
    | .error _ => pure ()
  return st

def posOf (stx : Syntax) : Nat × Nat :=
  ((stx.getPos?.map (·.byteIdx)).getD 0, (stx.getTailPos?.map (·.byteIdx)).getD 0)

def processFile (env : Environment) (idx : Nat) (path : String) (withEvents withTokens withHashes lam : Bool) :
    IO Unit := do
  let text ← IO.FS.readFile path
  let ictx := Parser.mkInputContext text path
  let (header, ps0, msgs0) ← Parser.parseHeader ictx
  let (a, b) := posOf header.raw
  IO.println s!"C\t{idx}\t0\t{a}\t{b}\theader\t{fp header.raw}\t{ntok header.raw}\t{fpN header.raw}"
  let mut st := Command.mkState env {} {}
  let mut ps := ps0
  let mut msgs := msgs0
  let mut i := 1
  let mut prevTok : Option Tok := none
  repeat
    let scope := st.scopes.head!
    let pmctx : ParserModuleContext :=
      { env := st.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let (cmd, ps', msgs') := Parser.parseCommand ictx pmctx ps msgs
    ps := ps'
    msgs := msgs'
    if Parser.isTerminalCommand cmd then break
    let (a, b) := posOf cmd
    IO.println s!"C\t{idx}\t{i}\t{a}\t{b}\t{cmd.getKind}\t{fp cmd}\t{ntok cmd}\t{fpN cmd}"
    if withEvents then
      for line in events s!"{idx}\t{i}" cmd "other" 0 #[] do
        IO.println line
    if withTokens || withHashes then
      let ts := (toks lam cmd .anonymous 0 7 (#[], false)).1
      if withTokens then
        -- `S` on a token: Lean's tokenizer still reads the token before it as the same token when
        -- the whitespace between the two is removed (the next two tokens follow without a space)
        let tokTable := Parser.getTokenTable st.env
        let mut line := s!"T\t{idx}\t{i}\t"
        for j in [0:ts.size] do
          let t := ts[j]!
          let mut fl := t.flags
          if let some p := prevTok then
            if p.e < t.s then
              let ctxText := p.text ++ t.text ++ ((ts[j+1]?.map (·.text)).getD "") ++ ((ts[j+2]?.map (·.text)).getD "")
              if firstTokenLen pmctx tokTable ctxText == some p.text.utf8ByteSize then fl := fl ++ "S"
          line := line ++ s!"{t.s},{t.e},{fl};"
          prevTok := some t
        IO.println line
      if withHashes then
        let mut line := s!"H\t{idx}\t{i}\t"
        for t in ts do
          line := line ++ s!"{t.h} "
        IO.println line
    if scopingKinds.contains cmd.getKind then
      match ← runCmd cmd st ictx with
      | some st' => st := st'
      | none =>
        if cmd.getKind == ``Lean.Parser.Command.open then
          st ← openEach cmd st ictx
    i := i + 1
  let errs := msgs.toList.filter (·.severity == .error)
  let first ← match errs with
    | m :: _ => do
      let s ← m.data.toString
      pure s!"{m.pos.line}:{m.pos.column}: {(s.replace "\n" " ").take 200}"
    | [] => pure ""
  if withHashes then
    for m in errs do
      IO.println s!"E\t{idx}\t{(ictx.fileMap.ofPosition m.pos).byteIdx}"
  IO.println s!"F\t{idx}\t{i - 1}\t{errs.length}\t{first}"

unsafe def main (args : List String) : IO UInt32 := do
  let listFile := args.head!
  let withEvents := args.contains "events"
  let withTokens := args.contains "tokens"
  let withHashes := args.contains "hashes"
  let lam := args.contains "lambda"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Mathlib }] {} (trustLevel := 0) (loadExts := true)
  let paths := (← IO.FS.lines listFile).filter (· != "")
  let mut idx := 0
  for p in paths do
    try
      processFile env idx p withEvents withTokens withHashes lam
    catch e =>
      IO.println s!"F\t{idx}\t0\t1\tharness exception: {e}"
    idx := idx + 1
  (← IO.getStdout).flush
  return 0

/-
The judge's last step, on a tree you built yourself: for each of the five theorems, check that it
is a theorem with no universe parameters, that its type is exactly its statement constant, that the
statement comes from its home (Mathlib for `RiemannHypothesis`, `Statements` for the others), and
that every axiom it depends on is one of the three permitted. The conditions are those of
harness/Judge.lean of the challenge (step 4); this file does not replay anything through the
kernel (see replay_all.py for that).

Run:  LEAN_PATH=<package libs>:<your build's lib folder> lean StatementProbe.lean
It prints one line per theorem and fails with an error if any condition does not hold.
-/
import Main
open Lean Elab Command

def judgeSpecs : List (Name × Name × Name) :=
  [(`riemannHypothesis, `RiemannHypothesis, `Mathlib),
   (`riemannZeta_eq_zero_re, `RiemannZetaZerosOnLine, `Statements),
   (`LFunction_ne_zero_of_half_lt_re, `DirichletLNonvanishingRightOfHalf, `Statements),
   (`LFunction_eq_zero_re, `DirichletLZerosOnLine, `Statements),
   (`LFunction_eq_zero_re_of_isPrimitive, `PrimitiveDirichletLZerosOnLine, `Statements)]

def permittedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let homeOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  for (thm, stmt, home) in judgeSpecs do
    let some ci := env.find? thm | throwError "{thm}: not found"
    let .thmInfo v := ci | throwError "{thm}: not a theorem"
    unless v.levelParams.isEmpty do throwError "{thm}: has universe parameters"
    unless v.type == .const stmt [] do throwError "{thm}: its type is not exactly {stmt}"
    let some sHome := homeOf stmt | throwError "{stmt}: not defined by an imported module"
    unless home.isPrefixOf sHome do throwError "{stmt} comes from {sHome}, not {home}"
    let axs := (← collectAxioms thm).qsort Name.lt
    let bad := axs.filter (!permittedAxioms.contains ·)
    unless bad.isEmpty do throwError "{thm}: axioms outside the permitted ones: {bad}"
    logInfo m!"OK {thm} : {stmt} | theorem from module {homeOf thm} | statement from module {sHome} | axioms {axs}"

#print axioms riemannHypothesis
#print axioms riemannZeta_eq_zero_re
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms LFunction_eq_zero_re
#print axioms LFunction_eq_zero_re_of_isPrimitive

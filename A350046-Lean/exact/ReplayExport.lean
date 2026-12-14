import Lean
import Lean.Replay
import LeanExport.Parse

/-!
Replay Lean 4.35 proof terms over the exact Mathlib version used for the export.
This is an alternative to elaborating the compact project's source files.
No new axioms are permitted. Only a successful kernel replay can reach writeModule.
-/
open Lean

def main (args : List String) : IO Unit := do
  let [input, output, base, target, wanted] := args
    | throw <| IO.userError "Expected input.ndjson output.olean BaseModule OutputModule RequiredTheorem"
  initSearchPath (← findSysroot)
  IO.println "Parsing proof terms."
  (← IO.getStdout).flush
  let exported ← IO.FS.withFile input .read fun h => LeanExport.parseStream (.ofHandle h)
  IO.println s!"Parsed {exported.constMap.size} declarations."
  (← IO.getStdout).flush
  let env ← importModules #[{module := base.toName}] {}
  let kenv := env.toKernelEnv
  if (kenv.find? wanted.toName).isSome then
    throw <| IO.userError "The requested theorem already exists in the base import."
  let mut pending : Std.HashMap Name ConstantInfo := {}
  for (name, ci) in exported.constMap do
    if (kenv.find? name).isSome then continue
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Cannot replay unsafe or partial declaration {name}"
    if let .axiomInfo _ := ci then
      throw <| IO.userError s!"New axiom forbidden: {name}"
    pending := pending.insert name ci
  IO.println s!"Sending {pending.size} new declarations to Lean.Kernel.Environment.replay."
  (← IO.getStdout).flush
  let checked ← kenv.replay pending
  let some (.thmInfo _) := checked.find? wanted.toName
    | throw <| IO.userError "Required theorem missing after replay."
  IO.println s!"Kernel replay accepted. Found theorem {wanted}."
  (← IO.getStdout).flush
  let out := (Environment.ofKernelEnv checked).setMainModule target.toName
  writeModule out output
  IO.println s!"Wrote {output}."

import Lean.Replay
import Lean.Util.FoldConsts
import Lean.CoreM

/-! Replay only the requested declaration and its transitive kernel dependencies
in an empty environment. This uses the installed Lean kernel. It is not an
independently implemented type checker. No tactic code from the imported
modules is run. Use with the private .olean parts available. -/
open Lean

abbrev Table := Std.HashMap Name ConstantInfo

partial def collectProof (env : Environment) (n : Name) : StateT Table IO Unit := do
  if (← get).contains n then return
  let some c := env.find? n | throw <| .userError s!"missing {n}"
  if c.isUnsafe || c.isPartial then throw <| .userError s!"unsafe or partial dependency {n}"
  if let .axiomInfo _ := c then
    IO.println s!"axiom {n}"
    unless [`propext, `Quot.sound, `Classical.choice].contains n do
      throw <| .userError s!"unexpected axiom {n}"
  modify fun t => t.insert n c
  if let .inductInfo i := c then
    for x in i.all do collectProof env x
  if let .quotInfo _ := c then collectProof env `Eq
  for x in c.getUsedConstantsAsSet do collectProof env x

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod :: names := args | throw <| .userError "pass a module and theorem names"
  if names.isEmpty then throw <| .userError "missing theorem names"
  Lean.withImportModules #[{module := mod.toName}] {} fun env => do
    let mut table : Table := {}
    for n in names do
      let some (.thmInfo _) := env.find? n.toName | throw <| .userError s!"not a theorem {n}"
      let (_, t) ← (collectProof env n.toName).run table
      table := t
      IO.println s!"closure through {n}: {table.size} declarations"
    (← IO.getStdout).flush
    let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay table
    for n in names do
      let some (.thmInfo _) := fresh.find? n.toName | throw <| .userError s!"missing replay {n}"
      IO.println s!"replayed {n}"


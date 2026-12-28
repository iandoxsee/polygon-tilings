import Lean

/-! Recheck the project's compiled declarations in an environment containing
only their external dependencies. Run with lake env lean --run Replay.lean. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut queue := #[`FirstPrimes]
  let mut seen : NameSet := {}
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut count := 0
  while !queue.isEmpty do
    let mod := queue.back!
    queue := queue.pop
    if seen.contains mod then continue
    seen := seen.insert mod
    let (data, _) ← readModuleData (← findOLean mod)
    for imp in data.imports do
      if (`FirstPrimes).isPrefixOf imp.module then
        queue := queue.push imp.module
      else if !deps.any (fun e => e.module == imp.module) then
        deps := deps.push imp
    for c in data.constants do
      if (c.isUnsafe || c.isPartial) && c.name.toString.endsWith "._unsafe_rec" then
        skipped := skipped + 1
        continue
      if c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"Unexpected unsafe or partial declaration {c.name}"
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Unexpected axiom {c.name}"
      decls := decls.insert c.name c
    count := count + 1
  IO.println s!"Excluded {skipped} compiler-generated unsafe recursion helpers"
  let base ← importModules deps {}
  let mut shared := 0
  for (n,c) in decls.toList do
    if let some orig := base.find? n then
      let sameKind := match orig, c with
        | .thmInfo _, .thmInfo _ => true
        | _, _ => false
      if !(orig.type == c.type) || !sameKind then
        throw <| IO.userError s!"Conflicting base declaration {n}"
      decls := decls.erase n
      shared := shared + 1
  IO.println s!"Reused {shared} same-name, same-type theorems already in dependencies"
  let key := `FirstPrimes.ExplicitComparison.target
  if base.contains key || !decls.contains key then
    throw <| IO.userError "Unexpected base or missing theorem"
  IO.println s!"Replaying {decls.size} declarations from {count} modules including the umbrella"
  let checked ← Lean.Environment.replay decls base
  for (n, _) in decls do
    if !checked.contains n then throw <| IO.userError s!"Missing declaration {n}"
  IO.println s!"Kernel replay passed, including {key}"

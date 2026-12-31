import Lean

/-! Recheck the project's compiled declarations in an environment containing
only their external dependencies. Adapted from working-notes/lean/Replay.lean.
Ian Doxsee used Astra 6.3 extensively. Run via verify_signed.sh. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let localMods : Array Name := #[`CyclotomicValuation, `LucasValuation, `SignedFactors, `FourierFilter, `Ramanujan, `OddSize, `LargeTwo, `LocalSplit, `GlobalSplit, `PoleCount, `PoleOffset, `SplitDegree, `SplitCutoff, `FiniteOdd, `OddPowerSum, `FiniteTwo, `OddRaw, `LiftProduct, `LiftDescent, `RawDescent, `SplitLucas, `SplitUniform, `LiftRows, `SplitFamilies, `CyclicExtraction, `LatticeDigit, `LatticeTransfer, `LatticeCompare, `LatticeLift, `LatticeBridge, `LatticeRows, `SplitReturn, `SampleCoefficient, `SampleSigns, `SampleComplete, `LatticeEnd, `SquareCriterion, `SquareRelations, `LatticeReal, `LatticeIdeal, `LatticePair, `LatticeTrace, `LatticeBuild, `SplitProduct, `SplitUnitary, `SplitFixed, `SplitArithmetic, `LatticeRoots, `LatticeRadical, `TransferRows, `SplitTest, `CyclicCoordinates, `BinaryCyclotomic, `CyclicReduction, `CyclicPackage, `CycloFixed, `CycloPlaces, `FourFamilies, `CheckFamilies, `GeneralData, `CyclicBroad, `CyclicCubic, `LatticeGauss, `GeneralFamilies, `CyclicPowers, `CyclicExamples, `GeneralPowers, `NegData, `NegCoeff, `HighData, `HighCoeff, `NegFactor, `HighFactor, `SplitBranch, `NegProduct, `HighProduct, `SignFactor, `PairBit, `PairedRows, `PairModel, `HighDigit, `HighDigitChecks, `HighDigitLimit, `SignedCompatible, `ShapeUnique, `SignedModels, `SignedCutoffs, `CheckSigned]
  let extra : Array Name := if args.contains "norm" then
    #[`NormMaps, `NormSquare, `NormTrace, `NormDigit, `NormCore, `NormRoot, `NormCenter, `NormLink, `NormInput, `NormEven, `NormSixteen, `CheckNorm] else #[]
  let localMods := localMods ++ extra
  let mut queue := localMods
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
      if (`FirstPrimes).isPrefixOf imp.module || localMods.contains imp.module then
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
  let key := `FirstPrimes.FourFamilies.all_four
  if base.contains key || !decls.contains key then
    throw <| IO.userError "Unexpected base or missing theorem"
  for target in [`FirstPrimes.CheckSigned.eventual, `FirstPrimes.CheckSigned.square_eventual,
      `FirstPrimes.HighDigit.negative_exception, `FirstPrimes.HighDigit.real_ratio,
      `FirstPrimes.HighDigit.every, `FirstPrimes.GeneralPowers.explicit, `FirstPrimes.GeneralFamilies.eventual,`FirstPrimes.GeneralFamilies.uniform,`FirstPrimes.FourFamilies.witness] do
    if base.contains target || !decls.contains target then
      throw <| IO.userError s!"Unexpected base or missing theorem {target}"
  if args.contains "norm" then
    for target in [`FirstPrimes.NormSixteen.signed, `FirstPrimes.NormSixteen.example_both] do
      if base.contains target || !decls.contains target then
        throw <| IO.userError s!"Missing norm theorem {target}"
  IO.println s!"Replaying {decls.size} declarations from {count} modules including the scope check"
  let checked ← Lean.Environment.replay decls base
  for (n, _) in decls do
    if !checked.contains n then throw <| IO.userError s!"Missing declaration {n}"
  IO.println s!"Kernel replay passed, including CheckSigned.eventual, CheckSigned.square_eventual and HighDigit.every"
  if args.contains "norm" then IO.println "Verified NormSixteen.signed and NormSixteen.example_both"

import RP.SF165LP.Termination
import Lean

open Lean Elab Command

/-- Check every declaration originating in each named imported module. -/
elab "#audit_modules " modules:ident,+ : command => do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  for moduleName in modules.getElems do
    let some index := env.getModuleIdx? moduleName.getId
      | throwErrorAt moduleName "audit: module not imported: {moduleName.getId}"
    let names := env.constants.fold (init := #[]) fun names name _ =>
      if env.getModuleIdxFor? name == some index then names.push name else names
    let mut errors := 0
    for name in names do
      let disallowed := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless disallowed.isEmpty do
        errors := errors + 1
        logError m!"audit rejected {name}: {disallowed.toList}"
    if errors == 0 then
      logInfo m!"audit accepted {moduleName.getId} ({names.size} declarations)"

#audit_modules RP.SF165LP.Base,
  RP.SF165LP.MatrixDefs,
  RP.SF165LP.MatrixReady,
  RP.SF165LP.Emit,
  RP.SF165LP.Mean,
  RP.SF165LP.Inputs,
  RP.SF165LP.MeanReady,
  RP.SF165LP.Produce,
  RP.SF165LP.SparFlow,
  RP.SF165LP.SparSize,
  RP.SF165LP.SparParts,
  RP.SF165LP.SparTree,
  RP.SF165LP.SparClean,
  RP.SF165LP.Sparse,
  RP.SF165LP.SparSystem,
  RP.SF165LP.EmitSpar,
  RP.SF165LP.Print,
  RP.SF165LP.Orders,
  RP.SF165LP.Pooling,
  RP.SF165LP.Terms,
  RP.SF165LP.Layers,
  RP.SF165LP.MeanBound,
  RP.SF165LP.Certified,
  RP.SF165LP.Compare,
  RP.SF165LP.MatrixKeys,
  RP.SF165LP.MatrixRows,
  RP.SF165LP.Matrix,
  RP.SF165LP.RealCut,
  RP.SF165LP.RealProjection,
  RP.SF165LP.Real,
  RP.SF165LP.Output,
  RP.SF165LP.SparColumns,
  RP.SF165LP.Quality,
  RP.SF165LP.Result,
  RP.SF165LP.SparLetters,
  RP.SF165LP.Termination

/- Check actual inferred types against the declarations. A full source
build is still needed: these checks use an already imported environment. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut seen := 0
  let mut checked := 0
  let mut thms := 0
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !m.toString.startsWith "RP.SF165LP." then continue
    for ci in env.header.moduleData[i]!.constants do
      if ci.isUnsafe then throwError "Unsafe {ci.name}"
      if ci.isPartial then
        unless ci.name.isInternal && ci.name.toString.endsWith "._unsafe_rec" do
          throwError "Unexpected partial declaration {ci.name}"
        IO.println s!"GENERATED {ci.name}"
        continue
      if let .axiomInfo .. := ci then throwError "New axiom {ci.name}"
      seen := seen+1
      if ci.isTheorem then thms := thms+1
      if let some t := ci.value? true then
        let .ok actual := Kernel.check env {} t | throwError "Failed on {ci.name}"
        unless Kernel.isDefEqGuarded env {} actual ci.type do
          throwError "Bad inferred type {ci.name}"
        checked := checked + 1
  IO.println s!"DECLARATIONS {seen} VALUES {checked} THEOREMS {thms}"

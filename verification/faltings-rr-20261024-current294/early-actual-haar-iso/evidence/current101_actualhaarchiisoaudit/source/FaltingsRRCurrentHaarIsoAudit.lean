import FaltingsRRActualHaarChiIsoTransport
import Lean
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
set_option pp.maxSteps 1000000
open Lean Elab Command
run_cmd do
  if (← getOptions).getBool `debug.skipKernelTC false then
    throwError "Kernel type checking must remain enabled"
  let ns := `ArithCoh.Faltings.RiemannRochConstruction
  let owner := `FaltingsRRActualHaarChiIsoTransport
  let names := [ns ++ `actualIsoPoint_sourceTop, ns ++ `actualIsoPoint_top,
    ns ++ `actualIsoPoint_dual, ns ++ `originalPointNormHaarChi_arithmeticIso,
    Lean.mkPrivateNameCore owner (ns ++ `actualIsoPointLambda_volume),
    Lean.mkPrivateNameCore owner (ns ++ `actualIsoReferenceChi)]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axs ← Lean.collectAxioms name
    logInfo m!"{name}: {axs}"
    unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      throwError "Nonstandard axiom in {name}: {axs}"

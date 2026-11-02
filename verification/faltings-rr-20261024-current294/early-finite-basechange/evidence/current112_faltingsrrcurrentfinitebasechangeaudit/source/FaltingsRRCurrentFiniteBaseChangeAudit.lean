import FaltingsRRActualFiniteCohomologyBaseChange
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
  let names : List Lean.Name := [ns ++ `originalFiniteH0BaseChange, ns ++ `originalFiniteH1BaseChange,
    ns ++ `originalFiniteH0BaseChange_naturality, ns ++ `originalFiniteH1BaseChange_naturality,
    Lean.mkPrivateNameCore `FaltingsRRActualFiniteCohomologyBaseChange (ns ++ `originalFiniteH1BaseChange_ker)]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axs ← Lean.collectAxioms name
    logInfo m!"{name}: {axs}"
    unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      throwError "Nonstandard axiom in {name}: {axs}"

import RequestProject.Faltings.OriginalInsertionHaarChiReadback
import Lean
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if (← getOptions).getBool `debug.skipKernelTC false then
    throwError "Kernel type checking must remain enabled"
  let owner := `RequestProject.Faltings.OriginalInsertionHaarChiReadback
  let ns := `ArithCoh.Faltings.RiemannRochConstruction
  for short in [`originalChiPlainVolume, `originalChiTorsionOrder, `originalChiPlainHaar,
      `originalChiPlainVolume_ne_zero, `originalChiTorsionOrder_ne_zero,
      `originalChiReferenceVolume, `originalReferenceHaarChi_unscaled] do
    let name := Lean.mkPrivateNameCore owner (ns ++ short)
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axs ← Lean.collectAxioms name
    logInfo m!"{name}: {axs}"
    unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      throwError "Nonstandard axiom in {name}: {axs}"

import FaltingsRRVerticalSignedStep

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedStepNorm,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedStepNorm_hom,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedStepNorm_pos,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPositivePacket_increment,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalNegativePacket_increment,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedPacket_increment,
    Lean.mkPrivateNameCore `FaltingsRRVerticalSignedStepCore `ArithCoh.Faltings.RiemannRochConstruction.verticalNativePacket_increment]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"

import FaltingsRRVerticalFixedPositiveHead

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open Lean Elab Command
run_cmd do
  let privateNorm := Lean.mkPrivateNameCore `FaltingsRRVerticalFixedPositiveNormNative
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalFixedPositiveHeadNorm_native
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.fixedHeadDeterminantEquiv_trans,
      privateNorm,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalFixedPositiveHeadHaarChi_increment] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "FIXED POSITIVE ORIGINAL DETERMINANT/NORM/CHI AUDIT COMPLETE"

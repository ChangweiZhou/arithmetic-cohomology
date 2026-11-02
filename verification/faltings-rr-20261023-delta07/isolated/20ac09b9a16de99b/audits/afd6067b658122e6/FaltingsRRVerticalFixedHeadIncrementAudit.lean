import FaltingsRRVerticalFixedHeadIncrement

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false

#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRFixedVerticalHeadNorm_readback
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadHaarPointMap_eq
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadHaarPointLambda_inverse_unit
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalNativeHeadNorm_eq_transported
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalNativeHeadHaarChi_increment

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.actualRRFixedVerticalHeadNorm_readback,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadHaarPointMap_eq,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadHaarPointLambda_inverse_unit,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalNativeHeadNorm_eq_transported,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalNativeHeadHaarChi_increment] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "FIXED NATIVE HEAD MAP/NORM/CHI AUDIT COMPLETE"

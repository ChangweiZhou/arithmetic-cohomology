import FaltingsRRVerticalHeadCoherence

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnitTail_assoc
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnitTail_unit
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedFactorTailIso
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerTailComplexIso_zero
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerTailComplexIso_succ
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalConsPullbackIso_eq_power
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPositiveNegativeCancellation
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPositiveNegativeCancellation_complex

open Lean Elab Command
run_cmd do
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnitTail_assoc,
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnitTail_unit,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedFactorTailIso,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerTailComplexIso_zero,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerTailComplexIso_succ,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalConsPullbackIso_eq_power,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPositiveNegativeCancellation,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPositiveNegativeCancellation_complex] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "ORIGINAL VERTICAL ASSOCIATOR/POWER/CANCELLATION AUDIT COMPLETE"

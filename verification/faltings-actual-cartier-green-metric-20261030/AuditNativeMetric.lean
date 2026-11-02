import FaltingsRRActualNativeArithmeticGreenMetric
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeGreenFrame_exists
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticPointIdeal_exists
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticGreenChart_exists
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticGreenCoefficient_exists
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticPointIdeal_exists
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticGreenCoefficient_exists
open Lean Meta Elab Command in
run_elab do
  let names := [``ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticPointIdeal_exists,
    ``ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticGreenCoefficient_exists]
  for n in names do
    let ci ← getConstInfo n
    forallTelescopeReducing ci.type fun xs out => do
      unless ← isProp out do throwError "Not a proposition: {n}"
      for x in xs do
        let d ← x.fvarId!.getDecl
        if ["hker","hJ","δ","rho","otherG","hmetric"].contains d.userName.toString then
          throwError "Unexpected supplied comparison parameter {d.userName}"
      if (out.find? (fun e => e.isConstOf ``ArithCoh.Faltings.RiemannRochConstruction.actualResidueAmbientEquation)).isNone then
        throwError "Missing SAME actual arithmetic Cartier lift: {n}"
      logInfo m!"PASS actual original Cartier lift;Prop;{xs.size}inputs;no kernel/J/derivation/freeweight/metric comparison premise:{n}"

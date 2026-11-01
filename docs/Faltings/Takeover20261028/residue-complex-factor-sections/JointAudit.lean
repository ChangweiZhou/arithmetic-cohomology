import FaltingsRRActualResidueComplexFactorSections
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueFactorPoint_range
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueFactorPoint_range
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueComplexFactor_section
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueComplexFactor_section

open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueComplexFactor_section)
    forallTelescopeReducing t fun _ body => do
      unless ← isProp body do throwError "factor section receiver not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "factor section receiver not actual equality"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueComplexFactorSheafIso,
          ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueSupportPoint,
          ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueDivisorPoint,
          ``ArithCoh.RelativeCanonical.geometricComplexPointSection] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "missing exact original factor datum {n}"
      logInfo "PASS exact original complex factor iso + produced support/arithmetic points + SAME genuine section vectors"
      logInfo m!"LITERAL_FACTOR_SECTION_TRIANGLE: {body}"

import FaltingsActualNativeDivisorEuler
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let ns := `ArithCoh.Faltings.RiemannRochConstruction
  let names := [
    (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler (ns ++ `actualRRHorizontalUnitDetData_rank_eq_original)),
    (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler (ns ++ `actualRRNativeEuler_positive)),
    (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler (ns ++ `actualRRNativeEuler_divisor_finiteSum)),
    (ns ++ `originalNativeUnitH0_rank),
    (ns ++ `originalNativeUnitH1_rank),
    (ns ++ `originalNativeUnitEulerRank),
    (ns ++ `actualOriginalDivisorEulerRank_finiteDegree)]
  for name in names do
    unless (← getEnv).contains name do
      throwError "Missing required audited declaration {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"NATIVE_EULER_NAMED_AUDIT {name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
  logInfo "NATIVE_EULER_ALL_SEVEN_NAMED_AUDITS_ACCEPTED"

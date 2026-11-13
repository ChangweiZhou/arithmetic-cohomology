import FaltingsActualNativeInfinityHaar
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let ns := `ArithCoh.Faltings.RiemannRochConstruction
  let names := [
    (Lean.mkPrivateNameCore `FaltingsActualNativeInfinityHaar (ns ++ `originalPointNormHaarChi_exp_rescale)),
    (Lean.mkPrivateNameCore `FaltingsActualNativeInfinityHaar (ns ++ `originalPointNormHaarChi_exp_rescale_at)),
    (ns ++ `actualOriginalDivisorEulerRank_finiteDegree),
    (ns ++ `actualOriginalDivisorHaarChi_infiniteRescale)]
  for name in names do
    unless (← getEnv).contains name do
      throwError "Missing required audited declaration {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"NATIVE_INFINITY_NAMED_AUDIT {name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
  logInfo "NATIVE_INFINITY_ALL_FOUR_NAMED_AUDITS_ACCEPTED"

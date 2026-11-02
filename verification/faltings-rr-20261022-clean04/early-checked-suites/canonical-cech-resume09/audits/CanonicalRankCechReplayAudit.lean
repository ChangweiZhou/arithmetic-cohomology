import RequestProject.BaseLinear.OKModel
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let names := [``ArithCoh.SheafCoh.cechD0ZR,
    ``ArithCoh.SheafCoh.cechH0_linearEquiv,
    ``ArithCoh.SheafCoh.cechH1_linearEquiv,
    ``ArithCoh.Curves.frameC0R,
    ``ArithCoh.Curves.flat_ΓR_of_flat,
    ``ArithCoh.Curves.cechComplexR_H0_torsionFree]
  for name in names do
    unless (← getEnv).contains name do
      throwError "Missing required audited declaration {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"CANONICAL_RANK_CECH_AUDIT {name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
  logInfo "CANONICAL_RANK_CECH_SIX_AUDITS_ACCEPTED"

import RequestProject.PNSerreDuality.LaurentTotalWindow
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let names := [``ArithCoh.PNSerre.localTotTraceMap_eq_totTraceMap,
    ``ArithCoh.PNSerre.dualCx_shortExact,
    ``ArithCoh.PNSerre.quasiIso_τ₂_of,
    ``ArithCoh.PNSerre.totTraceMap_step,
    ``ArithCoh.PNSerre.totTraceMap_quasiIso,
    ``ArithCoh.PNSerre.localTotTraceMap_quasiIso]
  for name in names do
    unless (← getEnv).contains name do
      throwError "Missing required audited declaration {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"CANONICAL_RANK_WINDOW_AUDIT {name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
  logInfo "CANONICAL_RANK_WINDOW_SIX_AUDITS_ACCEPTED"

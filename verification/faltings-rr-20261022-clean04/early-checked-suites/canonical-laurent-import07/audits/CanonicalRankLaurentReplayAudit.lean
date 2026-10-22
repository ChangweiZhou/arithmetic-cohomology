import RequestProject.PNSerreDuality.LaurentTotal
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let names := [``ArithCoh.PNSerre.GradedCx.complex,
    ``ArithCoh.PNSerre.laurentRetraction,
    ``ArithCoh.PNSerre.laurentTraceMap_quasiIso,
    ``ArithCoh.PNSerre.slotTraceMap_quasiIso,
    ``ArithCoh.PNSerre.totG, ``ArithCoh.PNSerre.totTraceMap]
  for name in names do
    unless (← getEnv).contains name do
      throwError "Missing required audited declaration {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"CANONICAL_RANK_LAURENT_AUDIT {name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
  logInfo "CANONICAL_RANK_LAURENT_SIX_AUDITS_ACCEPTED"

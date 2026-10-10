import RequestProject.Mumford.IntegralLinesOmegaSq
import RequestProject.Mumford.DelignePairingGeom
import RequestProject.Mumford.MumfordFiniteOrder
import RequestProject.Mumford.WeierstrassDiscriminant
import RequestProject.Mumford.MumfordTwoTorsion_TwoPrimary
import RequestProject.Moduli.DetCohomology
import RequestProject.Moduli.MumfordCanonical
import RequestProject.Moduli.MumfordRigidity
import RequestProject.Moduli.MumfordGlue_Triv

/-!
P7 provenance gate from the Claude report on codex/parshin-ramification.
All statements in these geometric input/model modules are checked for
compilation, declaration-level kernel checking and transitive logical
axioms. This is NOT a proof of their MUM-global conditional hypotheses,
actual arbitrary-line Deligne pairing, or a geometric DRR isometry.
Any missing assumption remains visible in the theorem type.
-/

open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_CLAUDE_EVIDENCE_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.IntegralLinesOmegaSq,
    `RequestProject.Mumford.DelignePairingGeom,
    `RequestProject.Mumford.MumfordFiniteOrder,
    `RequestProject.Mumford.WeierstrassDiscriminant,
    `RequestProject.Mumford.MumfordTwoTorsion_TwoPrimary,
    `RequestProject.Moduli.DetCohomology,
    `RequestProject.Moduli.MumfordCanonical,
    `RequestProject.Moduli.MumfordRigidity,
    `RequestProject.Moduli.MumfordGlue_Triv
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts := Array.replicate modules.size 0
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.allImportedModuleNames[idx.toNat]!
      for i in [:modules.size] do
        if moduleName == modules[i]! then
          unless (env.checked.get.find? name).isSome do
            throwError m!"DRR_CLAUDE_EVIDENCE_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_CLAUDE_EVIDENCE_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_CLAUDE_EVIDENCE_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_CLAUDE_EVIDENCE_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_CLAUDE_EVIDENCE_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_CLAUDE_EVIDENCE_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_CLAUDE_EVIDENCE_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_CLAUDE_EVIDENCE_KERNEL_PASSED"

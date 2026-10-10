import RequestProject.Parshin.StablePacketBridge

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "STABLE_PACKET_BRIDGE_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[`RequestProject.Parshin.StablePacketBridge.Frames, `RequestProject.Parshin.StablePacketBridge.Coordinates, `RequestProject.Parshin.StablePacketBridge.Limits, `RequestProject.Parshin.StablePacketBridge.Lattice, `RequestProject.Parshin.StablePacketBridge.Packet, `RequestProject.Parshin.StablePacketBridge.Residue]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts := Array.replicate modules.size 0
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.allImportedModuleNames[idx.toNat]!
      for i in [:modules.size] do
        if moduleName == modules[i]! then
          unless (env.checked.get.find? name).isSome do
            throwError m!"STABLE_PACKET_BRIDGE_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"STABLE_PACKET_BRIDGE_EMPTY_MODULE {modules[i]!}"
    logInfo m!"STABLE_PACKET_BRIDGE_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"STABLE_PACKET_BRIDGE_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"STABLE_PACKET_BRIDGE_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"STABLE_PACKET_BRIDGE_AXIOMS {state.axioms.toList}"
  logInfo m!"STABLE_PACKET_BRIDGE_TOTAL_DECLARATIONS {selected.size}"
  logInfo "STABLE_PACKET_BRIDGE_KERNEL_PASSED"

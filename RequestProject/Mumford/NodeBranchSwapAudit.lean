import RequestProject.Mumford.NodeBranchSwap
import Lean.Util.CollectAxioms
/-! Checks all public originating branch-swap declarations in one shared recursive
axiom traversal, rejecting any axiom outside the standard three. -/
open Lean Elab Command
run_cmd do
  let names : Array Name := #[
    `ArithCoh.Mumford.NodeBranchSwap.polynomialSwap,
    `ArithCoh.Mumford.NodeBranchSwap.polynomialSwap_equation,
    `ArithCoh.Mumford.NodeBranchSwap.nodeSwap,
    `ArithCoh.Mumford.NodeBranchSwap.nodeSwap_x,
    `ArithCoh.Mumford.NodeBranchSwap.nodeSwap_y,
    `ArithCoh.Mumford.NodeBranchSwap.conormalGenerator_swap_repr,
    `ArithCoh.Mumford.NodeBranchSwap.ambientDeterminant_swap,
    `ArithCoh.Mumford.NodeBranchSwap.kahlerSwap,
    `ArithCoh.Mumford.NodeBranchSwap.kahlerSwap_dx,
    `ArithCoh.Mumford.NodeBranchSwap.kahlerSwap_dy,
    `ArithCoh.Mumford.NodeBranchSwap.kahlerSwap_smul,
    `ArithCoh.Mumford.NodeBranchSwap.kahlerSwap_formsCoord,
    `ArithCoh.Mumford.NodeBranchSwap.omegaSwap,
    `ArithCoh.Mumford.NodeBranchSwap.omegaSwap_frame_coordinate,
    `ArithCoh.Mumford.NodeBranchSwap.nodeCanonicalMap_swap_coord,
    `ArithCoh.Mumford.NodeBranchSwap.nodeCanonicalMap_swap,
    `ArithCoh.Mumford.NodeBranchSwap.polynomialSwap_twice,
    `ArithCoh.Mumford.NodeBranchSwap.nodeSwap_twice,
    `ArithCoh.Mumford.NodeBranchSwap.kahlerSwap_twice,
    `ArithCoh.Mumford.NodeBranchSwap.omegaSwap_twice]
  let env ← getEnv
  for n in names do
    unless (env.checked.get.find? n).isSome do throwError "Missing checked declaration {n}"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  logInfo m!"Public originating declarations: {names.size}; axioms: {state.axioms}"
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do throwError "Unexpected axiom {a}"

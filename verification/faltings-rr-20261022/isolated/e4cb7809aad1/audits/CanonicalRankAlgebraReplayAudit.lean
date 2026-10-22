import RequestProject.BaseLinear.ProjectiveModel
import RequestProject.DRR.ReversedDual
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let names := [``ArithCoh.FiniteProjectiveModel.H0_equiv,
    ``ArithCoh.FiniteProjectiveModel.H1_equiv,
    ``ArithCoh.projective_of_finite_torsionFree_dedekind,
    ``ArithCoh.exists_finiteProjectiveModel,
    ``ArithCoh.DRR.dualD, ``ArithCoh.DRR.dualD_zero]
  for name in names do
    unless (← getEnv).contains name do
      throwError "Missing required audited declaration {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"CANONICAL_RANK_ALGEBRA_AUDIT {name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
  logInfo "CANONICAL_RANK_ALGEBRA_SIX_AUDITS_ACCEPTED"

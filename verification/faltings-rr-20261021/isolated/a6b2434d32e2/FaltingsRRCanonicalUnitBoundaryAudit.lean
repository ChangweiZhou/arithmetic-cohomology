import FaltingsRRCanonicalUnitBoundary
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  for name in [
      ``ArithCoh.Faltings.RiemannRochConstruction.canonicalProduct_c_unit,
      ``ArithCoh.Faltings.RiemannRochConstruction.canonicalProduct_q_unit] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"

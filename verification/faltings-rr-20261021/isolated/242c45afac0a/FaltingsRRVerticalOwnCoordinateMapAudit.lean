import FaltingsRRVerticalOwnCoordinateMap
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
open Lean Elab Command
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "OWN MAP AUDIT: imported exact source artifact"
  err.flush
  let name := Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateMap
    `ArithCoh.Faltings.RiemannRochConstruction.verticalOwnMixedEquiv_eq
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in original mixed map: {axioms}"
  err.putStrLn "OWN MAP AUDIT: original mixed map audit complete"
  err.flush

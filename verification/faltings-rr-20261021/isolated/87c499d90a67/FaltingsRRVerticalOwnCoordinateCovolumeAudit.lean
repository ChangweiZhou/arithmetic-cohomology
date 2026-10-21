import FaltingsRRVerticalOwnCoordinateCovolume
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
open Lean Elab Command
run_cmd do
  let err ← IO.getStderr
  for suffix in [`verticalOwnImage_covolume, `verticalOwnImage_eq_coherent0, `verticalOwnImage_eq_coherent1] do
    let name := Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateCovolume
      (`ArithCoh.Faltings.RiemannRochConstruction ++ suffix)
    err.putStrLn s!"OWN COV AUDIT: {suffix}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original volume application: {axioms}"
  err.putStrLn "OWN COV AUDIT: all exact applications complete"
  err.flush

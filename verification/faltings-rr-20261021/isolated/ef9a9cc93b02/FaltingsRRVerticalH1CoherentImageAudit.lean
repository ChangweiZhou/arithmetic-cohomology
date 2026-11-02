import FaltingsRRVerticalH1CoherentImage
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let n := Lean.mkPrivateNameCore `FaltingsRRVerticalH1CoherentImage `ArithCoh.Faltings.RiemannRochConstruction.verticalOriginalH1_coherent_image
  let axs ← Lean.collectAxioms n
  logInfo m!"{n}: {axs}"
  unless axs.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axioms"

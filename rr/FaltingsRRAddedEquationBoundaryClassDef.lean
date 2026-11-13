import FaltingsRRAddedEquationProjection
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B] {n : ℕ} (F : Fin (n + 1) → B)
  (hF : RegularEquationFamily (n + 1) F)

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED_BOUNDARY: before inferred first-row class"
  h.flush
/-- The SAME actual first-row class, with inferred endpoint to avoid a repeated
expansion of the recursive syzygy target. -/
def appendedBoundaryClass :=
  (equationResolutionRow_shortExact F hF 0).extClass.comp
    (Ext.mk₀ (syzygyProjection F hF 0)) (add_zero 1)

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED_BOUNDARY: actual first-row class completed"
  h.flush

end ArithCoh.Faltings.RRExtraEquation

open Lean Elab Command
run_cmd do
  for name in [
    ``ArithCoh.Faltings.RRExtraEquation.appendedBoundaryClass] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"

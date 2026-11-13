import FaltingsRRAddedEquationBoundaryClassDef
import FaltingsRRAddedEquationCartierRowMap
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B] {n : ℕ} (F : Fin (n + 1) → B)
  (hF : RegularEquationFamily (n + 1) F)
/-- No cone homotopy: this is the existing Ext class naturality on that row. -/
theorem appendedBoundaryClass_eq_cartier :
    appendedBoundaryClass F hF = (cartierRow_shortExact F hF).extClass := by
  run_tac do
    let h ← IO.getStderr
    h.putStrLn "ADDED_BOUNDARY: actual class equality statement elaborated"
    h.flush
  exact (ArithCoh.SheafCoh.extClass_naturality
    (equationResolutionRow_shortExact F hF 0)
    (cartierRow_shortExact F hF) (cartierBoundaryRowMap F hF)).trans
      (Ext.mk₀_id_comp _)

end ArithCoh.Faltings.RRExtraEquation

open Lean Elab Command
run_cmd do
  for name in [
    ``ArithCoh.Faltings.RRExtraEquation.appendedBoundaryClass_eq_cartier] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"

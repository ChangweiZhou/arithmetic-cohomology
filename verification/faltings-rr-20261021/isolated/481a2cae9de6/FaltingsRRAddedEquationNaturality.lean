import FaltingsRRAddedEquationCartierClass
import FaltingsRRAddedEquationResolutionRowMap
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B] {n : ℕ} (F : Fin (n + 1) → B)
  (hF : RegularEquationFamily (n + 1) F)

/-- This is the existing actual row naturality, with the literal signed projections. -/
theorem appendedResolutionRow_ext_naturality (q : ℕ) :
    (equationResolutionRow_shortExact F hF (q + 1)).extClass.comp
        (Ext.mk₀ (syzygyProjection F hF (q + 1))) (add_zero 1) =
      (Ext.mk₀ (syzygyProjection F hF q)).comp
        (equationResolutionRow_shortExact (oldEquations F) hF.1 q).extClass
        (zero_add 1) := by
  exact ArithCoh.SheafCoh.extClass_naturality
    (equationResolutionRow_shortExact F hF (q + 1))
    (equationResolutionRow_shortExact (oldEquations F) hF.1 q)
    (resolutionRowMap F hF q)

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED_BOUNDARY: actual Ext row naturality passed"
  h.flush

/-- Iteration through the actual rows; the base case uses Ext's actual unit law. -/
theorem appendedExtension_naturality (q : ℕ) :
    (equationExtension F hF (q + 1)).comp
        (Ext.mk₀ (syzygyProjection F hF q)) (add_zero (q + 1)) =
      (appendedBoundaryClass F hF).comp
        (equationExtension (oldEquations F) hF.1 q) (by omega) := by
  induction q with
  | zero =>
    simp only [equationExtension, Ext.mk₀_id_comp, Ext.comp_mk₀_id,
      appendedBoundaryClass]
  | succ q ih =>
    rw [equationExtension, Ext.comp_assoc_of_third_deg_zero,
      appendedResolutionRow_ext_naturality F hF q,
      ← Ext.comp_assoc_of_second_deg_zero, ih]
    exact Ext.comp_assoc _ _ _ _ _ (by omega)

end ArithCoh.Faltings.RRExtraEquation

open Lean Elab Command
run_cmd do
  for name in [
    ``ArithCoh.Faltings.RRExtraEquation.appendedResolutionRow_ext_naturality,
    ``ArithCoh.Faltings.RRExtraEquation.appendedExtension_naturality] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"

import FaltingsRRAddedEquationProjection
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B] {n : ℕ} (F : Fin (n + 1) → B)
  (hF : RegularEquationFamily (n + 1) F)
/-- Each retained appended row maps to the preceding original row. -/
def resolutionRowMap (q : ℕ) :
    equationResolutionRow F (q + 1) ⟶
      equationResolutionRow (oldEquations F) q where
  τ₁ := syzygyProjection F hF (q + 1)
  τ₂ := ModuleCat.ofHom (signedProjection (B := B) (n := n) q)
  τ₃ := syzygyProjection F hF q
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    cases q with
    | zero =>
      change equationAugmentation (oldEquations F) ((-1 : B)^0 • x.2) =
        boundaryToOldQuotient F hF ((equationDifferential F 0).rangeRestrict x)
      simpa only [pow_zero, one_smul] using
        (boundaryToOldQuotient_boundary F hF x.1 x.2).symm
    | succ q =>
      apply Subtype.ext
      exact LinearMap.congr_fun (signedProjection_differential F q) x

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED_BOUNDARY: row morphism completed"
  h.flush

end ArithCoh.Faltings.RRExtraEquation

open Lean Elab Command
run_cmd do
  for name in [
    ``ArithCoh.Faltings.RRExtraEquation.resolutionRowMap] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"

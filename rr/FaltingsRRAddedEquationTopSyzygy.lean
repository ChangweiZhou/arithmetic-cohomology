import FaltingsRRAddedEquationTopCochain
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B]
variable {k : ℕ} (F : Fin (k + 2) → B) (hF : RegularEquationFamily (k + 2) F)
/-- The final retained image map is the actual signed top projection under
both actual top-differential equivalences. -/
theorem topImage_projection (x : EquationTerm B (k + 2) (k + 2)) :
    syzygyProjection F hF (k + 1) (equationTopImageEquiv F hF x) =
      equationTopImageEquiv (oldEquations F) hF.1
        (signedProjection (B := B) (n := k + 1) (k + 1) x) := by
  apply Subtype.ext
  change (-1 : B)^k • (equationDifferential F (k + 1) x).2 =
    equationDifferential (oldEquations F) k
      (signedProjection (B := B) (n := k + 1) (k + 1) x)
  exact (LinearMap.congr_fun (signedProjection_differential F k) x).symm

/-- The actual top cochain after the syzygy map is the signed second
projection computed above, not an independently chosen representative. -/
theorem topSyzygyHom_projection
    (φ : EquationHomTerm B (k + 1) (k + 1)) :
    syzygyProjection F hF (k + 1) ≫
        equationTopSyzygyHomEquiv (oldEquations F) hF.1 φ =
      equationTopSyzygyHomEquiv F hF
        (φ.comp (signedProjection (B := B) (n := k + 1) (k + 1))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change φ ((equationTopImageEquiv (oldEquations F) hF.1).symm
    (syzygyProjection F hF (k + 1) z)) =
      φ (signedProjection (B := B) (n := k + 1) (k + 1)
        ((equationTopImageEquiv F hF).symm z))
  obtain ⟨x,rfl⟩ := (equationTopImageEquiv F hF).surjective z
  rw [topImage_projection, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]


end ArithCoh.Faltings.RRExtraEquation
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RRExtraEquation.topImage_projection,
    ``ArithCoh.Faltings.RRExtraEquation.topSyzygyHom_projection] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"

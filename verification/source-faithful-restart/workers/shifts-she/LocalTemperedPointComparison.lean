import LocalTemperedNativePoint
import ActualOriginalThetaResiduePaths

/-!
# The rational tempered action restricts to the original residue-point action

The new full-GK action on the actual rational-point tempered fibre has the
same finite-etale restriction as the previously constructed original
residue evaluation action. Transport along the original FINITE-ETALE path
therefore gives the existing etaleDecomposition, with no new comparison map.

This does NOT construct a path between tempered fibre functors. In particular
transport below occurs after pointComparison, and provides no section of the
generic tempered group or proof of tempered arithmetic surjectivity.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalTemperedPointComparison
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueFibres
open ActualOriginalThetaResiduePaths ActualOriginalThetaResidueConstruction
open LocalTemperedNativePoint

variable (h27 : AffOrbicurve.CanLift27.{0})
variable (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D)
variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)
variable (S : OriginalPointResidue h27 D w htwo hw z j)

/-- Equality on EVERY actual finite-etale cover, including its full native
Galois action on field values. No anonymous replacement action is used. -/
theorem pointComparison_evaluationAction (sigma : GK h27 D w) :
    pointComparison h27 D w (nativeEvaluation h27 D w htwo hw z j S)
      (pointAction h27 D w (nativeEvaluation h27 D w htwo hw z j S) sigma) =
        evaluationAction h27 D w htwo hw z j S sigma := by
  letI := pointClosureAlgebra h27 D w (nativeEvaluation h27 D w htwo hw z j S)
  rw [pointComparison_action]
  apply FibreAut.ext
  intro X t
  apply AlgHom.ext
  intro x
  rfl

/-- The actual comparison square commutes as a homomorphism, rather than
only at isolated cover points. -/
theorem pointComparison_comp_action :
    (pointComparison h27 D w (nativeEvaluation h27 D w htwo hw z j S)).comp
      (pointAction h27 D w (nativeEvaluation h27 D w htwo hw z j S)) =
        evaluationAction h27 D w htwo hw z j S :=
  MonoidHom.ext (pointComparison_evaluationAction h27 D w htwo hw z j S)

/-- After the ORIGINAL finite-etale path, this same action yields exactly
the existing generic etale decomposition homomorphism. The path is not
silently promoted to a tempered path. -/
theorem pointComparison_pathTransport
    (gamma : GeometricPath h27 D w htwo hw z j S)
    (sigma : GK h27 D w) :
    nativeComparison h27 D w
      (pathTransport h27 D w htwo hw z j S gamma
        (pointComparison h27 D w (nativeEvaluation h27 D w htwo hw z j S)
          (pointAction h27 D w (nativeEvaluation h27 D w htwo hw z j S) sigma))) =
      etaleDecomposition h27 D w htwo hw z j S gamma sigma := by
  rw [pointComparison_evaluationAction]
  rfl

/-- Specialization to the source's now CONSTRUCTED original residue, with
no arbitrary evaluation map or residue-existence premise. -/
theorem originalPointComparison_action (sigma : GK h27 D w) :
    pointComparison h27 D w
      (nativeEvaluation h27 D w htwo hw z j
        (originalPointResidue h27 D w htwo hw z j))
      (originalPointAction h27 D w htwo hw z j sigma) =
        evaluationAction h27 D w htwo hw z j
          (originalPointResidue h27 D w htwo hw z j) sigma :=
  pointComparison_evaluationAction h27 D w htwo hw z j _ sigma

end Iut.SourceFaithful.LocalTemperedPointComparison

#print axioms Iut.SourceFaithful.LocalTemperedPointComparison.pointComparison_evaluationAction
#print axioms Iut.SourceFaithful.LocalTemperedPointComparison.pointComparison_comp_action
#print axioms Iut.SourceFaithful.LocalTemperedPointComparison.pointComparison_pathTransport
#print axioms Iut.SourceFaithful.LocalTemperedPointComparison.originalPointComparison_action

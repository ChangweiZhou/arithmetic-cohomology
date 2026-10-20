import SourceThetaDataCarrier
import ActualThetaNativeEvaluationBinding
import ActualThetaConstantRestrictionData

/-!
# Exact ordinary native-constant criterion for the REAL source point path

This is the actual arithmetic projection/basepoint square, not a theta
comparison. A bare natural isomorphism of the real all-cover fiber functors
need not preserve the chosen embedding of algebraic constants. The two
lemmas identify the EXACT missing ordinary point/path compatibility in terms
of true prequotient function-field automorphisms and the retained native
constant embedding. Neither that compatibility nor a marked path's existence
is assumed as a universal fact. No wrapper or new group action is introduced.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaSourceArithmetic
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualThetaNativeEvaluationBinding ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open ActualInitialThetaGaussianPilot
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D) (A : ConstantRestrictionData h27 D w)
variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)
variable (S : OriginalPointResidue h27 D w htwo hw z j)
variable (gamma : GeometricPath h27 D w htwo hw z j S)

/-- True constant-cover/basepoint action derives the arithmetic section square.
`lift` consists of ACTUAL original prequotient curve automorphisms over the
actual residue/path-derived decomposition; no independent GK->Pi is used. -/
theorem arithmetic_square_of_native_constants
    (lift : GK h27 D w → CurveGalois h27 D w)
    (hlift : ∀ sigma, curveQuotient h27 D w (lift sigma) =
      etaleDecomposition h27 D w htwo hw z j S gamma sigma)
    (hconstants : ∀ (sigma : GK h27 D w)
        (a : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)),
      curveAction h27 D w (lift sigma) ((A.constants h27 D w) a) =
        (A.constants h27 D w) (galoisAction h27 D w sigma a)) :
    (A.etaleProjection h27 D w).comp
      (etaleDecomposition h27 D w htwo hw z j S gamma) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro sigma
  apply AlgEquiv.ext
  intro a
  apply (A.constants h27 D w).injective
  change (A.constants h27 D w)
    (galoisAction h27 D w
      (A.etaleProjection h27 D w
        (etaleDecomposition h27 D w htwo hw z j S gamma sigma)) a) =
    (A.constants h27 D w) (galoisAction h27 D w sigma a)
  rw [← hlift sigma]
  exact (A.restriction h27 D w (lift sigma) a).trans (hconstants sigma a)

/-- Conversely the arithmetic square forces precisely that same native
constant action on EVERY true prequotient lift of the decomposition. -/
theorem native_constants_of_arithmetic_square
    (lift : GK h27 D w → CurveGalois h27 D w)
    (hlift : ∀ sigma, curveQuotient h27 D w (lift sigma) =
      etaleDecomposition h27 D w htwo hw z j S gamma sigma)
    (hsquare : (A.etaleProjection h27 D w).comp
      (etaleDecomposition h27 D w htwo hw z j S gamma) = MonoidHom.id _) :
    ∀ (sigma : GK h27 D w)
      (a : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)),
      curveAction h27 D w (lift sigma) ((A.constants h27 D w) a) =
        (A.constants h27 D w) (galoisAction h27 D w sigma a) := by
  intro sigma a
  rw [← A.restriction h27 D w (lift sigma) a,hlift sigma]
  have hs := congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) hsquare
  exact congrArg (fun g : GK h27 D w =>
    (A.constants h27 D w) (galoisAction h27 D w g a)) hs

end Iut.SourceFaithful.ActualOriginalThetaSourceArithmetic

-- Exhaustive scoped named declaration audit.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceArithmetic.arithmetic_square_of_native_constants
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceArithmetic.native_constants_of_arithmetic_square

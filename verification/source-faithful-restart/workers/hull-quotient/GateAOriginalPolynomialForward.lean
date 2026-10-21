import GateANodePolynomialForward
import LocalSourceBindingFormalThetaDomain
/-! The literal generic polynomial identity specialized to the original
native integer ring, original parameter, and original node polynomial map. -/
noncomputable section
open AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAOriginalPolynomialForward
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain ActualQuadraticThetaDivisor
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

theorem nodePolynomial_forward :
    (overlapQuotHom (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (maximalIdeal_fg D w)).comp (nodePolynomialMap D w htwo hw) =
    (algebraMap (LaurentPolynomial (Integers D w))
      (RestrictedLaurentSeries (Integers D w) (maximalIdeal D w))).comp
      (forward D w htwo hw) :=
  GateANodePolynomialForward.nodePolynomial_forward
    (Integers D w) (maximalIdeal D w) (parameter D w htwo hw) (maximalIdeal_fg D w)
end Iut.SourceFaithful.GateAOriginalPolynomialForward
#print axioms Iut.SourceFaithful.GateAOriginalPolynomialForward.nodePolynomial_forward

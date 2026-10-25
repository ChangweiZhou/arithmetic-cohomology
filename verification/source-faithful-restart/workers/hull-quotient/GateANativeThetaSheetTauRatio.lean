import GateANativeThetaSheetDoubleRoot
import ActualQuadraticThetaDivisor
import GateANodePolynomialForward
import GateANodePolynomialBackward

/-!
The local tautological coordinate and the ORIGINAL vertical divisor coefficient
have the SAME T² transition. Their cross-multiplied normalized ratios therefore
agree in the actual overlap root ring, without claiming the divisor coefficient
is a unit on a whole formal node or descending to a finite affine cover.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANativeThetaSheetTauRatio
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateACuspRootAlgebra GateANodeCuspTheta GateANodePolynomialBackward
open GateANativeThetaSheetDoubleRoot
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- Literal original vertical coefficient in the actual completed node ring. -/
def tauCoeff (i : ℤ) : annulusAlgebra (Integers D w) (maximalIdeal D w) (parameter D w htwo hw) :=
  GateANodePolynomialForward.nodePolynomialMap (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) (ActualQuadraticThetaDivisor.localEquation D w htwo hw i)

/-- The actual original tau coefficient has the same T² transition as the doubled
N-root coordinate, proved by transporting the checked polynomial identity. -/
theorem tauCoeff_transition (i : ℤ) :
    overlapQuotHom (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
        (IsNoetherian.noetherian _) (tauCoeff D w htwo hw i) =
      (doubledOverlapUnit (Integers D w) (maximalIdeal D w) :
        RestrictedLaurentSeries (Integers D w) (maximalIdeal D w)) *
        backwardMap (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
          (IsNoetherian.noetherian _) (tauCoeff D w htwo hw (i+1)) := by
  let f := algebraMap (LaurentPolynomial (Integers D w))
    (RestrictedLaurentSeries (Integers D w) (maximalIdeal D w))
  have hforward : GateANodePolynomialForward.forward (Integers D w) (parameter D w htwo hw) =
      ActualQuadraticThetaDivisor.forward D w htwo hw := rfl
  have hbackward : GateANodePolynomialBackward.backward (Integers D w) (parameter D w htwo hw) =
      ActualQuadraticThetaDivisor.backward D w htwo hw := rfl
  have hf := RingHom.congr_fun (GateANodePolynomialForward.nodePolynomial_forward
    (Integers D w) (maximalIdeal D w) (parameter D w htwo hw) (IsNoetherian.noetherian _))
    (ActualQuadraticThetaDivisor.localEquation D w htwo hw i)
  have hb := RingHom.congr_fun (GateANodePolynomialBackward.nodePolynomial_backward
    (Integers D w) (maximalIdeal D w) (parameter D w htwo hw) (IsNoetherian.noetherian _))
    (ActualQuadraticThetaDivisor.localEquation D w htwo hw (i+1))
  simp only [RingHom.comp_apply, hforward] at hf
  simp only [RingHom.comp_apply, hbackward] at hb
  have hT : f (LaurentPolynomial.T 2) =
      (doubledOverlapUnit (Integers D w) (maximalIdeal D w) :
        RestrictedLaurentSeries (Integers D w) (maximalIdeal D w)) := by
    change f (LaurentPolynomial.T 2) = (f (LaurentPolynomial.T 1))^2
    rw [← map_pow, LaurentPolynomial.T_pow]
    simp
  have hp := congrArg f (ActualQuadraticThetaDivisor.adjacent_transition D w htwo hw i)
  have hm := map_mul f (LaurentPolynomial.T 2)
    (ActualQuadraticThetaDivisor.backward D w htwo hw
      (ActualQuadraticThetaDivisor.localEquation D w htwo hw (i+1)))
  have hlast := congrArg₂
    (fun (x y : RestrictedLaurentSeries (Integers D w) (maximalIdeal D w)) => x*y)
    hT (Eq.symm hb)
  exact hf.trans ((hp.trans hm).trans hlast)

variable {N : ℕ} (hN : 0 < N)

/-- Actual overlap compatibility of the signed reciprocal normalization tau/xi,
stated without inverting a vertical coefficient on an entire formal node.
It retains the original sheet coordinates; it is not a finite rational function. -/
theorem signed_reciprocal_cross (i : ℤ) :
    doubledForward (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
        (parameter_mem D w htwo hw) hN i (AdjoinRoot.root _) *
      AdjoinRoot.of _
        (backwardMap (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
          (IsNoetherian.noetherian _) (tauCoeff D w htwo hw (i+1))) =
    doubledBackward (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
        (parameter_mem D w htwo hw) hN i (AdjoinRoot.root _) *
      AdjoinRoot.of _
        (overlapQuotHom (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
          (IsNoetherian.noetherian _) (tauCoeff D w htwo hw i)) := by
  have hcross : ∀ {S : Type u} [CommRing S] (a b c d v : S),
      a = v*b → c = v*d → a*d = b*c := by
    intro S _ a b c d v ha hc
    rw [ha, hc]
    ring
  let p : Polynomial (RestrictedLaurentSeries (Integers D w) (maximalIdeal D w)) :=
    Polynomial.X^N - Polynomial.C
      (overlapQuotHom (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
        (IsNoetherian.noetherian _)
        (doubledCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
          (parameter_mem D w htwo hw) hN i))
  have hroot := doubled_root_relation (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) (parameter_mem D w htwo hw) hN i
  have htau := (congrArg (AdjoinRoot.of p) (tauCoeff_transition D w htwo hw i)).trans
    (map_mul (AdjoinRoot.of p) _ _)
  exact hcross _ _ _ _ _ hroot htau

end Iut.SourceFaithful.GateANativeThetaSheetTauRatio
#print axioms Iut.SourceFaithful.GateANativeThetaSheetTauRatio.tauCoeff
#print axioms Iut.SourceFaithful.GateANativeThetaSheetTauRatio.tauCoeff_transition

#print axioms Iut.SourceFaithful.GateANativeThetaSheetTauRatio.signed_reciprocal_cross

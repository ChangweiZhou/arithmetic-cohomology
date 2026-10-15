import RequestProject.Parshin.AbsoluteBudgetCorestriction.NormParity
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Actual
open Squares
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
  [Algebra K L] [FiniteDimensional K L]

/-- Compose the retained inventory scalar with the ACTUAL parameter-cover
square witness and Algebra.norm. The field-norm resultant calculation and the
identification of the chosen labelled field remain explicit inputs. -/
theorem reconstruction_norm_class (q i : L) (k v u : K)
    (hi : i^2 = -1)
    (hr : PolarizationSwitch.Reconstruction.cluster q ≠ 0)
    (hj : PolarizationSwitch.Reconstruction.jpoly q ≠ 0)
    (hh : DivisorCuspEscape.ParameterCertificates.h q ≠ 0)
    (hp : DivisorCuspEscape.ParameterCertificates.p q ≠ 0)
    (hN : DivisorCuspEscape.ParameterCertificates.N q ≠ 0)
    (hD : DivisorCuspEscape.ParameterCertificates.D q ≠ 0)
    (hcover : (DivisorCuspEscape.ParameterCertificates.N q)^2=
      (algebraMap K L k)^2*DivisorCuspEscape.ParameterCertificates.D q)
    (hSigma : PolarizationSwitch.Reconstruction.inventoryScalar q i ≠ 0)
    (hU : U q (algebraMap K L k) ≠ 0)
    (hu : u ≠ 0) (hk0 : k ≠ 0) (hk : k=v/u) (hc : k^4-432 ≠ 0)
    (hnorm : Algebra.norm K (ratio q)=normExpression k) :
    Corestriction.SameSquareClass
      (Algebra.norm K (PolarizationSwitch.Reconstruction.inventoryScalar q i))
      (-(v^4-432*u^4)*Bhom v u) := by
  have hs := retained_scalar_square q i hi hr hj hh
  have hZ : PolarizationSwitch.Reconstruction.squareWitness q i ≠ 0 := by
    intro hz
    rw [hz,pow_two,mul_zero,mul_zero] at hs
    exact hSigma hs
  apply Corestriction.actual_norm_class
    (PolarizationSwitch.Reconstruction.inventoryScalar q i) (ratio q) (R0 q)
    (PolarizationSwitch.Reconstruction.squareWitness q i) (U q (algebraMap K L k))
    k v u hSigma hZ hU hu hk0 hs ?_ hk hc hnorm
  exact ratio_square q (algebraMap K L k) hN hD hp hh hcover
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Actual

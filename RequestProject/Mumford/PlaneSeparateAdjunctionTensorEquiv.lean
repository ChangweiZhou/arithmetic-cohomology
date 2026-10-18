module

public import RequestProject.Mumford.PlaneSeparateAdjunctionTensor

/-!
# Invertibility of the original plane adjunction tensor transport

Previous CP2 source constructs `tensorTransport` on the *actual* determinant
⊗ normal-dual module of the two distinct presentations `F` and `w*F`.
This file constructs its inverse from the existing actual tensor frames and
the inverse of the existing `quotientIdentification` algebra equivalence.
Both inverse laws, semilinearity and the inverse original adjunction square
are derived. No Mumford comparison datum or target-shaped isomorphism is
assumed. Kernel compilation and #print axioms remain outstanding.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Mumford.PlaneSeparateAdjunctionTensorEquiv

open PlaneSmoothResidue PlaneResidueNaturality
open PlanePresentationUnitComparison PlaneSeparateAdjunctionTransport
open PlaneSeparateAdjunctionTensor PrincipalConormalFrame
open scoped TensorProduct

variable (R : Type*) [CommRing R]
variable (F : Ambient R) (w : (Ambient R)ˣ)

abbrev newEquation := rescaledEquation R F w
abbrev oldA := PlaneRing R F
abbrev newA := PlaneRing R (newEquation R F w)

abbrev ActualInput (H : Ambient R) :=
  PlaneResidueNaturality.AmbientDeterminant R H ⊗[PlaneRing R H]
    Module.Dual (PlaneRing R H) (EquationIdeal H).Cotangent

/-- The inverse of the earlier actual full-tensor transport, constructed
from the ORIGINAL inputFrame and the genuine inverse quotient algebra map. -/
def tensorTransportInverse
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (z : ActualInput R F) : ActualInput R (newEquation R F w) :=
  (inputFrame R (newEquation R F w)
    (rescaledRegular R F w hF)).symm
      ((quotientIdentification R F w).symm
        ((quotientUnit R F w : oldA R F) * inputFrame R F hF z))

/-- Coordinate formula of the inverse on the ORIGINAL tensor module. -/
theorem tensorTransportInverse_frame
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (z : ActualInput R F) :
    inputFrame R (newEquation R F w) (rescaledRegular R F w hF)
      (tensorTransportInverse R F w hF z) =
      (quotientIdentification R F w).symm
        ((quotientUnit R F w : oldA R F) * inputFrame R F hF z) := by
  simp only [tensorTransportInverse, LinearEquiv.apply_symm_apply]

/-- Transport then inverse is the identity on the whole OLD tensor module. -/
theorem tensorTransport_inverse_right
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (z : ActualInput R F) :
    tensorTransport R F w hF
      (tensorTransportInverse R F w hF z) = z := by
  apply (inputFrame R F hF).injective
  rw [tensorTransport_frame, tensorTransportInverse_frame]
  rw [(quotientIdentification R F w).apply_symm_apply]
  change (↑((quotientUnit R F w)⁻¹) : oldA R F) *
      ((quotientUnit R F w : oldA R F) * inputFrame R F hF z) =
      inputFrame R F hF z
  rw [← mul_assoc, (quotientUnit R F w).inv_mul, one_mul]

/-- Inverse then transport is the identity on the whole NEW tensor module. -/
theorem tensorTransport_inverse_left
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (z : ActualInput R (newEquation R F w)) :
    tensorTransportInverse R F w hF (tensorTransport R F w hF z) = z := by
  apply (inputFrame R (newEquation R F w)
    (rescaledRegular R F w hF)).injective
  rw [tensorTransportInverse_frame, tensorTransport_frame]
  change (quotientIdentification R F w).symm
      ((quotientUnit R F w : oldA R F) *
       ((↑((quotientUnit R F w)⁻¹) : oldA R F) *
        quotientIdentification R F w (inputFrame R (newEquation R F w)
          (rescaledRegular R F w hF) z))) =
    inputFrame R (newEquation R F w)
      (rescaledRegular R F w hF) z
  rw [← mul_assoc, (quotientUnit R F w).mul_inv, one_mul]
  exact (quotientIdentification R F w).symm_apply_apply _

/-- The original tensor transport is an ACTUAL additive equivalence;
its inverse is constructed, not supplied as an existence premise. -/
def tensorTransportAddEquiv
    (hF : F ∈ nonZeroDivisors (Ambient R)) :
    ActualInput R (newEquation R F w) ≃+ ActualInput R F where
  toFun := tensorTransport R F w hF
  invFun := tensorTransportInverse R F w hF
  left_inv := tensorTransport_inverse_left R F w hF
  right_inv := tensorTransport_inverse_right R F w hF
  map_add' := tensorTransport_add R F w hF

/-- This genuine equivalence is semilinear over the already constructed
`quotientIdentification` map of ORIGINAL hypersurface rings. -/
theorem tensorTransportAddEquiv_smul
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (a : newA R F w)
    (z : ActualInput R (newEquation R F w)) :
    tensorTransportAddEquiv R F w hF (a • z) =
      quotientIdentification R F w a • tensorTransportAddEquiv R F w hF z :=
  tensorTransport_smul R F w hF a z

/-- The inverse obeys the reverse semilinearity dictated by q⁻¹. -/
theorem tensorTransportInverse_smul
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (a : oldA R F) (z : ActualInput R F) :
    tensorTransportInverse R F w hF (a • z) =
      (quotientIdentification R F w).symm a • tensorTransportInverse R F w hF z := by
  apply (inputFrame R (newEquation R F w)
    (rescaledRegular R F w hF)).injective
  simp only [tensorTransportInverse_frame, LinearEquiv.map_smul, smul_eq_mul]
  change (quotientIdentification R F w).symm
      ((quotientUnit R F w : oldA R F) * (a * inputFrame R F hF z)) =
    (quotientIdentification R F w).symm a *
      (quotientIdentification R F w).symm ((quotientUnit R F w : oldA R F) * inputFrame R F hF z)
  rw [mul_left_comm (quotientUnit R F w : oldA R F) a,
    map_mul]

/-- Inverse of the actual smooth-chart adjunction compatibility:
this is equality of the existing original adjunction maps and actual
Kähler transport equivalence, not a free Mumford comparison. -/
theorem adjunctionTransport_inverse_all
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (hDer : IsUnit (partialCoordinate R F 1))
    (z : ActualInput R F) :
    PlaneAdjunctionIsomorphism.adjunctionEquiv R (newEquation R F w)
        (rescaledRegular R F w hF)
        (partial_isUnit_of_old R F w hDer)
        (tensorTransportInverse R F w hF z) =
      (kaehlerIdentificationEquiv R F w hDer).symm
        (PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer z) := by
  apply (kaehlerIdentificationEquiv R F w hDer).injective
  rw [LinearEquiv.apply_symm_apply]
  change kaehlerIdentification R F w
    (PlaneAdjunctionIsomorphism.adjunctionEquiv R (newEquation R F w)
      (rescaledRegular R F w hF)
      (partial_isUnit_of_old R F w hDer)
      (tensorTransportInverse R F w hF z)) =
    PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer z
  rw [adjunctionTransport_all R F w hF hDer
        (tensorTransportInverse R F w hF z),
      tensorTransport_inverse_right R F w hF z]

/-- The original tensor transport agrees pointwise with the unique
transport obtained by conjugating the two ACTUAL adjunction equivalences
by the independently constructed Kähler equivalence. -/
theorem tensorTransport_eq_adjunction_conjugation
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (hDer : IsUnit (partialCoordinate R F 1))
    (z : ActualInput R (newEquation R F w)) :
    tensorTransport R F w hF z =
      (PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer).symm
        (kaehlerIdentificationEquiv R F w hDer
          (PlaneAdjunctionIsomorphism.adjunctionEquiv R (newEquation R F w)
            (rescaledRegular R F w hF)
            (partial_isUnit_of_old R F w hDer) z)) := by
  apply (PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (adjunctionTransport_all R F w hF hDer z).symm

end ArithCoh.Mumford.PlaneSeparateAdjunctionTensorEquiv

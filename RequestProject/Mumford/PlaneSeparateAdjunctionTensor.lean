module

public import RequestProject.Mumford.PlaneSeparateAdjunctionTransport

/-!
# Full tensor naturality of the ORIGINAL plane adjunction under F ↦ wF

The preceding module proves the original conormal, top-wedge and normal-dual
transports and checks the separate-presentation adjunction on pure tensors.
Here we construct the induced semilinear map of the entire ACTUAL tensor input
D=det(E) ⊗ Hom(I/I²,A), characterized by the original determinant and normal
frames. The pure-tensor formula is derived from the independently constructed
geometric factor maps. We then prove the adjunction square on ALL elements of
D, using the true universal Kähler map and the independently proved residue
naturality, not an assumed Mumford isomorphism or artificial line.

Source candidate pending Lean 4.28 kernel compilation and #print axioms.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneSeparateAdjunctionTensor

open PlaneSmoothResidue PlaneResidueNaturality
open PlanePresentationUnitComparison PlaneSeparateAdjunctionTransport
open PrincipalConormalFrame

variable (R : Type*) [CommRing R]

private abbrev Input (H : Ambient R) :=
  PlaneResidueNaturality.AmbientDeterminant R H ⊗[PlaneRing R H]
    Module.Dual (PlaneRing R H) (EquationIdeal H).Cotangent

/-- The ORIGINAL two frames already used in PlaneAdjunctionIsomorphism,
combined through the genuine tensor product and TensorProduct.lid. -/
def inputFrame (H : Ambient R)
    (hH : H ∈ nonZeroDivisors (Ambient R)) :
    Input R H ≃ₗ[PlaneRing R H] PlaneRing R H :=
  (TensorProduct.congr
    (ArithCoh.RelativeCanonical.determinantFrame (formsBasis R H))
    (normalFrame H hH)).trans
      (TensorProduct.lid (PlaneRing R H) (PlaneRing R H))

/-- Coordinate of EVERY original pure tensor in the actual adjunction frame. -/
theorem inputFrame_tmul (H : Ambient R)
    (hH : H ∈ nonZeroDivisors (Ambient R))
    (t : PlaneResidueNaturality.AmbientDeterminant R H)
    (phi : Module.Dual (PlaneRing R H) (EquationIdeal H).Cotangent) :
    inputFrame R H hH (t ⊗ₜ[PlaneRing R H] phi) =
      ArithCoh.RelativeCanonical.determinantFrame (formsBasis R H) t *
        normalFrame H hH phi := by
  simp only [inputFrame, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

/-- The ORIGINAL adjunction equivalence, composed with its ORIGINAL
residue equivalence, is definitionally the genuine tensor inputFrame. -/
theorem inputFrame_adjunction (H : Ambient R)
    (hH : H ∈ nonZeroDivisors (Ambient R))
    (hDer : IsUnit (partialCoordinate R H 1))
    (z : Input R H) :
    residueEquiv hDer
      (PlaneAdjunctionIsomorphism.adjunctionEquiv R H hH hDer z) =
        inputFrame R H hH z := by
  unfold PlaneAdjunctionIsomorphism.adjunctionEquiv inputFrame
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

variable (F : Ambient R) (w : (Ambient R)ˣ)

private abbrev G := rescaledEquation R F w
private abbrev q := quotientIdentification R F w
private abbrev Aold := PlaneRing R F

/-- Intrinsic map on the entire ORIGINAL adjunction tensor input.
Its scalar comes from the actual ambient determinant (weight 1) and
conormal-normal dual (weight w^-1). It is not an assumed line comparison. -/
def tensorTransport
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (z : Input R (G R F w)) : Input R F :=
  (inputFrame R F hF).symm
    (((↑((quotientUnit R F w)⁻¹) : Aold R F) *
      q R F w (inputFrame R (G R F w)
        (rescaledRegular R F w hF) z)))

/-- Coordinate of the actual full-input transport. -/
theorem tensorTransport_frame
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (z : Input R (G R F w)) :
    inputFrame R F hF (tensorTransport R F w hF z) =
      (↑((quotientUnit R F w)⁻¹) : Aold R F) *
        q R F w (inputFrame R (G R F w)
          (rescaledRegular R F w hF) z) := by
  simp only [tensorTransport, LinearEquiv.apply_symm_apply]

/-- The full transport is additive, not merely a formula for one frame. -/
theorem tensorTransport_add
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (z z' : Input R (G R F w)) :
    tensorTransport R F w hF (z+z') =
      tensorTransport R F w hF z + tensorTransport R F w hF z' := by
  apply (inputFrame R F hF).injective
  simp only [tensorTransport_frame, map_add, mul_add]

/-- The full transport is semilinear for the genuine quotient algebra
identification, which is the base change needed for descent. -/
theorem tensorTransport_smul
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (a : PlaneRing R (G R F w)) (z : Input R (G R F w)) :
    tensorTransport R F w hF (a • z) =
      q R F w a • tensorTransport R F w hF z := by
  apply (inputFrame R F hF).injective
  rw [tensorTransport_frame, map_smul, tensorTransport_frame, map_smul]
  change (↑((quotientUnit R F w)⁻¹) : Aold R F) *
      q R F w (a * inputFrame R (G R F w)
        (rescaledRegular R F w hF) z) =
    q R F w a * ((↑((quotientUnit R F w)⁻¹) : Aold R F) *
      q R F w (inputFrame R (G R F w)
        (rescaledRegular R F w hF) z))
  rw [map_mul]
  ring

/-- The map on the WHOLE tensor module is genuinely induced on EVERY
pure tensor by the previous ORIGINAL determinant and normal-dual maps. -/
theorem tensorTransport_tmul
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (t : PlaneResidueNaturality.AmbientDeterminant R (G R F w))
    (phi : Module.Dual (PlaneRing R (G R F w))
      (EquationIdeal (G R F w)).Cotangent) :
    tensorTransport R F w hF
      (t ⊗ₜ[PlaneRing R (G R F w)] phi) =
    (determinantTransport R F w t) ⊗ₜ[PlaneRing R F]
      (normalTransport R F w hF phi) := by
  apply (inputFrame R F hF).injective
  rw [tensorTransport_frame, inputFrame_tmul, inputFrame_tmul,
    determinantTransport_frame, normalTransport_frame]
  rw [map_mul]
  ring

/-- The full original separate-presentation adjunction square,
not only its previously proved pure tensor restriction. Uses the
independent original Kähler-residue naturality to compare every input. -/
theorem adjunctionTransport_all
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (hDer : IsUnit (partialCoordinate R F 1))
    (z : Input R (G R F w)) :
    kaehlerIdentification R F w
      (PlaneAdjunctionIsomorphism.adjunctionEquiv R (G R F w)
        (rescaledRegular R F w hF)
        (partial_isUnit_of_old R F w hDer) z) =
    PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer
      (tensorTransport R F w hF z) := by
  apply (rescaledResidueEquiv R F w hDer).injective
  calc
    rescaledResidueEquiv R F w hDer
      (kaehlerIdentification R F w
        (PlaneAdjunctionIsomorphism.adjunctionEquiv R (G R F w)
          (rescaledRegular R F w hF)
          (partial_isUnit_of_old R F w hDer) z)) =
        q R F w
          (residueEquiv (partial_isUnit_of_old R F w hDer)
            (PlaneAdjunctionIsomorphism.adjunctionEquiv R (G R F w)
              (rescaledRegular R F w hF)
              (partial_isUnit_of_old R F w hDer) z)) :=
          residue_equiv_identification R F w hDer _
    _ = q R F w
          (inputFrame R (G R F w) (rescaledRegular R F w hF) z) := by
          rw [inputFrame_adjunction]
    _ = (quotientUnit R F w : Aold R F) *
          inputFrame R F hF (tensorTransport R F w hF z) := by
          rw [tensorTransport_frame]
          change q R F w (inputFrame R (G R F w)
            (rescaledRegular R F w hF) z) =
              (quotientUnit R F w : Aold R F) *
              ((↑((quotientUnit R F w)⁻¹) : Aold R F) *
                q R F w (inputFrame R (G R F w)
                  (rescaledRegular R F w hF) z))
          rw [← mul_assoc, (quotientUnit R F w).mul_inv, one_mul]
    _ = rescaledResidueEquiv R F w hDer
          (PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer
            (tensorTransport R F w hF z)) := by
          rw [rescaledResidueEquiv_apply, rescaledResidue_eq,
            LinearMap.smul_apply]
          change (quotientUnit R F w : Aold R F) *
            inputFrame R F hF (tensorTransport R F w hF z) =
            (quotientUnit R F w : Aold R F) *
              residueEquiv hDer
                (PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer
                  (tensorTransport R F w hF z))
          rw [inputFrame_adjunction]

end ArithCoh.Mumford.PlaneSeparateAdjunctionTensor

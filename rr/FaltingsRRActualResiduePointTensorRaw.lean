import FaltingsRRActualResiduePointTensor
import FaltingsRRActualResiduePointSectionEvaluation

/-! The SAME native residue frame is the actual raw omegaAdj frame tensor
the inverse of the SAME Cartier generator. Immediate consumer: actual point
tensor triangle + SAME global-e J normalization + Green residue metric. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Actual original unit in omegaAdj(E),with both genuine factors explicitly
normalized. Inverse Cartier pairing with t is already proved to be one. -/
theorem actualHorizontalResidueCoordinates_symm_one_tensor
    (k : actualResidueFrameIndex C) (W : C.X.Opens)
    (hW : W ≤ actualResidueFrameOpen C E k) :
    ((actualHorizontalResidueCoordinates C E k).e W hW).symm 1 =
      sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf E.ι) E.cartier) W
        (actualResidueOmegaRawGenerator C E k W hW ⊗ₜ[Γ(C.X,W)]
          (((actualResidueInverseCoordinates C E k).e W hW).symm 1)) := by
  apply ((actualHorizontalResidueCoordinates C E k).e W hW).injective
  rw [LinearEquiv.apply_symm_apply]
  change 1 = tensorLineCoordinate (actualResidueFrameOpen C E)
    (actualResidueOmegaCoordinates C E) (actualResidueInverseCoordinates C E)
    (actualResidueFrameOpen_covers C E) k W hW _
  rw [tensorLineCoordinate_tmul,actualResidueOmegaCoordinates_raw_generator,
    LinearEquiv.apply_symm_apply,mul_one]

/-- The literal native restriction raw section is the actual E-pullback unit
of this SAME raw omegaAdj/Cartier tensor,not an independently chosen frame. -/
theorem actualHorizontalResidueRestrictionRawGenerator_tensor
    [IsIntegral E.D] (k : actualResidueFrameIndex C) :
    actualHorizontalResidueRestrictionRawGenerator C E k =
      (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app
        (actualHorizontalResidueLine C E)).app (actualResidueFrameOpen C E k))
        (sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf E.ι) E.cartier)
          (actualResidueFrameOpen C E k)
          (actualResidueOmegaRawGenerator C E k (actualResidueFrameOpen C E k) le_rfl ⊗ₜ[Γ(C.X,actualResidueFrameOpen C E k)]
            (((actualResidueInverseCoordinates C E k).e (actualResidueFrameOpen C E k) le_rfl).symm 1))) := by
  unfold actualHorizontalResidueRestrictionRawGenerator
  rw [actualHorizontalResidueCoordinates_symm_one_tensor]
end ArithCoh.Faltings.RiemannRochConstruction

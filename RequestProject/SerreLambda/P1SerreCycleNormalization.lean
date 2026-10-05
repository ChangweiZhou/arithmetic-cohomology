module

public import RequestProject.SerreLambda.P1TargetFrameNormalization
public import RequestProject.SerreLambda.S3BSerreCycleMap

/-! The actual P¹ evaluation cycle is a normalized right inverse of the
original geometric S3B cycle map on every original affine Serre frame.
The proof cancels the original quotient/source-ring comparison and uses the
empty-equation Ext computation, rather than selecting a cycle by its image. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.Geom

namespace ArithCoh.SerreLambda
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

local instance : IsClosedImmersion (p1SerreLCICurve K).embedding :=
  (p1SerreLCICurve K).closed

/-- The actual original source coefficient of the geometric evaluation
cycle is exactly the independently fixed target coordinate. -/
theorem p1GeometricEvaluationCycle_sourceCoordinate
    {V : (space (𝓞 K) 1).Opens}
    (d : SerreAffineFrameData (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL V)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    s3bDualCycleSourceCoordinate (p1SerreLCICurve K).embedding
      (PNTwist (𝓞 K) 1 n) (p1SerreLCICurve K).regularImmersion d.index.1
      (lineInverseOriginalFrame (PNTwist (𝓞 K) 1 n) hL d.index.2.2)
      d.affine d.equations d.line d.index.2.1 d.omega
      (p1GeometricEvaluationCycle K n hL V d.affine d.index.2.1 d.omega y) =
    (serreTargetCoordinates (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL d.index).e
      V d.preimage_le y := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  rw [s3bDualCycleSourceCoordinate_apply, s3bDualCycleQuotientCoordinate_apply]
  refine (congrArg (fun e =>
    affineQuotientEquiv ((p1SerreLCICurve K).embedding.app V)
      ((p1SerreLCICurve K).embedding.app_surjective V d.affine)
      (atlasLineTopExtCoordinate (p1SerreLCICurve K).embedding (PNTwist (𝓞 K) 1 n)
        (p1SerreLCICurve K).regularImmersion d.index.1
        (lineInverseOriginalFrame (PNTwist (𝓞 K) 1 n) hL d.index.2.2)
        d.affine d.equations d.line d.index.2.1 d.omega e))
    (p1GeometricEvaluationCycle_ext K n hL V d.affine d.index.2.1 d.omega y)).trans ?_
  have hzero := framedEquationExtCoordinate_zero_mk
    (atlasEquationFamilyOn (p1SerreLCICurve K).regularImmersion d.index.1 d.equations)
    (atlasEquationFamilyOn_regular (p1SerreLCICurve K).regularImmersion d.index.1 d.affine d.equations)
    (RingHom.ker ((p1SerreLCICurve K).embedding.app V).hom)
    (atlasEquationFamilyOn_ideal (p1SerreLCICurve K).regularImmersion d.index.1 d.affine d.equations)
    (sourceLineCoefficientFrame (p1SerreLCICurve K).embedding (PNTwist (𝓞 K) 1 n)
      (lineInverseOriginalFrame (PNTwist (𝓞 K) 1 n) hL d.index.2.2) V d.affine d.line)
    (omegaCoefficientFrame (𝓞 K) 1 V d.index.2.1 d.omega)
    (p1GeometricEvaluationHom K n hL V y)
  refine (congrArg (affineQuotientEquiv ((p1SerreLCICurve K).embedding.app V)
    ((p1SerreLCICurve K).embedding.app_surjective V d.affine)) hzero).trans ?_
  rw [sourceLineCoefficientFrame_inv_apply, map_one]
  rw [show ∀ r, affineQuotientEquiv ((p1SerreLCICurve K).embedding.app V)
      ((p1SerreLCICurve K).embedding.app_surjective V d.affine)
      (Ideal.Quotient.mk _ r) = (p1SerreLCICurve K).embedding.app V r from
    fun r => RingHom.quotientKerEquivOfSurjective_apply_mk
      ((p1SerreLCICurve K).embedding.app_surjective V d.affine) r]
  exact p1GeometricEvaluationHom_coordinate K n hL d.index V d.preimage_le y

/-- The originally constructed local S3B cycle map sends the actual
geometric evaluation cycle to the original target section itself. -/
theorem p1SerreLocalMap_evaluationCycle
    {V : (space (𝓞 K) 1).Opens}
    (d : SerreAffineFrameData (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL V)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    s3bSerreLocalMap (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL d
      (p1GeometricEvaluationCycle K n hL V d.affine d.index.2.1 d.omega y) = y := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  apply ((serreTargetCoordinates (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL d.index).e V d.preimage_le).injective
  exact (s3bSerreLocalMap_coordinate (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL d
    (p1GeometricEvaluationCycle K n hL V d.affine d.index.2.1 d.omega y)).trans
      (p1GeometricEvaluationCycle_sourceCoordinate K n hL d y)

/-- The same literal normalization holds for the globally glued original
S3B cycle map, with its actual source and target sections retained. -/
theorem p1SerreCycleMap_evaluationCycle
    {V : (space (𝓞 K) 1).Opens}
    (d : SerreAffineFrameData (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL V)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, V)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (s3bSerreCycleMap (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL).app V
      (p1GeometricEvaluationCycle K n hL V d.affine d.index.2.1 d.omega y) = y := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  rw [s3bSerreCycleMap_app _ _ _ d, p1SerreLocalMap_evaluationCycle]

end ArithCoh.SerreLambda

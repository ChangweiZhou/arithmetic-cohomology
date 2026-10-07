module

public import RequestProject.SerreLambda.P1GeometricRoofSectionCore
public import RequestProject.SerreLambda.ArithmeticSerreModelGeometry

/-! The actual P¹ Čech roof section is a right inverse, and K-projective
uniqueness identifies the original model lift with this concrete section. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

attribute [local irreducible] serreCechTotalFunctor serreCechSingleIso

/-- The totalized section retains the same literal identity square. -/
theorem p1GeometricRoofSection_right :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    p1GeometricRoofSection K n hL ≫
      arithmeticSerreGeometricRoofRight (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL = 𝟙 _ := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  let e : (serreCechTotalFunctor (𝓞 K) 1).obj
      (s3bSerreSingleComplex (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) ≅
      arithmeticSerreTranslatedCech (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL :=
    serreCechSingleIso (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)) 0
  change (e.inv ≫
    (serreCechTotalFunctor (𝓞 K) 1).map (p1EvaluationTruncationSection K n hL)) ≫
    ((serreCechTotalFunctor (𝓞 K) 1).map
      (s3bSerreTruncationToSingle (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) ≫
      e.hom) = 𝟙 _
  refine (Category.assoc e.inv
    ((serreCechTotalFunctor (𝓞 K) 1).map (p1EvaluationTruncationSection K n hL))
    ((serreCechTotalFunctor (𝓞 K) 1).map
      (s3bSerreTruncationToSingle (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) ≫
      e.hom)).trans ?_
  exact p1FunctorIso_map_retraction (serreCechTotalFunctor (𝓞 K) 1)
    (p1EvaluationTruncationSection K n hL)
    (s3bSerreTruncationToSingle (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
    (p1EvaluationTruncationSection_right K n hL) e

/-- The actual canonical model lift has the concrete augmentation-transpose
normalization. Its choice is removed by the proved K-projective uniqueness. -/
theorem p1GeometricModelLift_normalization
    (N : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    Nonempty (Homotopy
      (arithmeticSerreGeometricModelLift (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL N)
      (arithmeticSerreModelToTranslatedCech (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL N ≫ p1GeometricRoofSection K n hL)) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  letI := serreTranslatedFiniteModel_isKProjective N ((p1SerreLCICurve K).codimension : ℤ)
  apply serreKProjectiveLift_homotopy
    (arithmeticSerreGeometricRoofRight (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
    (arithmeticSerreGeometricRoofRight_quasiIso (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL)
    (arithmeticSerreModelToTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL N)
  · exact arithmeticSerreGeometricModelLift_homotopy _ _ _ _
  · apply Homotopy.ofEq
    rw [Category.assoc, p1GeometricRoofSection_right, Category.comp_id]

end ArithCoh.SerreLambda

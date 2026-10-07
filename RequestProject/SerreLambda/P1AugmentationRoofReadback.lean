module

public import RequestProject.SerreLambda.P1AugmentationRoofComparison

/-! Pointwise readback of the already proved original P¹ left-roof square.
The evaluation lemma keeps all cochain maps abstract before specialization. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

/-- Evaluate a genuine cochain square with every source and target fixed. -/
theorem p1CochainMapSquare_evaluate {R : Type} [CommRing R]
    {P Q T V U : CochainComplex (ModuleCat R) ℤ}
    (a : P ⟶ Q) (b : Q ⟶ T) (c : T ⟶ U) (s : P ⟶ V) (t : V ⟶ U)
    (h : a ≫ b ≫ c = s ≫ t) (k : ℤ) (z : P.X k) :
    (c.f k).hom (((a ≫ b).f k).hom z) = (t.f k).hom ((s.f k).hom z) := by
  have he := congrArg (fun g : P ⟶ U => (g.f k).hom z) h
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using he

attribute [local irreducible] serreCechTotalFunctor serreCechSingleIso s3bSerreDualTotalIso

variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

/-- The exact original left-roof square on each actual cochain component. -/
theorem p1GeometricRoofSection_left_pointwise (k : ℤ)
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X k) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    ((s3bSerreDualTotalIso (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) (by decide)).hom.f k).hom
      (((p1GeometricRoofSection K n hL ≫
        arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
          (PNTwist (𝓞 K) 1 n) hL).f k).hom z) =
    ((serreCechTotalMap (𝓞 K) 1
      (p1EvaluationTruncationSection K n hL ≫
        s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n))).f k).hom
      (((serreCechSingleIso (𝓞 K) 1
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))
        0).inv.f k).hom z) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact p1CochainMapSquare_evaluate
    (p1GeometricRoofSection K n hL)
    (arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
    (s3bSerreDualTotalIso (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) (by decide)).hom
    (serreCechSingleIso (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)) 0).inv
    (serreCechTotalMap (𝓞 K) 1
      (p1EvaluationTruncationSection K n hL ≫
        s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)))
    (p1GeometricRoofSection_left_comparison K n hL) k z

end ArithCoh.SerreLambda

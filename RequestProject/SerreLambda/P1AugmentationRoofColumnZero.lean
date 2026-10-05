module

public import RequestProject.SerreLambda.P1CechSingleMapCoordinates
public import RequestProject.SerreLambda.P1AugmentationRoofReadback

/-! The actual degree-zero augmentation-roof column, using generic cochain transport. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset NumberField
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre ArithCoh.Curves
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent
  ArithCoh.TwistGeneration ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda
section Arithmetic
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

attribute [local irreducible] serreCechTotalFunctor serreCechSingleIso s3bSerreDualTotalIso

/-- The degree-zero sheaf component of the actual roof section is precisely
the original global evaluation map, in Čech degrees zero and one. -/
theorem p1GeometricRoofSection_columnActual (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X (q : ℤ)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    s3bDualColumnActual (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) (by decide) 0 q q (by omega)
      (((p1GeometricRoofSection K n hL ≫
        arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
          (PNTwist (𝓞 K) 1 n) hL).f q).hom z) =
      moduleCechLinearMap (p1GlobalEvaluationTermMap K n hL) q
        (p1GeometricTargetActualCoordinates K n hL q hq z) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  let F : (space (𝓞 K) 1).Modules :=
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
    (PNTwist (𝓞 K) 1 n)
  let y := (((p1GeometricRoofSection K n hL ≫
    arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).f q).hom z)
  have hn := s3bSerreDualTotalIso_normalization (𝓞 K) 1 F (by decide)
    0 q hq q (by omega) y
  simp only [s3bDualColumnSign_zero, Units.val_one, one_smul] at hn
  refine hn.symm.trans ?_
  have he := p1GeometricRoofSection_left_pointwise K n hL (q : ℤ) z
  have hp := serreCechTotalMap_projection (𝓞 K) 1
    (p1EvaluationTruncationSection K n hL ≫
      s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n))
    (q : ℤ) ⟨q, hq⟩
  have hz := congrArg (fun f => f.hom
    (((serreCechSingleIso (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))
      0).inv.f q).hom z)) hp
  refine (congrArg (fun v =>
    s3bDualSheafCechEquiv (𝓞 K) 1 F 0 q ((q : ℤ) - q) (by omega)
      ((serreCechComponentProjection (𝓞 K) 1 (s3bSerreDualExtended (𝓞 K) 1 F)
        q ⟨q, hq⟩).hom v)) he).trans ?_
  refine (congrArg
    (s3bDualSheafCechEquiv (𝓞 K) 1 F 0 q ((q : ℤ) - q) (by omega)) hz).trans ?_
  let H : (space (𝓞 K) 1).Modules :=
    (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
  let f : serreCechSingleSheaf (𝓞 K) 1 H 0 ⟶
      (s3bDualSheafComplex (𝓞 K) 1 F).extend ComplexShape.embeddingUpNat :=
    p1EvaluationTruncationSection K n hL ≫
      s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)
  have hf : f.f 0 ≫
      ((s3bDualSheafComplex (𝓞 K) 1 F).extendXIso ComplexShape.embeddingUpNat
        (i := 0) rfl).hom =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 H).hom ≫
        p1GlobalEvaluationTermMap K n hL := by
    exact (Category.assoc ((p1EvaluationTruncationSection K n hL).f 0)
      ((s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)).f 0)
      ((s3bDualSheafComplex (𝓞 K) 1 F).extendXIso ComplexShape.embeddingUpNat
        (i := 0) rfl).hom).trans
      (p1EvaluationTruncationSection_left_zero K n hL)
  exact p1CechSingleMap_zero_coordinates_iso (𝓞 K) H
    (s3bDualSheafComplex (𝓞 K) 1 F) f (p1GlobalEvaluationTermMap K n hL) hf q hq
    ((serreCechComponentProjection (𝓞 K) 1
      (s3bSerreSingleComplex (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
      q ⟨q, hq⟩).hom (((serreCechSingleIso (𝓞 K) 1 H 0).inv.f q).hom z))

end Arithmetic

end ArithCoh.SerreLambda

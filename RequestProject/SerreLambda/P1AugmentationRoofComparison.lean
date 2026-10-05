module

public import RequestProject.SerreLambda.P1AugmentationTotalCoordinates
public import RequestProject.SerreLambda.P1GeometricRoofSection

/-! The actual P¹ augmentation transpose in the original geometric roof,
with its original Laurent coordinates and trace square. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset NumberField
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre ArithCoh.Curves
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent
  ArithCoh.TwistGeneration ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

/-- Cancel an original total-complex comparison without asking definitional
equality to reassociate concrete maps. -/
theorem p1FunctorIso_map_comp_cancel {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {S T U : A} (u : S ⟶ T) (v : T ⟶ U)
    {Y Z : B} (e : F.obj S ≅ Y) (d : Z ≅ F.obj U) :
    (e.inv ≫ F.map u) ≫ ((F.map v ≫ d.inv) ≫ d.hom) =
      e.inv ≫ F.map (u ≫ v) := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    CategoryTheory.Functor.map_comp]

section Arithmetic
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

/-- The prescribed global target map followed by the literal augmentation
transpose is exactly the already constructed global evaluation term map. -/
theorem p1GlobalEvaluationTermMap_factor :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    p1GlobalEvaluationTermMap K n hL = p1GlobalTargetToComplement K n hL ≫
      p1AugmentationTransposeTerm (𝓞 K)
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (PNTwist (𝓞 K) 1 n)) n
        ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app (PNTwist (𝓞 K) 1 n)) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact rfl

/-- The degree adapter in the original geometric target comparison does
not change its Laurent coefficient. The right side uses exactly the fixed
identity-pushforward and multiplication-normalized target twist isomorphisms. -/
theorem p1GlobalTargetToComplement_laurent (q : ℕ)
    (y : actualModuleCochains
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)) q) :
    (twistCechLaurentEquiv (𝓞 K) 1 (-((1 : ℤ) + 1) - n) q
      (moduleCechLinearMap (p1GlobalTargetToComplement K n hL) q y)).1 =
    (twistCechLaurentEquiv (𝓞 K) 1 (-n - 2) q
      (moduleCechLinearMap
        ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app _ ≫
          (p1SerreTargetTwistIso K n hL).hom) q y)).1 := by
  have he : p1GlobalTargetToComplement K n hL =
      ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app _ ≫
        (p1SerreTargetTwistIso K n hL).hom) ≫
      (eqToIso (congrArg (PNTwist (𝓞 K) 1)
        (show -n - 2 = -((1 : ℤ) + 1) - n by ring))).hom := by
    rw [Category.assoc]
    rfl
  rw [he, ← moduleCechLinearMap_comp]
  exact p1TwistDegreeTransport_laurent (𝓞 K) (-n - 2)
    (-((1 : ℤ) + 1) - n) (by ring) q _

/-- Applying the original global evaluation map has the actual polynomial
transpose coefficients after the fixed geometric target comparison. -/
theorem p1GlobalEvaluationTermMap_laurent (q : ℕ)
    (y : actualModuleCochains
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)) q)
    (b :
      letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL
      Fin (resolutionPresentation (𝓞 K) 1
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (PNTwist (𝓞 K) 1 n)) 0).rank) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    (s3bDualCechLaurentEquiv (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (PNTwist (𝓞 K) 1 n)) 0 q
      (moduleCechLinearMap (p1GlobalEvaluationTermMap K n hL) q y) b).1 =
    mulCochain ((p1ArithmeticAugmentationPolyMap K n).mat 0 0 b)
      (twistCechLaurentEquiv (𝓞 K) 1 (-((1 : ℤ) + 1) - n) q
        (moduleCechLinearMap (p1GlobalTargetToComplement K n hL) q y)).1 := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  rw [p1GlobalEvaluationTermMap_factor, ← moduleCechLinearMap_comp]
  exact p1AugmentationTransposeTerm_laurent (𝓞 K) _ n _ q _ b

attribute [local irreducible] serreCechTotalFunctor serreCechSingleIso s3bSerreDualTotalIso

/-- The actual roof section followed by its left arrow is the actual Čech
map of the original evaluation section, under the fixed all-column isomorphism. -/
theorem p1GeometricRoofSection_left_comparison :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    p1GeometricRoofSection K n hL ≫
      arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL ≫
      (s3bSerreDualTotalIso (𝓞 K) 1
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (PNTwist (𝓞 K) 1 n)) (by decide)).hom =
    (serreCechSingleIso (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)) 0).inv ≫
      serreCechTotalMap (𝓞 K) 1
        (p1EvaluationTruncationSection K n hL ≫
          s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)) := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  let e : (serreCechTotalFunctor (𝓞 K) 1).obj
      (s3bSerreSingleComplex (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) ≅
      arithmeticSerreTranslatedCech (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL :=
    serreCechSingleIso (𝓞 K) 1
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)) 0
  let d := s3bSerreDualTotalIso (𝓞 K) 1
    ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (PNTwist (𝓞 K) 1 n)) (by decide)
  change (e.inv ≫
    (serreCechTotalFunctor (𝓞 K) 1).map (p1EvaluationTruncationSection K n hL)) ≫
    (((serreCechTotalFunctor (𝓞 K) 1).map
      (s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)) ≫ d.inv) ≫ d.hom) =
    e.inv ≫ (serreCechTotalFunctor (𝓞 K) 1).map
      (p1EvaluationTruncationSection K n hL ≫
        s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n))
  exact p1FunctorIso_map_comp_cancel (serreCechTotalFunctor (𝓞 K) 1)
    (p1EvaluationTruncationSection K n hL)
    (s3bSerreTruncationι (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)) e d

end Arithmetic

end ArithCoh.SerreLambda

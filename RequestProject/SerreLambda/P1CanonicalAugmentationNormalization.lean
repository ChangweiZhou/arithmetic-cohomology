module

public import RequestProject.SerreLambda.P1GeometricRoofSection
public import RequestProject.SerreLambda.ArithmeticSerreDeterminant
public import RequestProject.SerreLambda.S3BSerreTwoTermHomotopy
public import RequestProject.SerreLambda.P1DeterminantRetraction

/-! The actual chosen P¹ Serre map is normalized by the concrete geometric
augmentation-transpose section and original residue trace. This removes the
chosen target roof lift. The further harmonic-coordinate square remains a
separate, explicit step; this file does not assert it by a hypothesis. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

/-- Remove the old chosen lift by its original homotopy triangle and the
literal section identity of the concrete augmentation transpose. -/
theorem p1ChosenGeometricLift_normalization :
    Nonempty (Homotopy
      (arithmeticSerreFiniteLift (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
      (arithmeticSerreTranslatedModelToCech (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL ≫ p1GeometricRoofSection K n hL)) := by
  letI := arithmeticSerreTranslatedModel_isKProjective
    (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL
  apply serreKProjectiveLift_homotopy
    (arithmeticSerreGeometricRoofRight (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
    (arithmeticSerreGeometricRoofRight_quasiIso (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL)
    (arithmeticSerreTranslatedModelToCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL)
  · exact arithmeticSerreFiniteLift_homotopy _ _ _
  · apply Homotopy.ofEq
    rw [Category.assoc, p1GeometricRoofSection_right, Category.comp_id]

/-- The concrete finite trace uses target multiplication, the actual
augmentation transpose, original Laurent residue and original source model
augmentation. No target roof lift is chosen here. -/
def p1AugmentationTranslatedTrace :
    arithmeticSerreTranslatedModel (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL ⟶
      (twoTermCochain (DRR.dualD
        (commonCechFiniteModel (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
          (PNTwist (𝓞 K) 1 n) hL).d)).extend (ComplexShape.embeddingUpIntGE 0) :=
  arithmeticSerreTranslatedModelToCech (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL ≫
    p1GeometricRoofSection K n hL ≫
    arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL ≫
    arithmeticS3BFiniteTrace (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
      (PNTwist (𝓞 K) 1 n) hL (by change (0 : ℕ) < 1; decide) ≫
    (finiteModelShiftedDualTwoTermIsoAt
      (commonCechFiniteModel (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
        (PNTwist (𝓞 K) 1 n) hL) 1 0 (by decide)).hom

/-- The original canonical trace has the concrete actual section formula,
as a chain homotopy retaining every original finite differential. -/
theorem p1CanonicalTranslatedTrace_augmentation :
    Nonempty (Homotopy
      (arithmeticS3BSerreTranslatedTwoTermMap (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
      (p1AugmentationTranslatedTrace K n hL)) := by
  obtain ⟨H⟩ := p1ChosenGeometricLift_normalization K n hL
  have H' := H.compRight
    (arithmeticSerreGeometricRoofLeft (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL ≫
      arithmeticS3BFiniteTrace (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
        (PNTwist (𝓞 K) 1 n) hL (by change (0 : ℕ) < 1; decide) ≫
      (finiteModelShiftedDualTwoTermIsoAt
        (commonCechFiniteModel (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
          (PNTwist (𝓞 K) 1 n) hL) 1 0 (by decide)).hom)
  refine ⟨?_⟩
  simpa only [p1AugmentationTranslatedTrace, arithmeticS3BSerreTranslatedTwoTermMap,
    arithmeticS3BSerreFiniteComparison, s3bSerreFiniteComparison,
    arithmeticSerreFiniteLift, arithmeticSerreGeometricRoofLeft, Category.assoc] using H'

/-- Literal two-term extraction of the independently normalized trace. -/
def p1AugmentationFiniteTrace :
    TwoTermHom (arithmeticSerreTargetFiniteModel (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL).d
      (DRR.dualD (commonCechFiniteModel (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
        (PNTwist (𝓞 K) 1 n) hL).d) :=
  twoTermHomOfCochainMap (twoTermMapOfExtension 0 (p1AugmentationTranslatedTrace K n hL))

/-- The actual canonical finite map, not merely its cohomology classes,
has the augmentation-residue normalization up to the required homotopy. -/
theorem p1CanonicalFiniteTrace_augmentation :
    Nonempty (TwoTermHomotopy
      (arithmeticS3BSerreTwoTermComparison (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
      (p1AugmentationFiniteTrace K n hL)) := by
  obtain ⟨H⟩ := p1CanonicalTranslatedTrace_augmentation K n hL
  exact ⟨twoTermHomotopyOfCochainHomotopy (twoTermMapOfExtension_homotopy 0 H)⟩

theorem p1AugmentationFiniteTrace_isQuasiIso : IsQuasiIso (p1AugmentationFiniteTrace K n hL) :=
  IsQuasiIso.of_homotopy (p1CanonicalFiniteTrace_augmentation K n hL).some
    (arithmeticS3BSerreTwoTermComparison_isQuasiIso (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL)

attribute [local irreducible] commonCechFiniteModel arithmeticSerreTarget
  arithmeticSerreTargetFiniteModel p1AugmentationFiniteTrace
  arithmeticS3BSerreTwoTermComparison arithmeticS3BSerreTwoTermInverse

-- After the drr-branch merge (shared infra split into Core modules) this definitional
-- conversion needs more fuel than the default; the bound is local to this theorem.
set_option maxHeartbeats 400000 in
/-- Applying the independently constructed augmentation-residue trace to
the actual canonical integral Serre line map gives the corrected ordinary
dual determinant, as an equality of integral line maps for every O(n). -/
theorem p1CanonicalSerreLambda_augmentation_normalization
    (p0 : IntegralDeterminantData (𝓞 K) K
      (commonCechFiniteModel (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
        (PNTwist (𝓞 K) 1 n) hL).P0)
    (p1 : IntegralDeterminantData (𝓞 K) K
      (commonCechFiniteModel (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
        (PNTwist (𝓞 K) 1 n) hL).P1)
    (q0 : IntegralDeterminantData (𝓞 K) K
      (arithmeticSerreTargetFiniteModel (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL).P0)
    (q1 : IntegralDeterminantData (𝓞 K) K
      (arithmeticSerreTargetFiniteModel (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL).P1) :
    (arithmeticSerreLambdaChosenModels (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL p0 p1 q0 q1).trans
      (twoTermDetTransport q0 q1 p1.dual p0.dual
        (p1AugmentationFiniteTrace K n hL) (p1AugmentationFiniteTrace_isQuasiIso K n hL)) =
    integralDualDeterminant p0 p1
      (commonCechFiniteModel (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
        (PNTwist (𝓞 K) 1 n) hL).d := by
  let i := arithmeticS3BSerreTwoTermInverse (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL
  let t := arithmeticS3BSerreTwoTermComparison (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL
  let g := p1AugmentationFiniteTrace K n hL
  have hi : IsQuasiIso i := arithmeticS3BSerreTwoTermInverse_isQuasiIso
    (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL
  have ht : IsQuasiIso t := arithmeticS3BSerreTwoTermComparison_isQuasiIso
    (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL
  have hg : IsQuasiIso g := p1AugmentationFiniteTrace_isQuasiIso K n hL
  have hc := p1TwoTermDetTransport_retraction p1.dual p0.dual q0 q1 i t g hi ht hg
    (arithmeticS3BSerreTwoTermInverse_homotopy (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL)
    (p1CanonicalFiniteTrace_augmentation K n hL).some
  let d := integralDualDeterminant p0 p1
    (commonCechFiniteModel (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
      (PNTwist (𝓞 K) 1 n) hL).d
  exact (LinearEquiv.trans_assoc d
    (twoTermDetTransport p1.dual p0.dual q0 q1 i hi)
    (twoTermDetTransport q0 q1 p1.dual p0.dual g hg)).trans
    ((congrArg (fun e => d.trans e) hc).trans (LinearEquiv.trans_refl d))

end ArithCoh.SerreLambda

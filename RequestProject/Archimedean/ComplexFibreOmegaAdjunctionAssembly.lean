import RequestProject.Archimedean.ComplexFibreNestedAdjunctionReceiver
import RequestProject.Archimedean.OriginalAdjunctionTensorCover
import RequestProject.Archimedean.OriginalTensorPullbackNormalization
import RequestProject.Archimedean.RankOneTildeTensorNormalization

/-!
# The original adjunction line on the literal nested receiver

The source is the actual `omegaAdj C`, pulled back and restricted by the
original geometric maps. Tensor pullback is constructed in the original
common conormal/projective frames and normalized by its adjunction unit.
The target uses the literal two scalar extensions, the inverse-dual normal
transport, and the signed original ordered ambient differential frame.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.RankOneTildeTensorComparison
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {S T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ S) (g : S ⟶ T)
variable [IsOpenImmersion (Spec.map (f ≫ g))]

/-- Canonical restriction followed by the original pullback-composition
comparison. It retains the original complex-fibre projection. -/
def refinedLinePullbackIso (L : C.X.Modules) :
    (complexLine C.toProjectiveFlatRelativeCurve σ L).restrict
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g)) ≅
    (Scheme.Modules.pullback
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ)).obj L :=
  (Scheme.Modules.restrictFunctorIsoPullback
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g))).app
      (complexLine C.toProjectiveFlatRelativeCurve σ L) ≪≫
  (Scheme.Modules.pullbackComp
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g))
    (complexFibreι C.toProjectiveFlatRelativeCurve σ)).app L

/-- Tensor pullback of the actual original adjunction line, using its
original common frame cover rather than supplied monoidal compatibility. -/
def refinedOmegaTensorIso :
    (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).restrict
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g)) ≅
    sheafTensor
      ((complexLine C.toProjectiveFlatRelativeCurve σ
        (arithmeticNormalDeterminant C)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g)))
      ((complexLine C.toProjectiveFlatRelativeCurve σ
        (arithmeticAmbientCanonical C)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g))) :=
  refinedLinePullbackIso C σ i f g (omegaAdj C) ≪≫
  originalTensorPullbackIso
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ)
    (OriginalAdjunctionTensorCover.originalTensorCover C)
    (OriginalAdjunctionTensorCover.normalCoordinates C)
    (OriginalAdjunctionTensorCover.ambientCoordinates C)
    (OriginalAdjunctionTensorCover.cover C) ≪≫
  sheafTensorIso
    (refinedLinePullbackIso C σ i f g (arithmeticNormalDeterminant C)).symm
    (refinedLinePullbackIso C σ i f g (arithmeticAmbientCanonical C)).symm

variable (k : C.regularImmersion.ι)
variable (a : Spec T ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)

/-- The transported original inverse-determinant coordinate. -/
def nestedNormalCoordinate :
    Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g)) ≃ₗ[T] T :=
  (normalDeterminantAssociativity C σ i f g).symm.trans
    (dualDeterminantFrame (conormalBasis C σ i (f ≫ g) k a h))

/-- The transported original projective-twist coordinate, including its sign. -/
def nestedAmbientCoordinate :
    (⋀[T]^C.dimension (nestedAmbientModule C σ i f g)) ≃ₗ[T] T :=
  (ambientDeterminantAssociativity C σ i f g).symm.trans
    (signedAmbientDeterminantFrame C.toProjectiveFlatRelativeCurve σ i (f ≫ g))

/-- Actual affine tensor comparison for the two already normalized factors. -/
def nestedFactorTensorIso :
    sheafTensor
      (tilde (ModuleCat.of T
        (Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g)))))
      (tilde (ModuleCat.of T (⋀[T]^C.dimension (nestedAmbientModule C σ i f g)))) ≅
      tilde (nestedAdjunctionModule C σ i f g) :=
  tildeTensorIso _ _ (nestedNormalCoordinate C σ i f g k a h)
    (nestedAmbientCoordinate C σ i f g)

/-- The actual local original adjunction line lands in the literal nested
intrinsic domain. All comparison maps are constructed in this chain. -/
def omegaAdjNestedIso :
    (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).restrict
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g)) ≅
    tilde (nestedAdjunctionModule C σ i f g) :=
  refinedOmegaTensorIso C σ i f g ≪≫
  sheafTensorIso (nestedNormalFactorIso C σ i f g k a h)
    (nestedAmbientFactorIso C σ i f g) ≪≫
  nestedFactorTensorIso C σ i f g k a h

/-- The last tensor step preserves every literal pure module tensor. -/
theorem nestedFactorTensorIso_section (W : (Spec T).Opens)
    (φ : Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g)))
    (w : ⋀[T]^C.dimension (nestedAmbientModule C σ i f g)) :
    (nestedFactorTensorIso C σ i f g k a h).hom.app W
      (sheafTensorSection
        (tilde (ModuleCat.of T (Module.Dual T
          (⋀[T]^C.codimension (nestedConormalModule C σ i f g)))))
        (tilde (ModuleCat.of T (⋀[T]^C.dimension (nestedAmbientModule C σ i f g)))) W
        (tilde.toOpen (ModuleCat.of T (Module.Dual T
          (⋀[T]^C.codimension (nestedConormalModule C σ i f g)))) W φ
        ⊗ₜ[Γ(Spec T, W)]
        tilde.toOpen (ModuleCat.of T (⋀[T]^C.dimension
          (nestedAmbientModule C σ i f g))) W w)) =
      tilde.toOpen (nestedAdjunctionModule C σ i f g) W (φ ⊗ₜ[T] w) :=
  tildeTensorIso_section_toOpen
    (ModuleCat.of T (Module.Dual T
      (⋀[T]^C.codimension (nestedConormalModule C σ i f g))))
    (ModuleCat.of T (⋀[T]^C.dimension (nestedAmbientModule C σ i f g)))
    (nestedNormalCoordinate C σ i f g k a h) (nestedAmbientCoordinate C σ i f g)
    W φ w

/-- The normal and ambient factors occur in their original order in the
assembled square; the actual tensor-pullback comparison is visible. -/
theorem omegaAdjNestedIso_factor_square :
    (refinedOmegaTensorIso C σ i f g).inv ≫
      (omegaAdjNestedIso C σ i f g k a h).hom =
    (sheafTensorIso (nestedNormalFactorIso C σ i f g k a h)
      (nestedAmbientFactorIso C σ i f g)).hom ≫
      (nestedFactorTensorIso C σ i f g k a h).hom := by
  simp only [omegaAdjNestedIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]

end ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly

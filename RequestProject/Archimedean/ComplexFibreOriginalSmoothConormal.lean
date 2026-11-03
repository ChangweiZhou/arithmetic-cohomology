import RequestProject.Archimedean.ExtensionCotangentQuotientSmooth
import RequestProject.Archimedean.OriginalAffineConormalDifferentialFormula
import RequestProject.Archimedean.ComplexFibreProjectiveEmbedding
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smoothness splits the original complex-fibre conormal arrow

The original smooth generic-fibre hypothesis gives smoothness on the
actual complex fibre. Its actual affine preimage section ring therefore
has the square-zero lifting property. Applying the constructed retraction
to the original closed-immersion extension proves injectivity of the
original geometric conormal differential in its checked affine carrier.

The ambient affine open is arbitrary; no polynomial coordinates, ambient
smoothness, comparison square or injectivity hypothesis is supplied.
This statement concerns the smooth complex fibre, not singular arithmetic
fibres or a global determinant/trace comparison.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective

namespace ArithCoh.Archimedean

private theorem originalComplexSection_smooth {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) [Smooth f]
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    Algebra.Smooth ℂ Γ(X, U) := by
  letI := f.sectionsAlgebra U
  change RingHom.Smooth
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U le_top).hom
  exact RingHom.Smooth.propertyIsLocal.respectsIso.right
    (f.appLE ⊤ U le_top).hom
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
    (f.smooth_appLE (isAffineOpen_top (Spec (CommRingCat.of ℂ))) hU le_top)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "gY" =>
  pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ)
local notation "gX" => complexFibreMap C σ
local notation "i" => complexFibreProjectiveEmbedding C σ
local notation "hi" => complexFibreProjectiveEmbedding_base C σ

local instance originalSmoothChartClosed : IsClosedImmersion i :=
  complexFibreProjectiveEmbedding_isClosedImmersion C σ

/-- Smoothness of the actual complex fibre supplies smoothness of the
original preimage section ring, with its original structural scalar action. -/
theorem complexFibreOriginalPreimageSection_smooth
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (U : (complexProjectiveAmbient C σ).Opens) (hU : IsAffineOpen U) :
    letI := (gX).sectionsAlgebra (i ⁻¹ᵁ U)
    Algebra.Smooth ℂ Γ(complexFibre C σ, i ⁻¹ᵁ U) := by
  letI : SmoothOfRelativeDimension 1 gX :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : Smooth gX := SmoothOfRelativeDimension.smooth 1 gX
  exact originalComplexSection_smooth gX _ (hU.preimage i)

/-- A constructed left inverse for the actual original affine conormal
differential. No left inverse or exactness is supplied as an input. -/
theorem complexFibreOriginalAffineConormal_retraction
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (U : (complexProjectiveAmbient C σ).Opens) (hU : IsAffineOpen U) :
    letI := (gY).sectionsAlgebra U
    letI := (gX).sectionsAlgebra (i ⁻¹ᵁ U)
    let P := originalClosedImmersionAffineExtension gY gX i hi U hU
    ∃ l : P.CotangentSpace →ₗ[Γ(complexFibre C σ, i ⁻¹ᵁ U)] P.Cotangent,
      l ∘ₗ (originalAffineConormalDifferentialModule gY gX i hi U hU).hom =
        LinearMap.id := by
  letI := (gY).sectionsAlgebra U
  letI := (gX).sectionsAlgebra (i ⁻¹ᵁ U)
  letI := complexFibreOriginalPreimageSection_smooth C σ hSmooth U hU
  let P := originalClosedImmersionAffineExtension gY gX i hi U hU
  rw [originalAffineConormalDifferentialModule_eq_cotangentComplex]
  exact ⟨(quotientSmoothCotangentRetraction P).val,
    (quotientSmoothCotangentRetraction P).property⟩

/-- The literal original conormal differential, expressed by its original
affine sheaf equivalences, is injective on every actual ambient affine chart. -/
theorem complexFibreOriginalAffineConormal_injective
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (U : (complexProjectiveAmbient C σ).Opens) (hU : IsAffineOpen U) :
    letI := (gY).sectionsAlgebra U
    letI := (gX).sectionsAlgebra (i ⁻¹ᵁ U)
    Function.Injective (originalAffineConormalDifferentialModule gY gX i hi U hU) := by
  letI := (gY).sectionsAlgebra U
  letI := (gX).sectionsAlgebra (i ⁻¹ᵁ U)
  letI := complexFibreOriginalPreimageSection_smooth C σ hSmooth U hU
  rw [originalAffineConormalDifferentialModule_eq_cotangentComplex]
  exact extensionCotangentComplex_injective_of_quotientSmooth
    (originalClosedImmersionAffineExtension gY gX i hi U hU)

end ArithCoh.Archimedean

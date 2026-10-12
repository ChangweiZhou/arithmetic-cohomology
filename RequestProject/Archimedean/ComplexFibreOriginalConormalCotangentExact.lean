module

public import RequestProject.Archimedean.OriginalConormalAffineCotangentExact
public import RequestProject.Archimedean.ComplexFibreCoordinatePolynomialExtension

/-!
# The original complex projective curve chart: affine conormal exactness

Specialize the proved algebraic affine conormal comparison to the ACTUAL
original chart presentation obtained from the project's geometric
projective curve `C`: its polynomial map is the coordinate-section
evaluation map `complexFibreCoordinatePolynomialMap C σ i`, already
proved SURJECTIVE from the genuine complementary projective coordinates.
No alternative chart ring, assumed quotient presentation, or artificially
chosen basis occurs in this instantiation.

The original affine kernel differential is the Mathlib
cotangent-complex differential with `[f] ↦ 1 ⊗ df`; it is exact at
the ambient cotangent module, and the actual projection onto
differentials of this ORIGINAL chart is surjective.

The still-missing geometric arrow is to identify this map via the
original affine conormal sheaf comparison with the RESTRICTED original
`originalConormalDifferential` sheaf morphism, including overlap
compatibility. This source therefore does not claim full global
adjunction. NO Lean compilation/axiom audit was run.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance originalComplexFibreChartAlgebra
    (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

/-- The original polynomial chart's actual kernel-class-to-ambient-
differential map, not a separately declared scheme or a formal frame. -/
noncomputable def originalComplexFibreChartKernelDifferential
    (i : Fin (C.dimension + 1)) :
    (Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) ⊗[
        (complexFibreCoordinatePolynomialExtension C σ i).Ring]
      (complexFibreCoordinatePolynomialExtension C σ i).ker) →ₗ[
        Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)]
      (complexFibreCoordinatePolynomialExtension C σ i).CotangentSpace :=
  originalAffineKernelDifferential
    (complexFibreCoordinatePolynomialExtension C σ i)

/-- The original *geometric* polynomial kernel relation maps to the
universal derivative, with coefficient exactly 1. -/
theorem originalComplexFibreChartKernelDifferential_generator
    (i : Fin (C.dimension + 1))
    (x : (complexFibreCoordinatePolynomialExtension C σ i).ker) :
    originalComplexFibreChartKernelDifferential C σ i
      (1 ⊗ₜ[(complexFibreCoordinatePolynomialExtension C σ i).Ring] x) =
    (1 : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)) ⊗ₜ[
      (complexFibreCoordinatePolynomialExtension C σ i).Ring]
      KaehlerDifferential.D ℂ
        (complexFibreCoordinatePolynomialExtension C σ i).Ring x.1 :=
  originalAffineKernelDifferential_one_tmul
    (complexFibreCoordinatePolynomialExtension C σ i) x

/-- Actual chart-level conormal exactness, with no invented `hExact`.
The surjectivity premise is furnished by original projective-coordinate
generation in `ComplexFibreCoordinatePolynomialExtension`. -/
theorem originalComplexFibreChartKernelDifferential_exact
    (i : Fin (C.dimension + 1)) :
    Function.Exact
      (originalComplexFibreChartKernelDifferential C σ i)
      (complexFibreCoordinatePolynomialExtension C σ i).toKaehler :=
  originalAffineKernelDifferential_exact
    (complexFibreCoordinatePolynomialExtension C σ i)

/-- Surjectivity of the actual polynomial chart's Kähler projection. -/
theorem originalComplexFibreChartKaehlerProjection_surjective
    (i : Fin (C.dimension + 1)) :
    Function.Surjective
      (complexFibreCoordinatePolynomialExtension C σ i).toKaehler :=
  originalAffineKaehlerProjection_surjective
    (complexFibreCoordinatePolynomialExtension C σ i)

end ArithCoh.Archimedean

module

public import RequestProject.Archimedean.ComplexFibreAnalyticSerrePerfectPairing
public import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticCohomologyScalars

/-!
# The actual GAGA H¹ map paired with the oriented analytic Serre trace

This module connects the original evaluation/Ext-derived complex-linear GAGA
map to the newly proved analytic Serre perfect pairing, using the *actual*
complementary-holomorphic coefficient carrier. The resulting functional is
not postulated, and its value is the original oriented wedge integral on
harmonic representatives, with exactly the proved factor 2 * Complex.I.

The target is the dual of ComplexFibreComplementaryHolomorphicSections,
not yet the dual of H⁰(ω ⊗ L⁻¹). This module does not claim that the
complementary coefficients have been identified with the geometric Serre
dual sheaf, that the algebraic trace agrees with this integral, or that
GAGA is bijective. Injectivity and surjectivity of the composite functional
are shown equivalent to the corresponding properties of the original H¹
GAGA map, without assuming either property.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance actualGagaSerrePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (hL : LocallyRankOne L)
  (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The original algebraic-to-holomorphic H¹ map, followed by the
constructed, perfect analytic pairing. No GAGA equiv is used in this
construction, and its coefficient space is the genuine chart/Jacobian
complementary-holomorphic space. -/
def gagaActualSerreFunctional :
    (modAb (complexLine C σ L)).H' 1 ⊤ →ₗ[ℂ]
      Module.Dual ℂ (ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :=
  (complexFibreIntegratedSheafH1EquivComplementaryDual C σ hSmooth L
    P A H hL).toLinearMap.comp
      (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C σ L hSmooth 1)

/-- Evaluation of the genuine composite against a complementary holomorphic
section is exactly the previously constructed sheaf-H¹ Serre pairing,
with no independent comparison data. -/
theorem gagaActualSerreFunctional_apply
    (x : (modAb (complexLine C σ L)).H' 1 ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    (gagaActualSerreFunctional C σ hSmooth L hL P A H x) t =
      complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H
        ((complexFibreIntegratedH1EquivSheafH1 C σ hSmooth L P A H hL).symm
          (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C σ L hSmooth 1 x)) t :=
  complexFibreIntegratedSheafH1EquivComplementaryDual_apply
    C σ hSmooth L P A H hL _ t

/-- The exact coefficient formula carries the oriented 2i factor.
The algebraic input is mapped through the actual GAGA evaluation map;
only its analytic image enters the previously verified Hermitian pairing. -/
theorem gagaActualSerreFunctional_eq_twoI_inner
    (x : (modAb (complexLine C σ L)).H' 1 ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    (gagaActualSerreFunctional C σ hSmooth L hL P A H x) t =
      (2 * Complex.I) *
        ⟪(complexFibreIntegratedH1EquivComplementaryHolomorphic
            C σ hSmooth L H P A).symm t,
          (complexFibreIntegratedH1EquivSheafH1 C σ hSmooth L P A H hL).symm
            (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
              C σ L hSmooth 1 x)⟫_ℂ := by
  rw [gagaActualSerreFunctional_apply]
  exact complexFibreIntegratedAnalyticSerrePairing_apply
    C σ hSmooth L P A H _ t

/-- The same functional is the literal oriented chartwise integral
against the harmonic representative of the analytified algebraic class.
This pins down the 2i sign and normalization via the already proved
integral theorem, rather than stipulating a compatible scalar. -/
theorem gagaActualSerreFunctional_eq_orientedIntegral
    (x : (modAb (complexLine C σ L)).H' 1 ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    (gagaActualSerreFunctional C σ hSmooth L hL P A H x) t =
      complexFibreHarmonicSerrePairing C σ hSmooth L P A H
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
          (complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H
            ((complexFibreIntegratedH1EquivSheafH1 C σ hSmooth L P A H hL).symm
              (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
                C σ L hSmooth 1 x))))
        (complexFibreComplementaryHolomorphicToHarmonicOne
          C σ hSmooth L P A H t) := by
  rw [gagaActualSerreFunctional_apply]
  exact complexFibreIntegratedAnalyticSerrePairing_eq_orientedIntegral
    C σ hSmooth L P A H _ t

/-- Analytic Serre perfectness introduces no additional H¹ injectivity
obstruction: the kernel of the actual composite vanishes exactly when
the kernel of the original GAGA map does. -/
theorem gagaActualSerreFunctional_injective_iff :
    Function.Injective (gagaActualSerreFunctional C σ hSmooth L hL P A H) ↔
      Function.Injective
        (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C σ L hSmooth 1) := by
  constructor
  · intro hf x y hxy
    apply hf
    exact congrArg (complexFibreIntegratedSheafH1EquivComplementaryDual
      C σ hSmooth L P A H hL) hxy
  · intro hf x y hxy
    apply hf
    exact (complexFibreIntegratedSheafH1EquivComplementaryDual
      C σ hSmooth L P A H hL).injective hxy

/-- The same precise equivalence for H¹ surjectivity: the established
analytic Serre perfect pairing by itself cannot create missing GAGA
surjectivity. -/
theorem gagaActualSerreFunctional_surjective_iff :
    Function.Surjective (gagaActualSerreFunctional C σ hSmooth L hL P A H) ↔
      Function.Surjective
        (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C σ L hSmooth 1) := by
  let e := complexFibreIntegratedSheafH1EquivComplementaryDual
    C σ hSmooth L P A H hL
  let f := complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
    C σ L hSmooth 1
  change Function.Surjective (e.toLinearMap.comp f) ↔ Function.Surjective f
  constructor
  · intro hf y
    obtain ⟨x, hx⟩ := hf (e y)
    refine ⟨x, e.injective ?_⟩
    exact hx
  · intro hf z
    obtain ⟨y, rfl⟩ := e.surjective z
    obtain ⟨x, hx⟩ := hf y
    exact ⟨x, congrArg e hx⟩

end ArithCoh.Archimedean

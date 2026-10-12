module

public import RequestProject.Archimedean.GagaActualSerreFunctional
public import RequestProject.Archimedean.ComplexFibreLiteralSerreIntegral

/-!
# The actual algebraic H1 evaluation map inside the metric-free Serre integral

This identifies the existing evaluation/Ext-induced H1 comparison, paired
with the proved genuine analytic Serre perfect form, with an integral of the
original smooth harmonic representative against the original complementary
holomorphic coefficient. The integral itself has no metric in its definition.

The missing geometric identification of that coefficient with H0(omegaAdj/L)
and equality with the algebraic residue trace remain open. This theorem does
not assert GAGA bijectivity or an integral determinant-line comparison.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance gagaLiteralSerrePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (hL : LocallyRankOne L)
  (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Exact analytic realization of the ORIGINAL algebraic H1 comparison,
with its oriented cup/wedge density rather than a metric-dependent Riesz
functional or an arbitrary algebraic-to-analytic isomorphism. -/
theorem gagaActualSerreFunctional_eq_literalSerreIntegral
    (x : (modAb (complexLine C σ L)).H' 1 ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    (gagaActualSerreFunctional C σ hSmooth L hL P A H x) t =
      complexFibreLiteralSerreIntegral C σ hSmooth L P
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
          (complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H
            ((complexFibreIntegratedH1EquivSheafH1 C σ hSmooth L P A H hL).symm
              (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
                C σ L hSmooth 1 x)))) t := by
  calc
    (gagaActualSerreFunctional C σ hSmooth L hL P A H x) t =
        complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H
          ((complexFibreIntegratedH1EquivSheafH1 C σ hSmooth L P A H hL).symm
            (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
              C σ L hSmooth 1 x)) t :=
      gagaActualSerreFunctional_apply C σ hSmooth L hL P A H x t
    _ = _ := complexFibreIntegratedAnalyticSerrePairing_eq_literalSerreIntegral
      C σ hSmooth L P A H _ t

end ArithCoh.Archimedean

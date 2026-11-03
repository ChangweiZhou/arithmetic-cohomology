module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexFourierCorrection
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNFourierCoefficientBridge

set_option autoImplicit false

/-!
# The ORIGINAL bounded complex DtN Fourier defect has ZERO constant output

The true compact-exterior normal obeys Stokes' zero-flux identity.
The genuine two-sided Fourier |D| also annihilates the constant.
Hence the original real smooth-core Fourier remainder Q_geom has
zero zeroth coefficient.

We propagate that exact original geometric identity through
the PREVIOUSLY constructed norm extension to all REAL Haar L²,
using density of original harmonic exterior traces. Applying the
canonical real/imaginary complexification then yields the same
zero-frequency law on the FULL COMPLEX two-sided Haar space.

This is a needed original geometric mean-zero statement for the
jump operator. No arbitrary perturbation or zero-mode projection
assumption appears. It is not a determinant formula.

Source-only; no Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance complexGeometricMeanTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- On EVERY REAL Haar input, the genuine bounded geometric
Fourier correction has zero zeroth coefficient, obtained by
extending the literal geometric Stokes identity from the
ORIGINAL dense harmonic exterior domain. -/
theorem complexFibreActualExteriorBoundedFourierDefectReal_coeff_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) :
    coeff (((complexFibreActualExteriorBoundedFourierDefectReal
      C σ hSmooth P A j a b hab hAj hBj x : E) : HC)) 0 = 0 := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let Q := complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj
  have hClosed : IsClosed {y : E | coeff ((Q y : E) : HC) 0 = 0} :=
    isClosed_eq
      ((continuous_coeff 0).comp
        (continuous_subtype_val.comp Q.continuous))
      continuous_const
  have hCore (v : T.domain) :
      coeff ((Q (v : E) : E) : HC) 0 = 0 := by
    have hQ := complexFibreActualExteriorBoundedFourierDefect_ofCore
      C σ hSmooth P A j a b hab hAj hBj v
    have hQreal := complexFibreActualExteriorBoundedFourierDefectReal_apply
      C σ hSmooth P A j a b hab hAj hBj (v : E)
    rw [hQreal, hQ]
    exact complexFibreActualExteriorDtNFourierDefect_mean_zero
      C σ hSmooth P A j a hAj v
  exact (complexFibreActualExteriorRealDtNCore_denseInRealHaar
    C σ hSmooth P A j a hAj).induction hCore hClosed x

/-- On FULL COMPLEX Haar L² the canonical actual bounded
geometric Fourier defect has zero Fourier constant coefficient.
Both imaginary and real data are covered, including complex
linear combinations not in the original real harmonic trace set. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_coeff_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : HC) :
    coeff (complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj x) 0 = 0 := by
  let Q := complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj
  have hRe :=
    complexFibreActualExteriorBoundedFourierDefectReal_coeff_zero
      C σ hSmooth P A j a b hab hAj hBj
        (haarRealPartToE x)
  have hIm :=
    complexFibreActualExteriorBoundedFourierDefectReal_coeff_zero
      C σ hSmooth P A j a b hab hAj hBj
        (haarImagPartToE x)
  change coeff (realHaarOperatorComplexification Q x) 0 = 0
  rw [realHaarOperatorComplexification_apply, coeff_add, coeff_smul]
  rw [hRe, hIm]
  ring

end ArithCoh.Archimedean
end

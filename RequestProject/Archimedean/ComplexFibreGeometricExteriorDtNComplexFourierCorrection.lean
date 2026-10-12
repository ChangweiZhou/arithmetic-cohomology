module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealBoundedFourier
public import RequestProject.Archimedean.WentworthHaarRealOperatorComplexificationReality

set_option autoImplicit false

/-!
# COMPLEX-linear ORIGINAL bounded geometric DtN Fourier correction

The real compact-surface harmonic exterior DtN has an ORIGINAL
real-Haar bounded correction Q_geom=Λ_ext-|D|. Its construction
from the true two-circle Wronskian and signed Parseval also proves
independence from the outer radius used as a norm-estimation cutoff.

We extend this SAME real operator to full complex two-sided Haar
L² canonically, and prove:

* literal complex-linearity, inherited from a general, explicit
  real/imaginary Haar decomposition;
* equality with the actual original geometric Fourier defect on
  every smooth REAL harmonic-exterior DtN core element;
* a quantitative operator-norm bound depending only on the
  original two-circle bound and the fixed Haar real projection;
* independence of the auxiliary outer cutoff.

No independently postulated complex Fourier perturbation appears.
This is not yet the actual UNBOUNDED complex geometric DtN graph
or its jump zeta determinant; that requires complexifying the
closed unbounded domain and proving its comparison on the true
complex harmonic source.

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

local instance complexGeometricCorrectionTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Canonical full-complex original geometric Fourier remainder
Q_geom=Λ_ext-|D|, extending the REAL compact-surface remainder
with no arbitrary complex operator choice. -/
def complexFibreActualExteriorBoundedFourierDefectComplex
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    HC →L[ℂ] HC :=
  realHaarOperatorComplexification
    (complexFibreActualExteriorBoundedFourierDefectReal
      C σ hSmooth P A j a b hab hAj hBj)

/-- EXACT recovery of the real bounded geometric Fourier
correction from the complexified map on EVERY real-Haar input. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_real
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) :
    complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj (x : HC) =
      ((complexFibreActualExteriorBoundedFourierDefectReal
        C σ hSmooth P A j a b hab hAj hBj x : E) : HC) :=
  realHaarOperatorComplexification_of_real
    (complexFibreActualExteriorBoundedFourierDefectReal
      C σ hSmooth P A j a b hab hAj hBj) x

/-- On the TRUE original harmonic exterior core, this complex
operator agrees with the ACTUAL ORIGINAL exterior scaled normal
minus full two-sided Fourier |D|, not merely with a bounded model. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_ofCore
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).domain) :
    complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj
        (((v : E) : HC)) =
    complexFibreActualExteriorDtNFourierDefect
      C σ hSmooth P A j a hAj v := by
  rw [complexFibreActualExteriorBoundedFourierDefectComplex_real,
    complexFibreActualExteriorBoundedFourierDefectReal_apply]
  exact complexFibreActualExteriorBoundedFourierDefect_ofCore
    C σ hSmooth P A j a b hab hAj hBj v

/-- Uniform quantitative norm of the full-complex Q_geom, with
the exact two-circle original geometric remainder bound. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_opNorm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ‖complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj‖ ≤
      (2 * ‖haarRealPartToE‖) * (2 / (b - a)) := by
  let B := complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj
  have hB := complexFibreActualExteriorBoundedFourierDefectReal_opNorm_le
    C σ hSmooth P A j a b hab hAj hBj
  have hFactor : 0 ≤ 2 * ‖haarRealPartToE‖ := by positivity
  calc
    ‖complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj‖ ≤
      (2 * ‖haarRealPartToE‖) * ‖B‖ :=
      realHaarOperatorComplexification_opNorm_le B
    _ ≤ (2 * ‖haarRealPartToE‖) * (2 / (b - a)) :=
      mul_le_mul_of_nonneg_left hB hFactor

/-- COMPLEX Q_geom has no dependence on the auxiliary outer
norm-estimation radius: this is inherited from the SAME genuine
bounded REAL geometric correction on its dense original domain. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_outerRadius_independent
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b₁ b₂ : ℝ) (hab₁ : a < b₁) (hab₂ : a < b₂)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hB₁j : Metric.closedBall (0 : ℂ) (Real.exp b₁) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hB₂j : Metric.closedBall (0 : ℂ) (Real.exp b₂) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b₁ hab₁ hAj hB₁j =
    complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b₂ hab₂ hAj hB₂j := by
  exact congrArg realHaarOperatorComplexification
    (complexFibreActualExteriorBoundedFourierDefectReal_outerRadius_independent
      C σ hSmooth P A j a b₁ b₂ hab₁ hab₂ hAj hB₁j hB₂j)

end ArithCoh.Archimedean
end

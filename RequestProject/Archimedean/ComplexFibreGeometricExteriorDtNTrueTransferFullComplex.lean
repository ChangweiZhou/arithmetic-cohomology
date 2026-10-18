module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNTrueTransferFullReal
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexFourierCorrection
public import RequestProject.Archimedean.ComplexFibreExteriorContinuationComplexHaar
public import RequestProject.Archimedean.WentworthHaarRealOperatorComplexificationReality
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Exact original geometric DtN/continuation identity on COMPLEX Haar L²

The real original compact-exterior Dirichlet-to-Neumann correction
and the original real inner-to-outer harmonic restriction have
separately been complexified canonically on the genuine full
two-sided complex probability-Haar circle Hilbert space.

The real source identity (constructed from the original smooth
compact harmonic exterior + two-circle Wronskians, then extended
by real-L² density) is now recombined for the TRUE real and
imaginary Haar components. There is NO new hypothesis or
independently assigned complex Fourier perturbation:

  sinh(|n| L) coeff(Q_geom,C f,n)
     = |n|*(exp(-|n| L) coeff(f,n)
              - coeff(E_R,C^{-1} f,n)).

All n∈ℤ, including n=0, are covered; Stokes proves separately
that the coefficient of Q_geom,C at n=0 vanishes exactly.

Next is to solve this identity into the explicitly summable
T_epsilon and a second small diagonal annulus factor, on the
same physical radius epsilon=exp(a-b). This has NOT yet been
asserted in this file.

SOURCE ONLY — no Lean/lake compilation, CI, or axiom audit.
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

local instance originalComplexTransferFullTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Nonconditional source-level equality of the true original
compact-surface bounded geometric exterior DtN correction with
its actual geometrically constructed complex harmonic outer
continuation, at every signed Fourier frequency.

Proof: canonical REAL/IMAG decomposition on original Haar L² and
the proved real compact-exterior Wronskian identity. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_twoCircle
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : HC) (n : ℤ) :
    (Real.sinh (frequency n * (b-a)) : ℂ) *
      coeff (complexFibreActualExteriorBoundedFourierDefectComplex
        C σ hSmooth P A j a b hab hAj hBj x) n =
    (frequency n : ℂ) *
      ((Real.exp (-(frequency n * (b-a))) : ℂ) * coeff x n -
        coeff (complexFibreExteriorContinuationFullComplexHaar
          C σ hSmooth P A j a b hab.le hBj x) n) := by
  let B := complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj
  let R := complexFibreExteriorContinuationFullRealEndomorphism
    C σ hSmooth P A j a b hab.le hBj
  let xr : E := haarRealPartToE x
  let xi : E := haarImagPartToE x
  let alpha : ℂ := (Real.sinh (frequency n * (b-a)) : ℂ)
  let beta : ℂ := (frequency n : ℂ)
  let gamma : ℂ := (Real.exp (-(frequency n * (b-a))) : ℂ)
  have hr :
      alpha * coeff ((B xr : E) : HC) n =
        beta * (gamma * coeff ((xr : E) : HC) n -
          coeff ((R xr : E) : HC) n) :=
    complexFibreActualExteriorBoundedFourierDefectReal_twoCircle
      C σ hSmooth P A j a b hab hAj hBj xr n
  have hi :
      alpha * coeff ((B xi : E) : HC) n =
        beta * (gamma * coeff ((xi : E) : HC) n -
          coeff ((R xi : E) : HC) n) :=
    complexFibreActualExteriorBoundedFourierDefectReal_twoCircle
      C σ hSmooth P A j a b hab hAj hBj xi n
  have hQ :
      coeff (complexFibreActualExteriorBoundedFourierDefectComplex
        C σ hSmooth P A j a b hab hAj hBj x) n =
      coeff ((B xr : E) : HC) n +
        Complex.I * coeff ((B xi : E) : HC) n := by
    change coeff (realHaarOperatorComplexification B x) n = _
    rw [realHaarOperatorComplexification_apply, coeff_add, coeff_smul]
    rfl
  have hR :
      coeff (complexFibreExteriorContinuationFullComplexHaar
        C σ hSmooth P A j a b hab.le hBj x) n =
      coeff ((R xr : E) : HC) n +
        Complex.I * coeff ((R xi : E) : HC) n := by
    change coeff (realHaarOperatorComplexification R x) n = _
    rw [realHaarOperatorComplexification_apply, coeff_add, coeff_smul]
    rfl
  have hx := congrArg (fun y : HC => coeff y n)
    (haarReal_add_I_im x)
  rw [coeff_add, coeff_smul] at hx
  change alpha *
      coeff (complexFibreActualExteriorBoundedFourierDefectComplex
        C σ hSmooth P A j a b hab hAj hBj x) n =
    beta * (gamma * coeff x n -
      coeff (complexFibreExteriorContinuationFullComplexHaar
        C σ hSmooth P A j a b hab.le hBj x) n)
  rw [hQ, hR, ← hx]
  linear_combination hr + Complex.I * hi

end ArithCoh.Archimedean
end

module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNTrueTransferCore

set_option autoImplicit false

/-!
# Original geometric two-circle DtN identity on ALL real Haar L²

The previous theorem proves the exact physical two-circle Wronskian
identity for the bounded extension Q_geom of the actual original
compact-surface exterior DtN, on the original dense harmonic core.

Here both sides are continuous functions of the SAME real-valued
Haar L² input, because Q_geom and the original outer continuation
E_R^{-1} have already been independently constructed as true
bounded REAL endomorphisms. Closedness of their coefficientwise
equality and density of the original smooth harmonic DtN domain
extend the exact identity to EVERY real Haar L² datum:

  sinh(m(b-a)) coeff(Q_geom f,n)
   = m*(exp(-m(b-a))*coeff(f,n) - coeff(E_R^{-1} f,n)).

This is a substantive operator identification at every Fourier
coefficient, not a renamed theorem assuming the equality. It is
not yet a Fredholm determinant or the full two-sided plumbing
jump normal.

Source-only. No Lean/lake compilation, CI, or axiom audit.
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

local instance originalRealTransferFullTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Exact TRUE original geometric DtN bounded correction versus
the TRUE original harmonic outer restriction on the complete
REAL-valued circle Haar L², in each of the full signed
integer Fourier modes including the physical constant mode.

Unlike an assumed DtN normal-to-transfer statement, this is
derived by density from the ORIGINAL compact-surface smooth
harmonic exterior equation and continuation graph. -/
theorem complexFibreActualExteriorBoundedFourierDefectReal_twoCircle
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) (n : ℤ) :
    (Real.sinh (frequency n * (b-a)) : ℂ) *
       coeff (((complexFibreActualExteriorBoundedFourierDefectReal
         C σ hSmooth P A j a b hab hAj hBj x : E) : HC)) n =
    (frequency n : ℂ) *
      ((Real.exp (-(frequency n * (b-a))) : ℂ) *
        coeff ((x : E) : HC) n -
        coeff (((complexFibreExteriorContinuationFullRealEndomorphism
          C σ hSmooth P A j a b hab.le hBj x : E) : HC)) n) := by
  let Q := complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj
  let R := complexFibreExteriorContinuationFullRealEndomorphism
    C σ hSmooth P A j a b hab.le hBj
  let alpha : ℂ := (Real.sinh (frequency n * (b-a)) : ℂ)
  let beta : ℂ := (frequency n : ℂ)
  let gamma : ℂ := (Real.exp (-(frequency n * (b-a))) : ℂ)
  let S : Set E :=
    {y | alpha * coeff ((Q y : E) : HC) n =
      beta * (gamma * coeff ((y : E) : HC) n -
              coeff ((R y : E) : HC) n)}
  have hQ : Continuous (fun y : E => coeff ((Q y : E) : HC) n) :=
    (continuous_coeff n).comp
      (continuous_subtype_val.comp Q.continuous)
  have hR : Continuous (fun y : E => coeff ((R y : E) : HC) n) :=
    (continuous_coeff n).comp
      (continuous_subtype_val.comp R.continuous)
  have hId : Continuous (fun y : E => coeff ((y : E) : HC) n) :=
    (continuous_coeff n).comp continuous_subtype_val
  have hLeft :
      Continuous (fun y : E =>
        alpha * coeff ((Q y : E) : HC) n) :=
    continuous_const.mul hQ
  have hRight :
      Continuous (fun y : E =>
        beta * (gamma * coeff ((y : E) : HC) n -
                coeff ((R y : E) : HC) n)) :=
    continuous_const.mul (continuous_const.mul hId |>.sub hR)
  have hClosed : IsClosed S := isClosed_eq hLeft hRight
  have hCore (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).domain) : (v : E) ∈ S := by
    exact complexFibreActualExteriorBoundedFourierDefectReal_core_twoCircle
      C σ hSmooth P A j a b hab hAj hBj v n
  exact (complexFibreActualExteriorRealDtNCore_denseInRealHaar
    C σ hSmooth P A j a hAj).induction hCore hClosed x

end ArithCoh.Archimedean
end

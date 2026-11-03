module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNTrueTransferFullComplex
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexZeroMode

set_option autoImplicit false

/-!
# Original COMPLEX unbounded geometric exterior normal: exact two-circle law

The canonical complexification of the ORIGINAL compact Riemann
surface's closed real harmonic exterior DtN graph was already
realized as a densely defined closed complex LinearPMap with
the full genuine two-sided Fourier H¹ domain.

Its normal on EVERY such boundary datum, not merely on the
original smooth source, now satisfies the SAME exact two-circle
Fourier identity proved by the ORIGINAL geometric normal plus
original harmonic outer restriction:

 sinh(|n|L)*(coeff(Lambda_geom,C f,n)-|n| coeff(f,n))
   = |n|*(exp(-|n|L)*coeff(f,n) - coeff(E_R,C^{-1} f,n)).

This is on the genuine geometric complexified normal domain,
with no assumed normal-to-transfer identity. The physical mode
zero is separately killed by the original global constant and
Stokes formula.  A subsequent theorem must identify the
TWO-SIDED plumbing jump normal, not merely one exterior cap.

SOURCE ONLY. No compilation or recursive axiom audit.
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
local notation "HC" => WentworthCircle.H

local instance originalUnboundedNormalTransferTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Exact physical two-circle Fourier equation for the ORIGINAL
complexified compact-exterior scaled normal, on its ENTIRE
maximal signed-Haar H¹ unbounded graph domain. The outer value
is the previously constructed actual geometric continuation;
it is never replaced by a free Fourier multiplier. -/
theorem complexFibreActualExteriorComplexDtNPartial_twoCircle_normal
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : absDDomain) (n : ℤ) :
    (Real.sinh (frequency n * (b-a)) : ℂ) *
      (coeff (complexFibreActualExteriorComplexDtNPartial
        C σ hSmooth P A j a b hab hAj hBj
        ⟨f.val, by
          rw [complexFibreActualExteriorComplexDtNPartial_domain_eq
            C σ hSmooth P A j a b hab hAj hBj]
          exact f.property⟩) n -
       (frequency n : ℂ) * coeff f.val n) =
    (frequency n : ℂ) *
      ((Real.exp (-(frequency n * (b-a))) : ℂ) * coeff f.val n -
        coeff (complexFibreExteriorContinuationFullComplexHaar
          C σ hSmooth P A j a b hab.le hBj f.val) n) := by
  let Q := complexFibreActualExteriorBoundedFourierDefectComplex
    C σ hSmooth P A j a b hab hAj hBj
  have hDifference :
      coeff (complexFibreActualExteriorComplexDtNPartial
        C σ hSmooth P A j a b hab hAj hBj
        ⟨f.val, by
          rw [complexFibreActualExteriorComplexDtNPartial_domain_eq
            C σ hSmooth P A j a b hab hAj hBj]
          exact f.property⟩) n -
      (frequency n : ℂ) * coeff f.val n =
      coeff (Q f.val) n := by
    rw [complexFibreActualExteriorComplexDtNPartial_apply
      C σ hSmooth P A j a b hab hAj hBj f,
      coeff_add, coeff_absD]
    ring
  rw [hDifference]
  exact complexFibreActualExteriorBoundedFourierDefectComplex_twoCircle
    C σ hSmooth P A j a b hab hAj hBj f.val n

end ArithCoh.Archimedean
end

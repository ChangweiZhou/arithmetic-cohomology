module

public import RequestProject.Archimedean.WentworthActualGeometricDtNRankOneDecomposition
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexPartialOperator

set_option autoImplicit false

/-!
# ORIGINAL closed geometric exterior normal = Fourier |D| plus two rank-one series

The genuine compact-exterior Dirichlet-to-Neumann partial operator
was obtained by complexifying the ORIGINAL real harmonic exterior
graph closure.  Its maximal H¹ action was already proved to equal
|D|+Q_geom,C.  The preceding original-geometric, same-witness
Wronskian argument identifies Q_geom,C with TWO fully constructed
signed-Haar operator-valued rank-one series.

This file now installs that comparison DIRECTLY ON THE ACTUAL
UNBOUNDED CLOSED GEOMETRIC OPERATOR and gives a quantitative
graph perturbation estimate with the original physical radius
epsilon=exp(a-b).

The source is ONE compact exterior cap. It is NOT the actual
two-sided plumbing Neumann jump: a second curve, the involution
zw=t, boundary orientation and arclength conventions, then
the primed zeta determinant are still independent obligations.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthForward

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H

local instance actualClosedRankOneActionTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- On the ORIGINAL closed complexified compact-surface exterior
DtN's ENTIRE genuine signed Fourier H¹ domain, the normal is
exactly the universal |D|, plus a small annular diagonal A,
minus the ORIGINAL geometry-linked signed-Haar nuclear transfer T.

This is an equality of ACTUAL ORIGINAL geometric operator values,
not a definition of the geometric operator by a Fourier formula. -/
theorem complexFibreActualExteriorComplexDtNPartial_action_eq_rankOne
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : absDDomain) :
    complexFibreActualExteriorComplexDtNPartial
      C σ hSmooth P A j a b hab hAj hBj
      ⟨f.val, by
        rw [complexFibreActualExteriorComplexDtNPartial_domain_eq
          C σ hSmooth P A j a b hab hAj hBj]
        exact f.property⟩ =
      absD f +
        signedHaarAnnulusDiagonalTotal (Real.exp (a-b)) f.val -
        complexFibreGeometricSignedHaarTransferOperator
          C σ hSmooth P A j a b hab.le hBj
            (Real.exp (a-b)) f.val := by
  rw [complexFibreActualExteriorComplexDtNPartial_apply
    C σ hSmooth P A j a b hab hAj hBj f,
    complexFibreActualExteriorBoundedFourierDefectComplex_eq_rankOne_annulus_sub_transfer
      C σ hSmooth P A j a b hab hAj hBj]
  simp only [ContinuousLinearMap.sub_apply]
  abel

/-- Original closed complexified compact-exterior DtN normal
differs from the physical signed-Haar |D| by an operator
bounded by explicit TWO-SIDED rank-one nuclear masses:
O(epsilon²) diagonal + O(epsilon) outer transfer. -/
theorem complexFibreActualExteriorComplexDtNPartial_rankOne_error_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : absDDomain) :
    ‖complexFibreActualExteriorComplexDtNPartial
        C σ hSmooth P A j a b hab hAj hBj
        ⟨f.val, by
          rw [complexFibreActualExteriorComplexDtNPartial_domain_eq
            C σ hSmooth P A j a b hab hAj hBj]
          exact f.property⟩ - absD f‖ ≤
      (4 * (Real.exp (a-b))^2/(1-Real.exp (a-b))^3 +
        (2 * ‖haarRealPartToE‖) *
          (4 * Real.exp (a-b)/(1-Real.exp (a-b))^3)) *
        ‖f.val‖ := by
  let Q := complexFibreActualExteriorBoundedFourierDefectComplex
    C σ hSmooth P A j a b hab hAj hBj
  have hEval : ‖Q f.val‖ ≤ ‖Q‖ * ‖f.val‖ :=
    Q.le_opNorm f.val
  have hMass :=
    complexFibreActualExteriorBoundedFourierDefectComplex_rankOne_opNorm_le
      C σ hSmooth P A j a b hab hAj hBj
  have hNonneg : 0 ≤ ‖f.val‖ := norm_nonneg f.val
  have hBound :
      ‖Q f.val‖ ≤
      (4 * (Real.exp (a-b))^2/(1-Real.exp (a-b))^3 +
       (2 * ‖haarRealPartToE‖) *
         (4 * Real.exp (a-b)/(1-Real.exp (a-b))^3)) *
           ‖f.val‖ :=
    hEval.trans (mul_le_mul_of_nonneg_right hMass hNonneg)
  rw [complexFibreActualExteriorComplexDtNPartial_apply
    C σ hSmooth P A j a b hab hAj hBj f]
  simpa only [add_sub_cancel_left] using hBound

end ArithCoh.Archimedean
end

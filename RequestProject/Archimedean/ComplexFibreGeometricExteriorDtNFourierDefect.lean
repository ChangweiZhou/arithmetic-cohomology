module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNSobolevCore
public import RequestProject.Archimedean.WentworthCircleAbsDGraph
public import Mathlib.Tactic.Abel

set_option autoImplicit false

/-!
# ACTUAL original geometric exterior DtN minus the two-sided Fourier |D|

On the exact original smooth harmonic-exterior boundary domain, the
true geometric DtN is a real-linear map into the ambient complex
Haar circle space, as is the genuine two-sided |n| multiplier.
Their difference is now a CONSTRUCTED real-linear map, not an
arbitrary Green-positive Q parameter.

Green positivity of the actual exterior DtN yields a precise
relative lower quadratic-form inequality. NO bounded extension of
the difference to L² is claimed; that PDE/pseudodifferential bound,
along with the correct domain comparison, is still the bottleneck
before Kato-Rellich, the shifted Robin resolvent and Wentworth
Proposition 3.5.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

/-- The previously proved maximal |D| is a genuine COMPLEX-linear
operator on its full two-sided weighted Fourier domain. -/
def absDLinear : absDDomain →ₗ[ℂ] H where
  toFun := absD
  map_add' := absD_add
  map_smul' := absD_smul

end ArithCoh.Archimedean.WentworthCircle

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

local instance geometricDtNFourierTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The LITERAL original-surface exterior DtN minus the exact
two-sided Fourier |D|, on the ORIGINAL smooth real geometric domain.
The codomain is complex H viewed over ℝ; preservation of the REAL
Fourier subspace has not yet been shown. No L² boundedness assumed. -/
def complexFibreActualExteriorDtNFourierDefect
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain →ₗ[ℝ] HC :=
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  (E.subtype.comp T.toFun) -
    ((absDLinear.restrictScalars ℝ).comp
      (complexFibreActualExteriorRealDtNCoreToAbsD
        C σ hSmooth P A j b hBj))

/-- Exact operator identity Λ = |D| + Q on the actual
original geometric REAL harmonic-exterior boundary domain. -/
theorem complexFibreActualExteriorDtNFourierDefect_reconstruct
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    absD (complexFibreActualExteriorRealDtNCoreToAbsD
      C σ hSmooth P A j b hBj v) +
    complexFibreActualExteriorDtNFourierDefect
      C σ hSmooth P A j b hBj v =
    (((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj) v : E) : HC) := by
  change absD (complexFibreActualExteriorRealDtNCoreToAbsD
      C σ hSmooth P A j b hBj v) +
    ((((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj) v : E) : HC) -
      absD (complexFibreActualExteriorRealDtNCoreToAbsD
        C σ hSmooth P A j b hBj v)) = _
  abel

/-- The original compact-surface Green energy gives the exact
positive quadratic form of |D|+the TRUE geometric defect Q.
No boundedness of Q or Fourier diagonalization is assumed. -/
theorem complexFibreActualExteriorDtNFourierDefect_green_nonneg
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    0 ≤ (inner ℂ (((v : E) : HC))
      (absD (complexFibreActualExteriorRealDtNCoreToAbsD
        C σ hSmooth P A j b hBj v) +
       complexFibreActualExteriorDtNFourierDefect
        C σ hSmooth P A j b hBj v)).re := by
  rw [complexFibreActualExteriorDtNFourierDefect_reconstruct]
  exact complexFibreActualExteriorRealDtNRealOperator_nonneg
    C σ hSmooth P A j b hBj v

/-- Exact relative lower form estimate for the TRUE geometric
Fourier remainder on the original harmonic exterior core. -/
theorem complexFibreActualExteriorDtNFourierDefect_form_lower
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    -(inner ℂ (((v : E) : HC))
      (absD (complexFibreActualExteriorRealDtNCoreToAbsD
        C σ hSmooth P A j b hBj v))).re ≤
     (inner ℂ (((v : E) : HC))
       (complexFibreActualExteriorDtNFourierDefect
         C σ hSmooth P A j b hBj v)).re := by
  have h := complexFibreActualExteriorDtNFourierDefect_green_nonneg
    C σ hSmooth P A j b hBj v
  rw [inner_add_right, Complex.add_re] at h
  linarith

end ArithCoh.Archimedean

end

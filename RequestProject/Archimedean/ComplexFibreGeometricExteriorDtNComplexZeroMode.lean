module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexPartialOperator
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNConstantKernel
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexMean

set_option autoImplicit false

/-!
# The original complexified geometric exterior DtN: exact zero mode

For Wentworth's determinant normalization the constant Fourier
mode must not be tacitly removed.  It is a genuine geometric
constant on the compact surface and its ORIGINAL normal is zero.

Combining the actual real constant harmonic source with the
complexified real-graph construction, we show that the COMPLEX
closed geometric DtN operator annihilates the full constant Haar
mode.  We separately prove that its output has vanishing constant
Fourier coefficient for EVERY input in the maximal complex H¹
domain, by combining the actual Stokes-based geometric bounded
correction and the true signed |D| mean-zero law.

These are original-geometry zero-mode statements, not a
determinant, jump-operator identity, or ad hoc mean-zero projection.
Source-only candidate; no compilation or recursive axiom audit.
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

local instance complexDtNZeroTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Original GLOBAL harmonic constant (mode 0) survives the
canonical real-graph complexification, with the original zero
exterior scaled normal; no formal constant-vector kernel is
assumed. -/
theorem complexFibreActualExteriorComplexifiedClosedDtNGraph_constant
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a : ℝ)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ((mode 0 : HC), (0 : HC)) ∈
      complexFibreActualExteriorComplexifiedClosedDtNGraph
        C σ hSmooth P A j a hAj := by
  have hRe :
      haarRealPartToE (mode 0 : HC) =
      wentworthConstantRealBoundary := by
    change haarRealPartToE
      ((wentworthConstantRealBoundary : realBoundarySubspace) : HC) =
        wentworthConstantRealBoundary
    exact haarRealPartToE_fixed wentworthConstantRealBoundary
  have hIm :
      haarImagPartToE (mode 0 : HC) =
      (0 : realBoundarySubspace) := by
    change haarImagPartToE
      ((wentworthConstantRealBoundary : realBoundarySubspace) : HC) = 0
    exact haarImagPartToE_real_zero wentworthConstantRealBoundary
  change
    (haarRealPartToE (mode 0 : HC),
     haarRealPartToE (0 : HC)) ∈
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j a hAj).closure.graph ∧
    (haarImagPartToE (mode 0 : HC),
     haarImagPartToE (0 : HC)) ∈
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j a hAj).closure.graph
  constructor
  · simpa only [hRe, map_zero] using
      complexFibreActualExteriorRealDtNRealOperator_closure_constant_graph
        C σ hSmooth P A j a hAj
  · simpa only [hIm, map_zero] using
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j a hAj).closure.graph.zero_mem

/-- Actual ORIGINAL complexified closed harmonic DtN kills the
physical unit constant vector, not just its Fourier coefficient.
This is the correct geometric zero mode for primed determinants. -/
theorem complexFibreActualExteriorComplexDtNPartial_constant_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorComplexDtNPartial
      C σ hSmooth P A j a b hab hAj hBj
      ⟨mode 0, by
        rw [complexFibreActualExteriorComplexDtNPartial_domain_eq
          C σ hSmooth P A j a b hab hAj hBj]
        exact mode_mem_domain 0⟩ = 0 := by
  let T := complexFibreActualExteriorComplexDtNPartial
    C σ hSmooth P A j a b hab hAj hBj
  have hPair : ((mode 0 : HC), (0 : HC)) ∈ T.graph := by
    rw [complexFibreActualExteriorComplexDtNPartial_graph_eq]
    exact (complexFibreActualExteriorComplexDtNGraph_mem_iff
      C σ hSmooth P A j a b hab hAj hBj _).mpr
      (complexFibreActualExteriorComplexifiedClosedDtNGraph_constant
        C σ hSmooth P A j a hAj)
  have hDom : (mode 0 : HC) ∈ T.domain := by
    rw [complexFibreActualExteriorComplexDtNPartial_domain_eq]
    exact mode_mem_domain 0
  exact ((LinearPMap.image_iff hDom).mpr hPair).symm

/-- The normal of EVERY genuine complexified closed geometric
DtN boundary datum has zero Fourier mean.  The |D| contribution
is zero by its signed frequency definition; the Q_geom
contribution is zero by original compact-exterior Stokes. -/
theorem complexFibreActualExteriorComplexDtNPartial_normal_mean_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : absDDomain) :
    coeff (complexFibreActualExteriorComplexDtNPartial
      C σ hSmooth P A j a b hab hAj hBj
      ⟨f.val, by
        rw [complexFibreActualExteriorComplexDtNPartial_domain_eq
          C σ hSmooth P A j a b hab hAj hBj]
        exact f.property⟩) 0 = 0 := by
  rw [complexFibreActualExteriorComplexDtNPartial_apply
    C σ hSmooth P A j a b hab hAj hBj f, coeff_add,
    absD_mean_zero,
    complexFibreActualExteriorBoundedFourierDefectComplex_coeff_zero
      C σ hSmooth P A j a b hab hAj hBj f.val]
  ring

/-- The original complex geometric bounded correction has
no spurious action on the physical constant mode. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_constant_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj (mode 0) = 0 := by
  have hK := complexFibreActualExteriorComplexDtNPartial_constant_zero
    C σ hSmooth P A j a b hab hAj hBj
  have hA := complexFibreActualExteriorComplexDtNPartial_apply
    C σ hSmooth P A j a b hab hAj hBj
      (⟨mode 0, mode_mem_domain 0⟩ : absDDomain)
  rw [hK, absD_mode, frequency_zero, Complex.ofReal_zero, zero_smul,
    zero_add] at hA
  exact hA.symm

end ArithCoh.Archimedean
end

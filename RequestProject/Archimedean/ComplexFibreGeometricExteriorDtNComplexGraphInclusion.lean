module

public import RequestProject.Archimedean.WentworthOriginalGeometricH1CoreClosed
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexFourierCorrection

set_option autoImplicit false

/-!
# Genuine compact-exterior closed DtN graph: complex Haar forward inclusion

The old real graph-core theorem is about the ACTUAL compact-fibre
harmonic exterior, not a free Fourier perturbation.  This module
complexifies that particular minimal CLOSED real graph by taking
the real and imaginary Haar boundary/normal parts separately.

It then proves that EVERY point of the resulting geometric complex
graph belongs to the true maximal complex signed-Fourier |D| graph
with the ORIGINAL bounded complexified geometric correction Q_geom.

This is the forward half of the complex unbounded DtN domain bridge.
The reverse containment, identification with arbitrary original
complex harmonic representatives, and Wentworth's physical jump
identity are separate mathematical assertions.  Nothing here
asserts a determinant formula.

Source-only candidate.  No Lean/lake compilation or axiom audit.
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

local instance complexifiedActualGraphTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The literal complexification of the original CLOSED real
compact-exterior harmonic DtN graph. Both components are tested
against the SAME actual geometric minimal closure, not a
postulated Fourier or complex operator domain. -/
def complexFibreActualExteriorComplexifiedClosedDtNGraph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a : ℝ)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Set (HC × HC) :=
  {z |
      (haarRealPartToE z.1, haarRealPartToE z.2) ∈
        (complexFibreActualExteriorRealDtNRealOperator
          C σ hSmooth P A j a hAj).closure.graph ∧
      (haarImagPartToE z.1, haarImagPartToE z.2) ∈
        (complexFibreActualExteriorRealDtNRealOperator
          C σ hSmooth P A j a hAj).closure.graph}

/-- The original geometric COMPLEXIFIED unbounded closed graph
embeds into the maximal actual complex Fourier-plus-Q_geom graph.
The nontrivial geometric ingredient is the previously constructed
two-mode Euler realization of the entire real H¹ core.

In particular this does NOT replace the original geometric
normal by a freely chosen Fourier multiplier. -/
theorem complexFibreActualExteriorComplexifiedClosedDtNGraph_le_fourier
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (z : HC × HC)
    (hz : z ∈ complexFibreActualExteriorComplexifiedClosedDtNGraph
      C σ hSmooth P A j a hAj) :
    (z.1, z.2 -
        complexFibreActualExteriorBoundedFourierDefectComplex
          C σ hSmooth P A j a b hab hAj hBj z.1) ∈
      absDGraph := by
  let B := complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj
  let Q := complexFibreActualExteriorBoundedFourierDefectComplex
    C σ hSmooth P A j a b hab hAj hBj
  let xr : E := haarRealPartToE z.1
  let xi : E := haarImagPartToE z.1
  let yr : E := haarRealPartToE z.2
  let yi : E := haarImagPartToE z.2
  obtain ⟨hr, hi⟩ := hz
  have hOriginal :=
    complexFibreActualExteriorDtNClosure_eq_maxFourierGraph_originalH1
      C σ hSmooth P A j a b hab hAj hBj
  rw [hOriginal] at hr hi
  have hr' :=
    (complexFibreActualExteriorDtNMaxFourierGraph_mem_iff
      C σ hSmooth P A j a b hab hAj hBj
      (xr, yr)).mp hr
  have hi' :=
    (complexFibreActualExteriorDtNMaxFourierGraph_mem_iff
      C σ hSmooth P A j a b hab hAj hBj
      (xi, yi)).mp hi
  have hReal :
      (((xr : E) : HC), ((yr : E) : HC) - ((B xr : E) : HC)) ∈
        absDGraph := by
    simpa only [complexFibreActualExteriorBoundedFourierDefectReal_apply]
      using hr'
  have hImag :
      (((xi : E) : HC), ((yi : E) : HC) - ((B xi : E) : HC)) ∈
        absDGraph := by
    simpa only [complexFibreActualExteriorBoundedFourierDefectReal_apply]
      using hi'
  have hSum :
      (((xr : E) : HC) + Complex.I • ((xi : E) : HC),
       (((yr : E) : HC) - ((B xr : E) : HC)) +
         Complex.I •
           (((yi : E) : HC) - ((B xi : E) : HC))) ∈
        absDGraph := by
    intro n
    simp only [coeff_add, coeff_smul, coeff_sub]
    rw [hReal n, hImag n]
    ring
  have hQ :
      Q z.1 = ((B xr : E) : HC) +
        Complex.I • ((B xi : E) : HC) := by
    change realHaarOperatorComplexification B z.1 = _
    exact realHaarOperatorComplexification_apply B z.1
  have hPair :
      (((xr : E) : HC) + Complex.I • ((xi : E) : HC),
       (((yr : E) : HC) - ((B xr : E) : HC)) +
         Complex.I •
           (((yi : E) : HC) - ((B xi : E) : HC))) =
      (z.1, z.2 - Q z.1) := by
    apply Prod.ext
    · exact haarReal_add_I_im z.1
    · calc
        ((yr : HC) - (B xr : HC)) +
            Complex.I • ((yi : HC) - (B xi : HC)) =
          ((yr : HC) + Complex.I • (yi : HC)) -
            ((B xr : HC) + Complex.I • (B xi : HC)) := by
              rw [smul_sub]
              abel
        _ = z.2 - Q z.1 := by
          rw [haarReal_add_I_im z.2, hQ]
  rw [hPair] at hSum
  exact hSum

end ArithCoh.Archimedean
end

module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexGraphInclusion
public import RequestProject.Archimedean.WentworthHaarRealOperatorComplexificationReality
public import RequestProject.Archimedean.WentworthCircleAbsDRealProjection

set_option autoImplicit false

/-!
# COMPLEX closed geometric exterior DtN: reverse Fourier graph inclusion

The prior source established the inclusion from the complexification of
the TRUE compact-surface closed real DtN graph to the maximal two-sided
complex signed-Fourier graph with the original geometric bounded Q.

Here we prove the REVERSE inclusion: take real and imaginary parts of
a complex Fourier graph pair, use the exact reality/commutation theorem
for the physical |D| multiplier, and invoke the ACTUAL real H¹ graph
core equality. This reconstructs both original real geometric graph
pairs. Consequently, the entire complexified graph has exactly the
maximal signed-Fourier H¹ domain, and it is closed.

This is a source-level bridge for the complexified geometric operator.
The subsequent identification with the physical complex harmonic
exterior relation and Wentworth's jump operator is NOT asserted.
No determinant, Schatten regularization, or compilation claim occurs.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

/-- Real part of the complexification is EXACTLY the original
real-Haar operator applied to the original real Haar component. -/
theorem realHaarOperatorComplexification_real_component
    (B : E →L[ℝ] E) (v : HC) :
    haarRealPartToE (realHaarOperatorComplexification B v) =
      B (haarRealPartToE v) := by
  rw [realHaarOperatorComplexification_apply, map_add,
      haarRealPartToE_fixed, haarRealPartToE_I,
      haarImagPartToE_real_zero]
  simp

/-- The same exact fact for the imaginary Haar component. -/
theorem realHaarOperatorComplexification_imag_component
    (B : E →L[ℝ] E) (v : HC) :
    haarImagPartToE (realHaarOperatorComplexification B v) =
      B (haarImagPartToE v) := by
  rw [realHaarOperatorComplexification_apply, map_add,
      haarImagPartToE_real_zero, haarImagPartToE_I,
      haarRealPartToE_fixed]
  simp

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance reverseComplexActualGraphTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Reverse inclusion for the SAME genuine compact-exterior closed
geometric graph: a complex Haar graph pair for |D|+Q_geom is
precisely a pair of ORIGINAL real harmonic DtN closure graph data.

The real and imaginary pieces are obtained from the original
pointwise L² projections; their graph membership is supplied by
Fourier-domain preservation, not by an L²-density shortcut. -/
theorem complexFibreActualExteriorComplexifiedClosedDtNGraph_of_fourier
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (z : HC × HC)
    (hz : (z.1, z.2 -
        complexFibreActualExteriorBoundedFourierDefectComplex
          C σ hSmooth P A j a b hab hAj hBj z.1) ∈
        absDGraph) :
    z ∈ complexFibreActualExteriorComplexifiedClosedDtNGraph
      C σ hSmooth P A j a hAj := by
  let B := complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj
  let Q := complexFibreActualExteriorBoundedFourierDefectComplex
    C σ hSmooth P A j a b hab hAj hBj
  let xr : E := haarRealPartToE z.1
  let xi : E := haarImagPartToE z.1
  let yr : E := haarRealPartToE z.2
  let yi : E := haarImagPartToE z.2
  have hReQ : haarRealPartToE (Q z.1) = B xr := by
    change haarRealPartToE (realHaarOperatorComplexification B z.1) = _
    exact realHaarOperatorComplexification_real_component B z.1
  have hImQ : haarImagPartToE (Q z.1) = B xi := by
    change haarImagPartToE (realHaarOperatorComplexification B z.1) = _
    exact realHaarOperatorComplexification_imag_component B z.1
  have hReDiff : haarRealPartToE (z.2 - Q z.1) = yr - B xr := by
    rw [map_sub, hReQ]
    rfl
  have hImDiff : haarImagPartToE (z.2 - Q z.1) = yi - B xi := by
    rw [map_sub, hImQ]
    rfl
  have hRFour :
      (((xr : E) : HC), ((yr : E) : HC) - ((B xr : E) : HC)) ∈
        absDGraph := by
    obtain ⟨f, hf⟩ := (absDGraph_iff _).mp hz
    have hx : z.1 = f.val := congrArg Prod.fst hf
    have hy : z.2 - Q z.1 = absD f := congrArg Prod.snd hf
    have hReal :
        (realPartH z.1, realPartH (z.2 - Q z.1)) ∈ absDGraph := by
      simpa only [hx, hy] using realPartH_preserves_absDGraph f
    change (((haarRealPartToE z.1 : E) : HC),
      ((haarRealPartToE (z.2 - Q z.1) : E) : HC)) ∈
        absDGraph at hReal
    rw [hReDiff] at hReal
    simpa only [Submodule.coe_sub] using hReal
  have hIFour :
      (((xi : E) : HC), ((yi : E) : HC) - ((B xi : E) : HC)) ∈
        absDGraph := by
    have hRot :
        (((-Complex.I : ℂ) • z.1),
         ((-Complex.I : ℂ) • (z.2 - Q z.1))) ∈ absDGraph := by
      intro n
      simp only [coeff_smul]
      rw [hz n]
      ring
    obtain ⟨f, hf⟩ := (absDGraph_iff _).mp hRot
    have hx : (-Complex.I : ℂ) • z.1 = f.val :=
      congrArg Prod.fst hf
    have hy : (-Complex.I : ℂ) • (z.2 - Q z.1) = absD f :=
      congrArg Prod.snd hf
    have hImag :
        (realPartH ((-Complex.I : ℂ) • z.1),
         realPartH ((-Complex.I : ℂ) • (z.2 - Q z.1))) ∈
          absDGraph := by
      simpa only [hx, hy] using realPartH_preserves_absDGraph f
    change (((haarImagPartToE z.1 : E) : HC),
      ((haarImagPartToE (z.2 - Q z.1) : E) : HC)) ∈
        absDGraph at hImag
    rw [hImDiff] at hImag
    simpa only [Submodule.coe_sub] using hImag
  have hOriginal :=
    complexFibreActualExteriorDtNClosure_eq_maxFourierGraph_originalH1
      C σ hSmooth P A j a b hab hAj hBj
  have hRG :
      (xr, yr) ∈
        (complexFibreActualExteriorRealDtNRealOperator
          C σ hSmooth P A j a hAj).closure.graph := by
    rw [hOriginal]
    apply (complexFibreActualExteriorDtNMaxFourierGraph_mem_iff
      C σ hSmooth P A j a b hab hAj hBj (xr, yr)).mpr
    rw [← complexFibreActualExteriorBoundedFourierDefectReal_apply
      C σ hSmooth P A j a b hab hAj hBj xr]
    exact hRFour
  have hIG :
      (xi, yi) ∈
        (complexFibreActualExteriorRealDtNRealOperator
          C σ hSmooth P A j a hAj).closure.graph := by
    rw [hOriginal]
    apply (complexFibreActualExteriorDtNMaxFourierGraph_mem_iff
      C σ hSmooth P A j a b hab hAj hBj (xi, yi)).mpr
    rw [← complexFibreActualExteriorBoundedFourierDefectReal_apply
      C σ hSmooth P A j a b hab hAj hBj xi]
    exact hIFour
  exact ⟨hRG, hIG⟩

/-- Exact COMPLEX maximal H¹ geometric graph comparison, on the
original two-sided complex Haar L², for the complexification of
the actual compact-surface closed real DtN operator. -/
theorem complexFibreActualExteriorComplexifiedClosedDtNGraph_iff
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (z : HC × HC) :
    z ∈ complexFibreActualExteriorComplexifiedClosedDtNGraph
      C σ hSmooth P A j a hAj ↔
    (z.1, z.2 -
      complexFibreActualExteriorBoundedFourierDefectComplex
        C σ hSmooth P A j a b hab hAj hBj z.1) ∈ absDGraph :=
  ⟨complexFibreActualExteriorComplexifiedClosedDtNGraph_le_fourier
    C σ hSmooth P A j a b hab hAj hBj z,
   complexFibreActualExteriorComplexifiedClosedDtNGraph_of_fourier
    C σ hSmooth P A j a b hab hAj hBj z⟩

/-- Unlike an unproved complex operator closure assertion, the
ACTUAL complexified closed graph is closed because its EXACT
Fourier-plus-Q geometric representation is a continuous inverse
image of the proved closed full signed-Fourier graph. -/
theorem complexFibreActualExteriorComplexifiedClosedDtNGraph_isClosed
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    IsClosed (complexFibreActualExteriorComplexifiedClosedDtNGraph
      C σ hSmooth P A j a hAj) := by
  let Q := complexFibreActualExteriorBoundedFourierDefectComplex
    C σ hSmooth P A j a b hab hAj hBj
  have hEq :
      complexFibreActualExteriorComplexifiedClosedDtNGraph
        C σ hSmooth P A j a hAj =
      (fun z : HC × HC => (z.1, z.2 - Q z.1)) ⁻¹' absDGraph := by
    ext z
    exact complexFibreActualExteriorComplexifiedClosedDtNGraph_iff
      C σ hSmooth P A j a b hab hAj hBj z
  rw [hEq]
  exact absDGraph_closed.preimage
    (continuous_fst.prodMk
      (continuous_snd.sub (Q.continuous.comp continuous_fst)))

end ArithCoh.Archimedean
end

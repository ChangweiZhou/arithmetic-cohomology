module

public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarEstimate
public import RequestProject.Archimedean.ComplexFibreRealHarmonicExteriorSpace

set_option autoImplicit false

/-!
# Two original compact-surface real boundary values share one uniform bound

The new two-circle harmonic Robin endpoint formula requires the TWO
original values of a SINGLE real harmonic exterior scalar, computed
at two distinct actual physical circles, not a freely supplied pair.
The geometric Green mass contraction already exists for a SINGLE
outer chart cutoff. The previously proved genuine circle-value
cutoff invariance now transfers this contraction to SEPARATELY
constructed original boundary traces with their own cutoffs.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean
open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance geometricTwoCircleValueTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- UNCONDITIONAL contraction of TWO independently constructed,
ORIGINAL geometric real Haar-L² circle traces for the SAME smooth
real harmonic exterior on the compact Riemann surface. Both
cutoffs, radii and the constant Fourier mode are retained. -/
theorem complexFibreRealHarmonicExterior_twoCircle_value_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a) :
    ‖complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth)‖ ≤
    ‖complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j a hAj
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth)‖ := by
  let f₀ : complexFibreSmoothScalarSubmodule C σ hSmooth := f
  let uB := complexFibreScalarRealDiskField C σ hSmooth f₀ j b hBj
  let huB := complexFibreScalarRealDiskField_smooth C σ hSmooth f₀ j b hBj
  have hf := (mem_complexFibreRealHarmonicExteriorSpace
    C σ hSmooth P A j a f₀).mp f.property
  have hGeometric := complexFibreSmoothScalar_exterior_circle_norm_outer_le_inner
    C σ hSmooth P A f₀ hf.1 j a b hab hBj hf.2
  change ‖roundDiskTrace uB huB b‖ ≤ ‖roundDiskTrace uB huB a‖ at hGeometric
  have hOuter : complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj f₀ = roundDiskTrace uB huB b := by
    change roundDiskTrace
      (complexFibreScalarRealDiskField C σ hSmooth
        (complexFibreSmoothScalarRealPart C σ hSmooth f₀) j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth
        (complexFibreSmoothScalarRealPart C σ hSmooth f₀) j b hBj) b = _
    rw [complexFibreSmoothScalarRealPart_eq_self C σ hSmooth f₀ hf.1]
  have hInner : complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j a hAj f₀ = roundDiskTrace uB huB a := by
    have h := complexFibreSmoothScalarRealCircleTraceAt_cutoff_eq
      C σ hSmooth f₀ j a b hab hAj hBj
    rw [complexFibreSmoothScalarRealPart_eq_self C σ hSmooth f₀ hf.1] at h
    change complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j a hAj f₀ = roundDiskTrace uB huB a at h
    exact h
  rw [hOuter, hInner]
  exact hGeometric

end ArithCoh.Archimedean
end

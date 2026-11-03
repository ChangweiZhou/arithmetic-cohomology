module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorMixedNormalSymmetry
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNMonotone

set_option autoImplicit false

/-!
# MIXED Green symmetry of the ACTUAL original exterior DtN relation

The preceding producer proved true mixed boundary-normal reciprocity
for TWO globally smooth ORIGINAL real harmonic exterior scalars.
This file transfers that result to arbitrary pairs of the original
geometric real DtN relation. Their two representatives may be harmonic
outside DIFFERENT inner radii; the existing geometric harmonicity
monotonicity lemma ensures they are harmonic outside the same fixed
outer circle, so the independent two-field Green lemma applies.

In particular we do not deduce symmetry from quadratic positivity.
We use the genuine mixed global Green identity and bilinear disk
Green formula, via their separately proved compatibility with the
original compact complex-fibre chart.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCollar WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance actualMixedDtNTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The original smooth REAL circle trace is unchanged when its
input is replaced by the actual original smooth real projection.
The trace already applies the real projection internally: this
compatibility is proved by the original projection idempotence. -/
theorem complexFibreSmoothScalarRealCircleTraceAt_realPart
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (F : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj F =
    complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj
        (complexFibreSmoothScalarRealPart C σ hSmooth F) := by
  let f := complexFibreSmoothScalarRealPart C σ hSmooth F
  have hreal : ∀ p, (f.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth F
  change roundDiskTrace
      (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) b =
    roundDiskTrace
      (complexFibreScalarRealDiskField
        C σ hSmooth (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj)
      (complexFibreScalarRealDiskField_smooth
        C σ hSmooth (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj) b
  rw [complexFibreSmoothScalarRealPart_eq_self
    C σ hSmooth f hreal]

/-- Symmetry of the TRUE ORIGINAL geometric real DtN relation.
Given two independently represented (boundary value, radius-scaled
exterior normal) pairs, the mixed complex Haar-L² pairings
coincide EXACTLY. All four coordinates are in the real-valued
boundary subspace, but the equality is proved in the existing
ambient complex Haar Hilbert space to retain its normalization. -/
theorem complexFibreActualExteriorRealDtNRelation_mixed_symm
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v w : H × H)
    (hv : v ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj)
    (hw : w ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj) :
    inner ℂ v.1 w.2 = inner ℂ w.1 v.2 := by
  obtain ⟨a₁, r₁, har₁, hrb₁, F₁, hF₁, hv₁, hv₂⟩ := hv
  obtain ⟨a₂, r₂, har₂, hrb₂, F₂, hF₂, hw₁, hw₂⟩ := hw
  let f := complexFibreSmoothScalarRealPart C σ hSmooth F₁
  let g := complexFibreSmoothScalarRealPart C σ hSmooth F₂
  have hf : ∀ p, (f.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth F₁
  have hg : ∀ p, (g.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth F₂
  have hfExt :=
    (complexFibreRealHarmonicExterior_laplacian_zero_outside_closedDisk
      C σ hSmooth P A j r₁ b hrb₁ f hF₁).2
  have hgExt :=
    (complexFibreRealHarmonicExterior_laplacian_zero_outside_closedDisk
      C σ hSmooth P A j r₂ b hrb₂ g hF₂).2
  have hMixed :=
    complexFibreSmoothExteriorScaledNormal_mixed_symm
      C σ hSmooth P A j b hBj f g hf hg hfExt hgExt
  rw [hv₁, hv₂, hw₁, hw₂,
    complexFibreSmoothScalarRealCircleTraceAt_realPart
      C σ hSmooth j b hBj F₁,
    complexFibreSmoothScalarRealCircleTraceAt_realPart
      C σ hSmooth j b hBj F₂]
  exact hMixed

end ArithCoh.Archimedean
end

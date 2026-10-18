module

public import RequestProject.Archimedean.ComplexFibreRealExteriorMixedFluxSymmetry
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNCore
public import RequestProject.Archimedean.WentworthBilinearDiskTrace

set_option autoImplicit false

/-!
# Symmetry of the ACTUAL mixed exterior real circle Haar boundary pairing

From original two-field compact Green localization and the genuine
bilinear Euclidean disk Green theorem, the mixed geometric boundary
fluxes coincide for any pair of original globally smooth REAL
scalars whose original scalar Laplacians vanish on the exterior.

Here this is turned into equality of the genuine complex-Haar L²
pairings of each original real boundary value with the other's
ACTUAL radius-scaled exterior outward normal.

The sign is the negative of disk normal, and the physical factor
exp(b) multiplies both sides. No selfadjoint operator is supplied:
this is a geometric proof of MIXED trace-normal reciprocity.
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
local instance geometricMixedNormalSymmTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- For ANY two original globally smooth REAL scalar exterior-harmonic
fields, the original geometric outward normal satisfies true mixed
Haar-L² Green reciprocity. This is an equality of the original
COMPLEX Haar boundary inner products (in fact real), not merely
an inequality or a statement about a Fourier model. -/
theorem complexFibreSmoothExteriorScaledNormal_mixed_symm
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (hg : ∀ p, (g.val p).im = 0)
    (hfExt : ∀ p, p ∉
      (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b) →
      (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0)
    (hgExt : ∀ p, p ∉
      (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b) →
      (complexFibreSmoothScalarLaplacian C σ hSmooth A g).val p = 0) :
    inner ℂ
      (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj f)
      (complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j b hBj g) =
    inner ℂ
      (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj g)
      (complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j b hBj f) := by
  let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  let v := complexFibreScalarRealDiskField C σ hSmooth g j b hBj
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  have hv : ContDiff ℝ 2 v :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth g j b hBj
  have hFlux :=
    complexFibreSmoothScalar_realExterior_mixedNormalFlux_symm
      C σ hSmooth P A f g hf hg j b hBj hfExt hgExt
  have hDisk :
      inner ℂ (roundDiskTrace u hu b) (roundDiskNormalTrace v hv b) =
      inner ℂ (roundDiskTrace v hv b) (roundDiskNormalTrace u hu b) := by
    rw [roundDiskTrace_mixed_inner, roundDiskTrace_mixed_inner]
    exact congrArg (fun z : ℝ =>
      (((2 * Real.pi)⁻¹ * ((Real.exp b)⁻¹ * z) : ℝ) : ℂ)) hFlux
  have htracef := complexFibreRealSmoothTrace_eq_roundDisk
    C σ hSmooth f hf j b hBj
  have htraceg := complexFibreRealSmoothTrace_eq_roundDisk
    C σ hSmooth g hg j b hBj
  rw [htracef, htraceg]
  change inner ℂ (roundDiskTrace u hu b)
      ((Real.exp b : ℂ) • (-roundDiskNormalTrace v hv b)) =
    inner ℂ (roundDiskTrace v hv b)
      ((Real.exp b : ℂ) • (-roundDiskNormalTrace u hu b))
  rw [inner_smul_right, inner_smul_right,
    inner_neg_right, inner_neg_right]
  rw [hDisk]

end ArithCoh.Archimedean
end

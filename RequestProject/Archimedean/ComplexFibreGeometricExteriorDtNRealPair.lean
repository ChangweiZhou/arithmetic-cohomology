module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRelation
public import RequestProject.Archimedean.WentworthCircleRealSubspace

set_option autoImplicit false

/-!
# The ORIGINAL geometric exterior DtN relation has two REAL boundary coordinates

The preceding genuine geometric relation was correctly left as a
relation before normal-trace uniqueness. Its first coordinate is
already the original real boundary trace of a real smooth scalar.
The second coordinate is ALSO real-valued: the actual exterior normal
is the real radial derivative of the original real Cartesian field,
embedded by the SAME original Haar-L² periodic trace construction.

This structural fact is needed before treating the relation as a
REAL linear relation, forming its operator graph, or complexifying it.
In particular, reality is not supplied as a caller hypothesis.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

open WentworthCollar WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance realDtNRelationTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual scaled exterior normal of ANY original smooth real
scalar lies in the genuine closed REAL-valued Haar-L² subspace, with
the original radius and outward-normal sign unchanged. -/
theorem complexFibreSmoothExteriorScaledNormal_mem_realBoundary
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothExteriorScaledNormalAt
      C σ hSmooth j b hBj f ∈ realBoundarySubspace := by
  let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  let hu := complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  let v := logPullback u
  let hv := contDiff_logPullback hu
  let hper := logPullback_periodic u
  have hnormal : innerNormalTrace v hv hper (Real.exp b)
      (Real.exp_ne_zero b) ∈ realBoundarySubspace := by
    unfold innerNormalTrace
    exact periodicTrace_mem_realBoundarySubspace
      (innerNormal v (Real.exp b))
      (innerNormal_continuous hv (Real.exp b) (Real.exp_ne_zero b))
      (innerNormal_periodic hv hper (Real.exp b) (Real.exp_ne_zero b))
  have hneg : -innerNormalTrace v hv hper (Real.exp b)
      (Real.exp_ne_zero b) ∈ realBoundarySubspace :=
    realBoundarySubspace.neg_mem hnormal
  have hscaled :
      Real.exp b • (-innerNormalTrace v hv hper (Real.exp b)
        (Real.exp_ne_zero b)) ∈ realBoundarySubspace :=
    realBoundarySubspace.smul_mem (Real.exp b) hneg
  simpa only [complexFibreSmoothExteriorScaledNormalAt,
    roundDiskNormalTrace, innerNormalTrace,
    Complex.real_smul] using hscaled

/-- Every pair of the actual original geometric exterior DtN
relation has BOTH coordinates in the original closed real-valued
Haar-L² boundary space. In particular, complexification cannot be
silently identified with the real relation. -/
theorem complexFibreActualExteriorRealDtNRelation_components_real
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : H × H)
    (hv : v ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj) :
    v.1 ∈ realBoundarySubspace ∧ v.2 ∈ realBoundarySubspace := by
  obtain ⟨a, r, har, hrb, F, hF, hv₁, hv₂⟩ := hv
  constructor
  · rw [hv₁]
    exact complexFibreOriginalSmoothRealTrace_mem_realBoundarySubspace
      C σ hSmooth P A j b hBj F
  · rw [hv₂]
    exact complexFibreSmoothExteriorScaledNormal_mem_realBoundary
      C σ hSmooth j b hBj
        (complexFibreSmoothScalarRealPart C σ hSmooth F)

end ArithCoh.Archimedean
end

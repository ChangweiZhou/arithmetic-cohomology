module

public import RequestProject.Archimedean.WentworthCircleTraceLinear
public import RequestProject.Archimedean.ComplexFibreScalarRealDiskIntegrals

set_option autoImplicit false

/-! The actual original scalar's constructed Cartesian trace is a real linear
map. The cutoff is fixed by the coordinate disk, independently of the field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCollar WentworthCircle
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarCircleTraceLinearTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

 theorem complexFibreScalarRealDiskField_add
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreScalarRealDiskField C σ hSmooth (f + g) j b hBj =
      complexFibreScalarRealDiskField C σ hSmooth f j b hBj +
        complexFibreScalarRealDiskField C σ hSmooth g j b hBj := by
  funext p
  let z := complexCoordinate p
  let ψ := chartCompactTargetCutoff (complexFibreLineFrameTarget C σ hSmooth O j)
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj
  let q := (complexFibreLineFrameChart C σ hSmooth O j).symm z
  change (ψ z • (f.val q + g.val q)).re = (ψ z • f.val q).re + (ψ z • g.val q).re
  rw [smul_add, Complex.add_re]

 theorem complexFibreScalarRealDiskField_real_smul
    (r : ℝ) (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreScalarRealDiskField C σ hSmooth (r • f) j b hBj =
      r • complexFibreScalarRealDiskField C σ hSmooth f j b hBj := by
  funext p
  let z := complexCoordinate p
  let ψ := chartCompactTargetCutoff (complexFibreLineFrameTarget C σ hSmooth O j)
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj
  let q := (complexFibreLineFrameChart C σ hSmooth O j).symm z
  change (ψ z • (r • f.val q)).re = r • (ψ z • f.val q).re
  rw [smul_comm, Complex.smul_re]

/-- Real linear circle trace of an original smooth scalar, in the genuine
probability-Haar complex L² space viewed as a real vector space. -/
def complexFibreScalarCircleTraceLinearMap
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) (t : ℝ) :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℝ] H where
  toFun f := roundDiskTrace (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
    (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) t
  map_add' f g := by
    simpa only [complexFibreScalarRealDiskField_add] using roundDiskTrace_add
      (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
      (complexFibreScalarRealDiskField C σ hSmooth g j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth g j b hBj) t
  map_smul' r f := by
    simpa only [complexFibreScalarRealDiskField_real_smul] using roundDiskTrace_real_smul r
      (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) t

end ArithCoh.Archimedean
end

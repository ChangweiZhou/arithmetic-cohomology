module

public import RequestProject.Archimedean.ComplexFibrePartitionChartSupport
public import RequestProject.Archimedean.ChartSupportedCoefficientTest
public import RequestProject.Archimedean.ComplexFibreIntegratedFormCompletion
public import RequestProject.Archimedean.ComplexFibrePartitionDbar

/-!
# Actual finite chart tests for all smooth line-valued one-forms

The tests retain the literal partition-weighted evaluation at 1 of the original
form. On the global Dolbeault image they equal the already checked dbar tests.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionFormTestPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def complexFibrePartitionFormTest
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) :=
  chartSupportedCoefficientTest
    (complexFibrePartitionChartWeight C σ hSmooth L P i)
    (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i)
    (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth L P i)
    ((complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i).trans
      (complexFibrePartitionChartCompact_subset C σ hSmooth L P i))
    (complexFibreLine01CoefficientRepresentative C σ hSmooth L
      (complexFibreOpenLineOneTopEquiv C σ hSmooth L f) i.val)
    (complexFibreLine01CoefficientRepresentative_spec C σ hSmooth L
      (complexFibreOpenLineOneTopEquiv C σ hSmooth L f) i.val).1

theorem complexFibrePartitionFormTest_apply
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibrePartitionFormTest C σ hSmooth L P i f z =
      P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) •
        f.val i.val ⟨z, hz, mem_univ _⟩ 1 := by
  change complexFibrePartitionChartWeight C σ hSmooth L P i z •
    complexFibreLine01CoefficientRepresentative C σ hSmooth L
      (complexFibreOpenLineOneTopEquiv C σ hSmooth L f) i.val z = _
  rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz]
  rw [(complexFibreLine01CoefficientRepresentative_spec C σ hSmooth L
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L f) i.val).2 ⟨z, hz⟩]
  rfl

theorem complexFibrePartitionFormTest_apply_of_notMem
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    {z : ℂ} (hz : z ∉ (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibrePartitionFormTest C σ hSmooth L P i f z = 0 := by
  classical
  change complexFibrePartitionChartWeight C σ hSmooth L P i z •
    complexFibreLine01CoefficientRepresentative C σ hSmooth L
      (complexFibreOpenLineOneTopEquiv C σ hSmooth L f) i.val z = (0 : ℂ)
  simp only [complexFibrePartitionChartWeight, if_neg hz, zero_smul]

theorem complexFibrePartitionFormTest_tsupport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    tsupport (complexFibrePartitionFormTest C σ hSmooth L P i f) ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i :=
  (chartSupportedCoefficientTest_tsupport _ _ _ _ _ _).trans
    (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i)

def complexFibrePartitionFormTestLinear
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) where
  toFun := complexFibrePartitionFormTest C σ hSmooth L P i
  map_add' f g := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionFormTest C σ hSmooth L P i (f + g) z =
      complexFibrePartitionFormTest C σ hSmooth L P i f z +
        complexFibrePartitionFormTest C σ hSmooth L P i g z
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · rw [complexFibrePartitionFormTest_apply C σ hSmooth L P i (f + g) hz,
        complexFibrePartitionFormTest_apply C σ hSmooth L P i f hz,
        complexFibrePartitionFormTest_apply C σ hSmooth L P i g hz]
      exact smul_add _ _ _
    · rw [complexFibrePartitionFormTest_apply_of_notMem C σ hSmooth L P i (f + g) hz,
        complexFibrePartitionFormTest_apply_of_notMem C σ hSmooth L P i f hz,
        complexFibrePartitionFormTest_apply_of_notMem C σ hSmooth L P i g hz, add_zero]
  map_smul' a f := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionFormTest C σ hSmooth L P i (a • f) z =
      a • complexFibrePartitionFormTest C σ hSmooth L P i f z
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · rw [complexFibrePartitionFormTest_apply C σ hSmooth L P i (a • f) hz,
        complexFibrePartitionFormTest_apply C σ hSmooth L P i f hz]
      exact smul_comm (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z))
        a (f.val i.val ⟨z, hz, mem_univ _⟩ 1)
    · rw [complexFibrePartitionFormTest_apply_of_notMem C σ hSmooth L P i (a • f) hz,
        complexFibrePartitionFormTest_apply_of_notMem C σ hSmooth L P i f hz, smul_zero]

def complexFibreFiniteFormL2Coordinates
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ →ₗ[ℂ] (P.frames → ChartL2) :=
  LinearMap.pi (fun i =>
    (chartTestL2Linear (complexFibreLineFrameTarget C σ hSmooth L i.val)).comp
      (complexFibrePartitionFormTestLinear C σ hSmooth L P i))

theorem complexFibrePartitionFormTest_dbar
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibrePartitionFormTest C σ hSmooth L P i
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) =
    complexFibrePartitionDbarTest C σ hSmooth L P i f := by
  apply TestFunction.ext
  intro z
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · rw [complexFibrePartitionFormTest_apply C σ hSmooth L P i _ hz,
      complexFibrePartitionDbarTest_apply C σ hSmooth L P i f hz]
  · rw [complexFibrePartitionFormTest_apply_of_notMem C σ hSmooth L P i _ hz]
    exact (image_eq_zero_of_notMem_tsupport (fun hs => hz
      ((complexFibrePartitionDbarTest C σ hSmooth L P i f).tsupport_subset hs))).symm

theorem complexFibreFiniteFormL2Coordinates_dbar
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    complexFibreFiniteFormL2Coordinates C σ hSmooth L P
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) i =
    chartTestL2 (complexFibrePartitionDbarTest C σ hSmooth L P i f) := by
  change chartTestL2 (complexFibrePartitionFormTest C σ hSmooth L P i _) = _
  rw [complexFibrePartitionFormTest_dbar]

end ArithCoh.Archimedean

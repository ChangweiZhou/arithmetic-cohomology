module

public import RequestProject.Archimedean.ComplexFibrePartitionChartSupport
public import RequestProject.Archimedean.ChartSupportedCoefficientTest
public import RequestProject.Archimedean.ComplexFibreOpenLineDbar

/-!
# Actual global smooth line sections localized as chart test functions

The coefficients come from the original section. Their representatives are
multiplied by the proved smooth supported partition pullbacks; values in the
chart equal the literal weight times the original coefficient, while all
values outside the target are zero. Consequently the construction is linear
despite the arbitrary choice of a smooth representative.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionCoefficientTestPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def complexFibrePartitionCoefficientTest
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) :=
  chartSupportedCoefficientTest
    (complexFibrePartitionChartWeight C σ hSmooth L P i)
    (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i)
    (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth L P i)
    ((complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i).trans
      (complexFibrePartitionChartCompact_subset C σ hSmooth L P i))
    (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val)
    (by simpa only [complexFibreOpenLineFrameChart_target, Opens.coe_top,
      preimage_univ, inter_univ] using
        (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i.val).1)

theorem complexFibrePartitionCoefficientTest_apply
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibrePartitionCoefficientTest C σ hSmooth L P i f z =
      P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) •
        f.val i.val ⟨z, hz, mem_univ _⟩ := by
  change complexFibrePartitionChartWeight C σ hSmooth L P i z •
    complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z = _
  rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz]
  rw [(complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i.val).2
    ⟨z, hz, mem_univ _⟩]

theorem complexFibrePartitionCoefficientTest_apply_of_notMem
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    {z : ℂ} (hz : z ∉ (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibrePartitionCoefficientTest C σ hSmooth L P i f z = 0 := by
  classical
  change complexFibrePartitionChartWeight C σ hSmooth L P i z •
    complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z = (0 : ℂ)
  simp only [complexFibrePartitionChartWeight, if_neg hz, zero_smul]

theorem complexFibrePartitionCoefficientTest_tsupport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    tsupport (complexFibrePartitionCoefficientTest C σ hSmooth L P i f) ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i :=
  (chartSupportedCoefficientTest_tsupport _ _ _ _ _ _).trans
    (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i)

def complexFibrePartitionCoefficientTestLinear
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) where
  toFun := complexFibrePartitionCoefficientTest C σ hSmooth L P i
  map_add' f g := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionCoefficientTest C σ hSmooth L P i (f + g) z =
      complexFibrePartitionCoefficientTest C σ hSmooth L P i f z +
        complexFibrePartitionCoefficientTest C σ hSmooth L P i g z
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i (f + g) hz,
        complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i f hz,
        complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i g hz]
      exact smul_add _ _ _
    · rw [complexFibrePartitionCoefficientTest_apply_of_notMem C σ hSmooth L P i (f + g) hz,
        complexFibrePartitionCoefficientTest_apply_of_notMem C σ hSmooth L P i f hz,
        complexFibrePartitionCoefficientTest_apply_of_notMem C σ hSmooth L P i g hz, add_zero]
  map_smul' a f := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionCoefficientTest C σ hSmooth L P i (a • f) z =
      a • complexFibrePartitionCoefficientTest C σ hSmooth L P i f z
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i (a • f) hz,
        complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i f hz]
      exact smul_comm (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z))
        a (f.val i.val ⟨z, hz, mem_univ _⟩)
    · rw [complexFibrePartitionCoefficientTest_apply_of_notMem C σ hSmooth L P i (a • f) hz,
        complexFibrePartitionCoefficientTest_apply_of_notMem C σ hSmooth L P i f hz, smul_zero]

end ArithCoh.Archimedean

module

public import RequestProject.Archimedean.ComplexFibreGlobalChartL2Lift

/-! Reconstruction from the original partition-weighted coefficients.
The proof uses the actual line-frame descent law and sum of partition weights.
The larger receiving cutoff cancels on the proved analysis support. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionChartReconstructionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

theorem complexFibrePartitionCoefficientTest_support_targetCutoff (j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    tsupport (complexFibrePartitionCoefficientTest C σ hSmooth L P j f) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j) := by
  intro x hx
  apply subset_tsupport
  apply Function.mem_support.mpr
  rw [complexFibrePartitionTargetCutoff_eq_one C σ hSmooth L P j
    (complexFibrePartitionCoefficientTest_tsupport C σ hSmooth L P j f hx)]
  exact one_ne_zero

theorem complexFibreGlobalChartTestSection_partitionCoefficient (j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i).target}) :
    (complexFibreGlobalChartTestSection C σ hSmooth L j.val
      (complexFibrePartitionCoefficientTest C σ hSmooth L P j f)).val i z =
      P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z.val) • f.val i z := by
  rw [complexFibreGlobalChartTestSection_apply]
  exact complexFibrePartitionCoefficientTest_transport C σ hSmooth L P f i j z.property.1

theorem complexFibreGlobalChartTestSection_sum_partition
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    (∑ j : P.frames, complexFibreGlobalChartTestSection C σ hSmooth L j.val
      (complexFibrePartitionCoefficientTest C σ hSmooth L P j f)) = f := by
  classical
  apply Subtype.ext
  funext i z
  simp only [Submodule.coe_sum, Finset.sum_apply]
  simp only [complexFibreGlobalChartTestSection_partitionCoefficient]
  rw [← Finset.sum_smul, P.sum_one, one_smul]

theorem complexFibreGlobalChartTestLift_sum_partition
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    (∑ j : P.frames, complexFibreGlobalChartTestLift C σ hSmooth L j.val
      (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j)
      (chartCoefficientTestOnPlane (complexFibrePartitionCoefficientTest C σ hSmooth L P j f))) = f := by
  classical
  calc
    _ = ∑ j : P.frames, complexFibreGlobalChartTestSection C σ hSmooth L j.val
        (complexFibrePartitionCoefficientTest C σ hSmooth L P j f) := by
      apply Finset.sum_congr rfl
      intro j _
      exact complexFibreGlobalChartTestLift_largerCutoff C σ hSmooth L P j _
        (complexFibrePartitionCoefficientTest_support_targetCutoff C σ hSmooth L P j f)
    _ = f := complexFibreGlobalChartTestSection_sum_partition C σ hSmooth L P f

end ArithCoh.Archimedean

module

public import RequestProject.Archimedean.ComplexFibreGlobalChartTests
public import RequestProject.Archimedean.ComplexFibrePartitionCoefficientTest

/-!
# Actual finite decomposition into compact chart tests

The given smooth section is reconstructed from its own partition-weighted
coefficients through the constructed global chart-test lift. No extension or
decomposition hypothesis is introduced. Applying the original differential
gives the corresponding finite decomposition of its actual boundary.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartTestDecompositionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

theorem complexFibreGlobalChartTest_partitionCoefficient_apply
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).target}) :
    (complexFibreGlobalChartTest C σ hSmooth L i.val
      (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)).val j z =
      P.weight i ((complexFibreLineFrameChart C σ hSmooth L j).symm z.val) •
        f.val j z := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  rw [complexFibreGlobalChartTest_apply]
  by_cases hp : (φ j).symm z.val ∈ (φ i.val).source
  · have ht := (φ i.val).map_source hp
    have hpoint := (φ i.val).left_inv hp
    have hz : z.val ∈
        ((complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).symm.trans
          (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i.val)).source :=
      ⟨z.property, hp, mem_univ _⟩
    have hf := f.property.2 j i.val z.val hz
    dsimp only [φ] at hp ht hpoint
    simp only [complexFibreGlobalChartTestCoefficient, if_pos hp]
    rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i f ht,
      hpoint]
    rw [hf]
    exact mul_smul_comm
      (P.weight i ((complexFibreLineFrameChart C σ hSmooth L j).symm z.val))
      (complexFibreLineFrameCoefficient C σ hSmooth L j i.val z.val)
      (f.val i.val ⟨(complexFibreLineFrameChart C σ hSmooth L i.val)
        ((complexFibreLineFrameChart C σ hSmooth L j).symm z.val), ht, mem_univ _⟩)
  · have hw : P.weight i ((φ j).symm z.val) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hp (P.support i hs))
    dsimp only [φ] at hp hw
    simp only [complexFibreGlobalChartTestCoefficient, if_neg hp, hw, zero_smul]

/-- The original smooth section is a finite sum of its own compact chart
tests, lifted through the genuine frame transitions. -/
theorem complexFibreGlobalChartTest_partition_sum
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    (∑ i : P.frames, complexFibreGlobalChartTest C σ hSmooth L i.val
      (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)) = f := by
  classical
  apply Subtype.ext
  funext j z
  simp only [Submodule.coe_sum, Finset.sum_apply]
  simp_rw [complexFibreGlobalChartTest_partitionCoefficient_apply]
  rw [← Finset.sum_smul, P.sum_one, one_smul]

/-- The finite chart-test decomposition is respected by the actual original
line Dolbeault differential. -/
theorem complexFibreOpenLineDbar_globalChartTest_partition_sum
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    (∑ i : P.frames, complexFibreOpenLineDbar C σ hSmooth L ⊤
      (complexFibreGlobalChartTest C σ hSmooth L i.val
        (complexFibrePartitionCoefficientTest C σ hSmooth L P i f))) =
      complexFibreOpenLineDbar C σ hSmooth L ⊤ f := by
  rw [← map_sum, complexFibreGlobalChartTest_partition_sum]

end ArithCoh.Archimedean

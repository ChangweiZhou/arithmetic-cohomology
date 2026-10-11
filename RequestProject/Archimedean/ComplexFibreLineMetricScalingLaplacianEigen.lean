module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingLaplacian
public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveDegreeComparison

/-! The actual normalized completion unitary preserves each eigenvalue of
the original degree-zero unbounded Laplacian under H ↦ d H. Both domain
conditions are transported by the proved original operator maps. No spectral
array, eigenbasis indexing equivalence, or heat comparison is supplied. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricLaplacianEigenPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "T0" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "T1" => complexFibreIntegratedDbarOperator C σ hSmooth L P A Hd
local notation "U" => complexFibreLineL2LineMetricScaleUnitary C σ hSmooth L P A H d hd
local notation "L0" => complexFibreIntegratedWeakLaplacianEigenspace C σ hSmooth L P A H
local notation "L1" => complexFibreIntegratedWeakLaplacianEigenspace C σ hSmooth L P A Hd

/-- An actual original unbounded eigenvector transports with the same eigenvalue. -/
theorem complexFibreIntegratedWeakLaplacianEigen_lineMetricScale_forward
    (lam : ℂ) (x : E0) (hx : x ∈ L0 lam) : U x ∈ L1 lam := by
  obtain ⟨hx0, hy0, he0⟩ :=
    (complexFibreIntegratedWeakLaplacianEigenspace_mem
      C σ hSmooth L P A H lam x).mp hx
  have hx1 := (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
    C σ hSmooth L P A H d hd x).mp hx0
  have hy1 := (complexFibreIntegratedLaplacianSecondDomain_lineMetricScale_iff
    C σ hSmooth L P A H d hd x hx0).mp hy0
  apply (complexFibreIntegratedWeakLaplacianEigenspace_mem
    C σ hSmooth L P A Hd lam (U x)).mpr
  refine ⟨hx1, hy1, ?_⟩
  calc
    (T1).adjoint ⟨T1 ⟨U x, hx1⟩, hy1⟩ =
        U ((T0).adjoint ⟨T0 ⟨x, hx0⟩, hy0⟩) :=
      complexFibreIntegratedLaplacian_lineMetricScale_apply
        C σ hSmooth L P A H d hd x hx0 hy0
    _ = U (lam • x) := congrArg U he0
    _ = lam • U x := (U).map_smul lam x

/-- Exact eigenspace membership equivalence, including both unbounded domain
conditions. The reverse implication follows by injectivity of the actual U. -/
theorem complexFibreIntegratedWeakLaplacianEigen_lineMetricScale_iff
    (lam : ℂ) (x : E0) : x ∈ L0 lam ↔ U x ∈ L1 lam := by
  constructor
  · exact complexFibreIntegratedWeakLaplacianEigen_lineMetricScale_forward
      C σ hSmooth L P A H d hd lam x
  · intro hx1
    obtain ⟨hx1, hy1, he1⟩ :=
      (complexFibreIntegratedWeakLaplacianEigenspace_mem
        C σ hSmooth L P A Hd lam (U x)).mp hx1
    have hx0 := (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
      C σ hSmooth L P A H d hd x).mpr hx1
    have hy0 := (complexFibreIntegratedLaplacianSecondDomain_lineMetricScale_iff
      C σ hSmooth L P A H d hd x hx0).mpr hy1
    apply (complexFibreIntegratedWeakLaplacianEigenspace_mem
      C σ hSmooth L P A H lam x).mpr
    refine ⟨hx0, hy0, ?_⟩
    apply (U).injective
    calc
      U ((T0).adjoint ⟨T0 ⟨x, hx0⟩, hy0⟩) =
          (T1).adjoint ⟨T1 ⟨U x, hx1⟩, hy1⟩ :=
        (complexFibreIntegratedLaplacian_lineMetricScale_apply
          C σ hSmooth L P A H d hd x hx0 hy0).symm
      _ = lam • U x := he1
      _ = U (lam • x) := ((U).map_smul lam x).symm

end ArithCoh.Archimedean

module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingAdjoint

/-! Domain-exact transport of the original degree-zero product dbar* dbar.
Both unbounded domain conditions and the literal two-step action are retained.
The claim follows from the derived original dbar and Hilbert-adjoint transports;
no Laplacian or eigenvalue equivalence is assumed. No spectrum is asserted. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricLaplacianPointTopology :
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
local notation "V" => complexFibreFormL2LineMetricScaleUnitary C σ hSmooth L P H d hd

/-- Once the first domain witness is transported, the second domain condition
is exactly the proved adjoint-domain condition on the transported derivative. -/
theorem complexFibreIntegratedLaplacianSecondDomain_lineMetricScale_iff
    (x : E0) (hx : x ∈ (T0).domain) :
    T0 ⟨x, hx⟩ ∈ (T0).adjoint.domain ↔
      T1 ⟨U x, (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
        C σ hSmooth L P A H d hd x).mp hx⟩ ∈ (T1).adjoint.domain := by
  rw [complexFibreIntegratedDbarOperator_lineMetricScale_apply]
  exact complexFibreIntegratedDbarAdjoint_domain_lineMetricScale_iff
    C σ hSmooth L P A H d hd (T0 ⟨x, hx⟩)

/-- Equality of the full literal domains of the two unbounded products,
expressed without introducing another Laplacian model. -/
theorem complexFibreIntegratedLaplacian_domain_lineMetricScale_iff (x : E0) :
    (∃ hx : x ∈ (T0).domain, T0 ⟨x, hx⟩ ∈ (T0).adjoint.domain) ↔
      (∃ hx1 : U x ∈ (T1).domain, T1 ⟨U x, hx1⟩ ∈ (T1).adjoint.domain) := by
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨(complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
      C σ hSmooth L P A H d hd x).mp hx,
      (complexFibreIntegratedLaplacianSecondDomain_lineMetricScale_iff
        C σ hSmooth L P A H d hd x hx).mp hy⟩
  · rintro ⟨hx1, hy1⟩
    have hx : x ∈ (T0).domain :=
      (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
        C σ hSmooth L P A H d hd x).mpr hx1
    exact ⟨hx, (complexFibreIntegratedLaplacianSecondDomain_lineMetricScale_iff
      C σ hSmooth L P A H d hd x hx).mpr hy1⟩

/-- The actual two-step unbounded Laplacian action commutes with U.
Both domain proofs are derived from the original domain proofs. -/
theorem complexFibreIntegratedLaplacian_lineMetricScale_apply
    (x : E0) (hx : x ∈ (T0).domain)
    (hy : T0 ⟨x, hx⟩ ∈ (T0).adjoint.domain) :
    (T1).adjoint
      ⟨T1 ⟨U x, (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
        C σ hSmooth L P A H d hd x).mp hx⟩,
        (complexFibreIntegratedLaplacianSecondDomain_lineMetricScale_iff
          C σ hSmooth L P A H d hd x hx).mp hy⟩ =
      U ((T0).adjoint ⟨T0 ⟨x, hx⟩, hy⟩) := by
  have hT := complexFibreIntegratedDbarOperator_lineMetricScale_apply
    C σ hSmooth L P A H d hd x hx
  have hp :
      (⟨T1 ⟨U x, (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
        C σ hSmooth L P A H d hd x).mp hx⟩,
        (complexFibreIntegratedLaplacianSecondDomain_lineMetricScale_iff
          C σ hSmooth L P A H d hd x hx).mp hy⟩ : (T1).adjoint.domain) =
      ⟨V (T0 ⟨x, hx⟩), (complexFibreIntegratedDbarAdjoint_domain_lineMetricScale_iff
        C σ hSmooth L P A H d hd (T0 ⟨x, hx⟩)).mp hy⟩ := Subtype.ext hT
  rw [hp]
  exact complexFibreIntegratedDbarAdjoint_lineMetricScale_apply
    C σ hSmooth L P A H d hd (T0 ⟨x, hx⟩) hy

end ArithCoh.Archimedean

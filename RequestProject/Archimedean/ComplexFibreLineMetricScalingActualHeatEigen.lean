module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingResolventBasis
public import RequestProject.Archimedean.HilbertBasisSpectralHeatEigen
public import RequestProject.Archimedean.ComplexFibreIntegratedSpectralHeat

/-! The actual target heat is defined using its independently chosen original
compact-resolvent basis. Self-adjoint spectral orthogonality proves its action
on the separately transported complete basis. The heat weight is unchanged
under constant line-metric scaling. No equality of basis index types or
independent heat comparison is supplied. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricActualHeatEigenPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "R1" => complexFibreIntegratedWeakResolvent C σ hSmooth L P A Hd
local notation "I0" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "I1" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A Hd
local notation "B1" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A Hd
local notation "BT" => complexFibreLineMetricScaleTransportedResolventHilbertBasis
  C σ hSmooth L P A H d hd
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "ev1" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A Hd

/-- The target original basis diagonalizes its actual resolvent over real eigenvalues. -/
theorem complexFibreLineMetricScaledResolvent_eigenvector_originalBasis (j : I1) :
    R1 (B1 j) = ((j.1.re : ℝ) : ℂ) • B1 j := by
  have hmem := complexFibreIntegratedResolventHilbertBasis_mem C σ hSmooth L P A Hd j
  have hjreal : ((j.1.re : ℝ) : ℂ) = j.1 :=
    complexFibreIntegratedResolventEigenvalue_real C σ hSmooth L P A Hd
      (Module.End.hasEigenvalue_of_hasEigenvector
        (complexFibreIntegratedResolventHilbertBasis_hasEigenvector C σ hSmooth L P A Hd j))
  rw [hjreal]
  exact Module.End.mem_eigenspace_iff.mp hmem

/-- The transported basis diagonalizes that same target resolvent. -/
theorem complexFibreLineMetricScaledResolvent_eigenvector_transportedBasis (i : I0) :
    R1 (BT i) = (((1 + ev0 i)⁻¹ : ℝ) : ℂ) • BT i := by
  have hmem := complexFibreLineMetricScaleTransportedBasis_mem_originalResolvent
    C σ hSmooth L P A H d hd i
  have hcomplex : ((1 + ((ev0 i : ℝ) : ℂ))⁻¹ : ℂ) =
      (((1 + ev0 i)⁻¹ : ℝ) : ℂ) := by
    norm_cast
  have heq : R1 (BT i) = ((1 + ((ev0 i : ℝ) : ℂ))⁻¹ : ℂ) • BT i :=
    Module.End.mem_eigenspace_iff.mp hmem
  rw [hcomplex] at heq
  exact heq

/-- The independently constructed target heat acts on every transported basis
vector with the original heat scalar, by the proved cross-basis theorem. -/
theorem complexFibreIntegratedHeatNNReal_lineMetricScale_transportBasis
    (i : I0) (t : ℝ≥0) :
    complexFibreIntegratedHeatNNReal C σ hSmooth L P A Hd t (BT i) =
      (Real.exp (-(t : ℝ) * ev0 i) : ℂ) • BT i := by
  let mu : ℝ := (1 + ev0 i)⁻¹
  have hcompat (j : I1) (hj : j.1.re = mu) : ev1 j = ev0 i := by
    change (j.1.re)⁻¹ - 1 = ev0 i
    rw [hj]
    dsimp [mu]
    rw [inv_inv]
    ring
  have hR : R1 (BT i) = (mu : ℂ) • BT i := by
    simpa only [mu] using
      complexFibreLineMetricScaledResolvent_eigenvector_transportedBasis
        C σ hSmooth L P A H d hd i
  change hilbertBasisDiagonalHeat B1 ev1
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
      C σ hSmooth L P A Hd) t (BT i) = _
  exact hilbertBasisDiagonalHeat_apply_realResolventEigenvector
    B1 R1 (complexFibreIntegratedWeakResolvent_isSelfAdjoint C σ hSmooth L P A Hd)
    (fun j : I1 => j.1.re)
    (complexFibreLineMetricScaledResolvent_eigenvector_originalBasis
      C σ hSmooth L P A H d hd)
    ev1 (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
      C σ hSmooth L P A Hd)
    mu (ev0 i) hcompat (BT i) hR t

end ArithCoh.Archimedean

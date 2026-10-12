module

public import RequestProject.Archimedean.HilbertBasisSpectralHeatEigen
public import RequestProject.Archimedean.ComplexFibreAreaScalingActualResolventSpectrum
public import RequestProject.Archimedean.ComplexFibreIntegratedSpectralHeat

/-!
# Actual scaled spectral heat on a different genuine resolvent eigenbasis

The existing geometric heat H_(cA)(t) is constructed using a Hilbert
basis selected from the ACTUAL cA compact resolvent. The separately
proved transported complete basis U_c B_A has the SAME ORIGINAL
cA compact resolvent eigenvectors, but completely different indices.

Self-adjointness supplies the necessary spectral orthogonality; no
bijection of the two index sets, fabricated scaled eigenvalue list or
assumed heat identification is used. This first leaf gives the
actual heat-operator action on each transported basis vector.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance genuineScaledHeatPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A1 H
local notation "R1" => complexFibreIntegratedWeakResolvent C σ hSmooth L P A1 H
local notation "I0" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "I1" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A1 H
local notation "B1" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A1 H
local notation "BT" => complexFibreAreaScaleTransportedResolventHilbertBasis
  C σ hSmooth L P A H c hc
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A H
local notation "ev1" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A1 H

/-- The ACTUAL cA resolvent diagonalizes on its pre-existing B_(cA),
with REAL spectral coefficient given by the complex eigenvalue's real part.
This is not the transported geometric basis. -/
theorem complexFibreScaledResolvent_eigenvector_originalBasis (j : I1) :
    R1 (B1 j) = ((j.1.re : ℝ) : ℂ) • B1 j := by
  have hmem := complexFibreIntegratedResolventHilbertBasis_mem
    C σ hSmooth L P A1 H j
  have hjreal : ((j.1.re : ℝ) : ℂ) = j.1 :=
    complexFibreIntegratedResolventEigenvalue_real C σ hSmooth L P A1 H
      (Module.End.hasEigenvalue_of_hasEigenvector
        (complexFibreIntegratedResolventHilbertBasis_hasEigenvector
          C σ hSmooth L P A1 H j))
  rw [hjreal]
  exact Module.End.mem_eigenspace_iff.mp hmem

/-- The transported geometric eigenvector has exactly the REAL resolvent
eigenvalue (1 + lambda_A(i)/c)^(-1) on the original cA operator. -/
theorem complexFibreScaledResolvent_eigenvector_transportedBasis (i : I0) :
    R1 (BT i) =
      (((1 + c⁻¹ * ev0 i)⁻¹ : ℝ) : ℂ) • BT i := by
  have hmem := complexFibreAreaScaleTransportedBasis_mem_originalScaledResolvent
    C σ hSmooth L P A H c hc i
  have hcomplex :
      ((1 + (c : ℂ)⁻¹ * ((ev0 i : ℝ) : ℂ))⁻¹ : ℂ) =
        (((1 + c⁻¹ * ev0 i)⁻¹ : ℝ) : ℂ) := by
    norm_cast
  have heq : R1 (BT i) =
      ((1 + (c : ℂ)⁻¹ * ((ev0 i : ℝ) : ℂ))⁻¹ : ℂ) • BT i :=
    Module.End.mem_eigenspace_iff.mp hmem
  rw [hcomplex] at heq
  exact heq

/-- The actual already-constructed scaled geometric heat, which uses its
own independently chosen resolvent basis B_(cA), acts on EVERY vector of
the transported complete basis U_c B_A with the true lambda_A(i)/c
heat weight. This is a real cross-basis spectral theorem. -/
theorem complexFibreIntegratedHeatNNReal_scaled_transportBasis
    (i : I0) (t : ℝ≥0) :
    complexFibreIntegratedHeatNNReal C σ hSmooth L P A1 H t (BT i) =
      (Real.exp (-(t : ℝ) * (c⁻¹ * ev0 i)) : ℂ) • BT i := by
  let μ : ℝ := (1 + c⁻¹ * ev0 i)⁻¹
  have hcompat (j : I1) (hj : j.1.re = μ) :
      ev1 j = c⁻¹ * ev0 i := by
    change (j.1.re)⁻¹ - 1 = c⁻¹ * ev0 i
    rw [hj]
    dsimp [μ]
    rw [inv_inv]
    ring
  have hR : R1 (BT i) = (μ : ℂ) • BT i := by
    simpa only [μ] using
      complexFibreScaledResolvent_eigenvector_transportedBasis
        C σ hSmooth L P A H c hc i
  change hilbertBasisDiagonalHeat B1 ev1
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
      C σ hSmooth L P A1 H) t (BT i) = _
  exact hilbertBasisDiagonalHeat_apply_realResolventEigenvector
    B1 R1
      (complexFibreIntegratedWeakResolvent_isSelfAdjoint C σ hSmooth L P A1 H)
      (fun j : I1 => j.1.re)
      (complexFibreScaledResolvent_eigenvector_originalBasis
        C σ hSmooth L P A H c hc)
      ev1 (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
        C σ hSmooth L P A1 H)
      μ (c⁻¹ * ev0 i) hcompat (BT i) hR t

end ArithCoh.Archimedean

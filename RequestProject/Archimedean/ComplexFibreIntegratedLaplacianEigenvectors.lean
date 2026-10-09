module

public import RequestProject.Archimedean.ComplexFibreIntegratedResolventSpectrum
public import RequestProject.Archimedean.ComplexFibreIntegratedWeakAdjoint

/-!
# Actual weak Laplacian eigenvectors from the compact resolvent

For every nonzero resolvent eigenvalue `μ`, the very same integrated vector
belongs to the domain of the genuine unbounded `dbar* dbar` and satisfies its
eigenvalue equation with eigenvalue `μ⁻¹ - 1`. Domain membership is obtained by
applying the already constructed resolvent to `μ⁻¹ • v`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedLaplacianEigenvectorPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "S" => complexFibreIntegratedWeakSolution C σ hSmooth L P A H
local notation "R" => complexFibreIntegratedWeakResolvent C σ hSmooth L P A H

/-- The literal eigenvalue equation, including both genuine unbounded domain conditions. -/
def ComplexFibreIntegratedWeakLaplacianEigenvector (ν : ℂ) (v : E) : Prop :=
  v ≠ 0 ∧ ∃ hv : v ∈ (T).domain, ∃ hd : T ⟨v, hv⟩ ∈ (T).adjoint.domain,
    (T).adjoint ⟨T ⟨v, hv⟩, hd⟩ = ν • v

/-- A resolvent eigenvector is in its actual range, with explicit forcing term. -/
theorem complexFibreIntegratedResolventEigenvector_forcing {μ : ℂ} {v : E}
    (hv : Module.End.HasEigenvector (R).toLinearMap μ v) :
    R (μ⁻¹ • v) = v := by
  have hμ := complexFibreIntegratedResolventEigenvalue_ne_zero C σ hSmooth L P A H
    (Module.End.hasEigenvalue_of_hasEigenvector hv)
  rw [map_smul, show R v = μ • v from Module.End.mem_eigenspace_iff.mp hv.1,
    inv_smul_smul₀ hμ]

/-- The same vector is a weak eigenvector of the actual unbounded Dolbeault Laplacian. -/
theorem complexFibreIntegratedResolventEigenvector_laplacian {μ : ℂ} {v : E}
    (hv : Module.End.HasEigenvector (R).toLinearMap μ v) :
    ComplexFibreIntegratedWeakLaplacianEigenvector C σ hSmooth L P A H (μ⁻¹ - 1) v := by
  let f : E := μ⁻¹ • v
  have hRf : R f = v :=
    complexFibreIntegratedResolventEigenvector_forcing C σ hSmooth L P A H hv
  have hdom : v ∈ (T).domain := hRf ▸
    complexFibreIntegratedWeakResolvent_mem_dbarDomain C σ hSmooth L P A H f
  have hder : T ⟨v, hdom⟩ = D (S f) := by
    calc
      _ = T ⟨R f,
          complexFibreIntegratedWeakResolvent_mem_dbarDomain C σ hSmooth L P A H f⟩ :=
        congrArg T (Subtype.ext hRf.symm)
      _ = _ := complexFibreIntegratedWeakResolvent_dbar C σ hSmooth L P A H f
  have hadj : T ⟨v, hdom⟩ ∈ (T).adjoint.domain := hder.symm ▸
    complexFibreIntegratedWeakSolution_derivative_mem_adjointDomain C σ hSmooth L P A H f
  refine ⟨hv.2, hdom, hadj, ?_⟩
  calc
    _ = (T).adjoint ⟨D (S f),
        complexFibreIntegratedWeakSolution_derivative_mem_adjointDomain C σ hSmooth L P A H f⟩ :=
      congrArg (T).adjoint (Subtype.ext hder)
    _ = f - R f := complexFibreIntegratedWeakSolution_adjoint_derivative C σ hSmooth L P A H f
    _ = (μ⁻¹ - 1) • v := by rw [hRf, sub_smul, one_smul]

/-- Real resolvent eigenvalues give the real weak-Laplacian eigenvalue `μ⁻¹ - 1`. -/
theorem complexFibreIntegratedResolventEigenvector_laplacian_real {μ : ℝ} {v : E}
    (hv : Module.End.HasEigenvector (R).toLinearMap (μ : ℂ) v) :
    ComplexFibreIntegratedWeakLaplacianEigenvector C σ hSmooth L P A H
      ((μ⁻¹ - 1 : ℝ) : ℂ) v := by
  simpa only [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one] using
    complexFibreIntegratedResolventEigenvector_laplacian C σ hSmooth L P A H hv

/-- The actual weak-Laplacian eigenvalue furnished by the resolvent is nonnegative. -/
theorem complexFibreIntegratedResolventEigenvalue_laplacian_nonneg {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (R).toLinearMap (μ : ℂ)) : 0 ≤ μ⁻¹ - 1 := by
  have hpos : 0 < μ := by
    simpa only [Complex.ofReal_re] using
      complexFibreIntegratedResolventEigenvalue_pos C σ hSmooth L P A H hμ
  have hle : μ ≤ 1 := by
    simpa only [Complex.ofReal_re] using
      complexFibreIntegratedResolventEigenvalue_le_one C σ hSmooth L P A H hμ
  exact sub_nonneg.mpr ((one_le_inv₀ hpos).mpr hle)

end ArithCoh.Archimedean

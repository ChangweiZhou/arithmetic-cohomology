module

public import RequestProject.Archimedean.M5ScalarLaplacian
public import RequestProject.Archimedean.M5GreenConstruction

/-!
# Scalar Laplacian assembly — basic definitions (split file 1/3)

Fast, non-heavy part of the assembly:
- `ScalarGreenRegularity`: the elliptic regularity hypothesis (continuous
  representatives of L² eigenvectors). The precise analytic core remaining
  from the EllipticPDE survey.
- `coreResolution`: the spectral resolution for the core's Green operator.
- `scalarEigfun`: continuous eigenfunction representatives + basic API.
- `lp_inner_eq_integral`: the L² inner product as an integral.

No `sorry`/`admit`/`axiom`: the open analysis is explicit `Prop`-valued
hypotheses, never proof gaps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance asmBasicPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local instance asmBasicPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

/-- Elliptic regularity for the scalar Green operator: every `L²` eigenvector
for a nonzero eigenvalue has a continuous representative.

This is the precise analytic core (hypothesis (b)). The EllipticPDE interior
regularity theory (`interior_smooth`) is the mathematical justification: on the
closed surface, weak `H¹` Laplace eigenfunctions are smooth in charts (all
interior, no boundary), hence continuous. The full formal port of that theory
is a separate project; here it is an explicit hypothesis.
-/
structure ScalarGreenRegularity (core : ScalarGreenOperatorCore C σ) : Prop where
  rep : ∀ (μ : ℝ) (hμ : μ ≠ 0) (v : Lp ℝ 2 core.vol),
    v ∈ Module.End.eigenspace core.G.toLinearMap μ →
    ∃ f : ComplexRationalPoint C σ → ℝ, Continuous f ∧ f =ᵐ[core.vol] ⇑v

/-- The spectral resolution for the core's Green operator. -/
noncomputable def coreResolution (core : ScalarGreenOperatorCore C σ) :
    SpectralResolution (Lp ℝ 2 core.vol) core.G :=
  spectralResolution core.G_compact core.G_symmetric core.G_positive core.spec_infinite

/-- The `n`-th eigenvector lies in the eigenspace for the `n`-th eigenvalue. -/
theorem eigvec_mem_eigenspace (core : ScalarGreenOperatorCore C σ) (n : ℕ) :
    (coreResolution C σ core).eigvec n ∈
      Module.End.eigenspace core.G.toLinearMap ((coreResolution C σ core).eigval n) :=
  Module.End.mem_eigenspace_iff.mpr ((coreResolution C σ core).eigenvector n)

/-- Continuous eigenfunction representatives (from regularity). -/
noncomputable def scalarEigfun (core : ScalarGreenOperatorCore C σ)
    (reg : ScalarGreenRegularity C σ core) (n : ℕ) :
    ComplexRationalPoint C σ → ℝ :=
  (reg.rep _ (ne_of_gt ((coreResolution C σ core).pos n))
    _ (eigvec_mem_eigenspace C σ core n)).choose

theorem scalarEigfun_cont (core : ScalarGreenOperatorCore C σ)
    (reg : ScalarGreenRegularity C σ core) (n : ℕ) :
    Continuous (scalarEigfun C σ core reg n) :=
  (reg.rep _ (ne_of_gt ((coreResolution C σ core).pos n))
    _ (eigvec_mem_eigenspace C σ core n)).choose_spec.1

theorem scalarEigfun_ae (core : ScalarGreenOperatorCore C σ)
    (reg : ScalarGreenRegularity C σ core) (n : ℕ) :
    scalarEigfun C σ core reg n =ᵐ[core.vol]
      ⇑((coreResolution C σ core).eigvec n) :=
  (reg.rep _ (ne_of_gt ((coreResolution C σ core).pos n))
    _ (eigvec_mem_eigenspace C σ core n)).choose_spec.2

/-- The continuous eigenfunctions are `L²`. -/
theorem scalarEigfun_memLp (core : ScalarGreenOperatorCore C σ)
    (reg : ScalarGreenRegularity C σ core) (n : ℕ) :
    MemLp (scalarEigfun C σ core reg n) 2 core.vol := by
  have hmem : MemLp ⇑((coreResolution C σ core).eigvec n) 2 core.vol :=
    Lp.memLp _
  exact MemLp.ae_eq (scalarEigfun_ae C σ core reg n).symm hmem

/-- The L² inner product is the integral of the pointwise product. -/
theorem lp_inner_eq_integral (core : ScalarGreenOperatorCore C σ)
    (f g : Lp ℝ 2 core.vol) :
    ⟪f, g⟫_ℝ = ∫ x, (f x : ℝ) * (g x : ℝ) ∂core.vol := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

end ArithCoh.Archimedean

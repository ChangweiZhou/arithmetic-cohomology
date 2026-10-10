module

public import RequestProject.Archimedean.ScalarLapAsm_Basic

/-!
# Scalar Laplacian assembly — zero-mean lemma (split file 2/3)

`scalarEigfun_zero_mean`: each continuous eigenfunction has zero mean
(orthogonal to constants). The constant-one function is taken as
`indicatorConstLp`, so its inner product with an eigenvector is the integral
(`L2.inner_indicatorConstLp_one`), and `G` kills it via `G_const_ker` +
`indicatorConstLp_univ`.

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

local instance asmZMPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local instance asmZMPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

/-- Each eigenfunction has zero mean (orthogonal to constants).

Constants are in the kernel of `G` (by `G_const_ker`). By symmetry of `G`,
eigenvectors for nonzero eigenvalues are orthogonal to the kernel:
`μₙ * ⟪vₙ, const⟫ = ⟪G vₙ, const⟫ = ⟪vₙ, G const⟫ = 0`, so `⟪vₙ, const⟫ = 0`
since `μₙ ≠ 0`. The integral of `vₙ` is this inner product
(`L2.inner_indicatorConstLp_one`).
-/
theorem scalarEigfun_zero_mean (core : ScalarGreenOperatorCore C σ)
    (reg : ScalarGreenRegularity C σ core) (n : ℕ) :
    ∫ x, scalarEigfun C σ core reg n x ∂core.vol = 0 := by
  haveI := core.volFinite
  have hμuniv : core.vol Set.univ ≠ ⊤ := measure_ne_top core.vol Set.univ
  -- The constant-one Lp element
  set c1 : Lp ℝ 2 core.vol :=
    indicatorConstLp 2 MeasurableSet.univ hμuniv (1 : ℝ) with hc1
  -- G kills constants
  have hGc1 : core.G.toLinearMap c1 = 0 := by
    rw [hc1, indicatorConstLp_univ]
    exact core.G_const_ker 1 (memLp_const 1)
  -- The L² eigenvector and its eigenvalue
  set vn := (coreResolution C σ core).eigvec n with hvn
  set μn := (coreResolution C σ core).eigval n with hμn
  have hμnpos : 0 < μn := (coreResolution C σ core).pos n
  have heig : core.G.toLinearMap vn = μn • vn :=
    (coreResolution C σ core).eigenvector n
  -- Orthogonality: μₙ * ⟪vn, c1⟫ = 0, hence ⟪vn, c1⟫ = 0
  have hortho : ⟪vn, c1⟫_ℝ = 0 := by
    have hsym := core.G_symmetric vn c1
    rw [heig, hGc1, real_inner_smul_left, inner_zero_right] at hsym
    rcases mul_eq_zero.mp hsym with h | h
    · exact absurd h (ne_of_gt hμnpos)
    · exact h
  -- The integral of vn is the inner product with c1
  have hInt : ⟪c1, vn⟫_ℝ = ∫ x, (vn x : ℝ) ∂core.vol := by
    rw [hc1, L2.inner_indicatorConstLp_one, setIntegral_univ]
  -- Transfer from the continuous representative and conclude
  calc ∫ x, scalarEigfun C σ core reg n x ∂core.vol
      = ∫ x, (vn x : ℝ) ∂core.vol :=
        integral_congr_ae (scalarEigfun_ae C σ core reg n)
    _ = ⟪c1, vn⟫_ℝ := hInt.symm
    _ = ⟪vn, c1⟫_ℝ := real_inner_comm _ _
    _ = 0 := hortho

end ArithCoh.Archimedean

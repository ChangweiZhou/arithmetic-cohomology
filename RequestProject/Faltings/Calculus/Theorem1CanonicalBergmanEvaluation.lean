import RequestProject.Archimedean.ComplexFibreOmegaH0PointEvaluation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Complex.Norm

/-!
# Faltings 1984, §§3 and Theorem 1: genuine canonical H0 evaluation norm

The shared arithmetic-curve/analytic branch ALREADY constructs the actual
evaluation map of the ORIGINAL dualizing sheaf omegaAdj at complex points:
  complexFibreOmegaH0Eval C sigma hSmooth P A H i z.
It also constructs a finite-dimensional inner-product space H0 with
its independent integrated Dolbeault L2 metric. Previous work had only
defined its local Bergman diagonal density as a sum of squared
evaluation coefficients and proved nonnegativity. It did not prove
the density independent of the chosen orthonormal basis.

This file derives the EXACT basis-independent evaluation identity:
  sum_j |ev_z(b_j)|² = ||ev_z||_{operator}²,
using the Fréchet-Riesz equivalence for the ACTUAL Hilbert H0 and
the pinned Mathlib Parseval identity for genuine orthonormal bases.

No metric on det RΓ is transported, no theta or insertion isometry
is an assumption, no hypothetical Green kernel or arbitrary
holomorphic section family is introduced.

The result is the pointwise canonical Bergman density producer:
basis independence and strict positivity follow from actual
nonzero evaluation. To instantiate Faltings's canonical area
mu=(i/2g) sum omega_j wedge conj(omega_j), still prove:
  * intrinsic omegaAdj-to-Kähler differential evaluation;
  * basepoint-freeness of omega at every original complex point;
  * local Jacobian covariance of the resulting positive density;
  * equality of its area mass to one with the canonical wedge norm;
  * identification with the area data in normalized original Green.
This is a SOURCE-level WIP and is not kernel-checked.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped BigOperators InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))

local notation "X" => C.toProjectiveFlatRelativeCurve
local notation "ω" => omegaAdj C

variable (P : ComplexFibreFiniteFramePartition X σ hSmooth ω)
  (A : ComplexFibreSmoothAreaDensity X σ hSmooth ω)
  (H : ComplexFibreSmoothLineCoefficientMetric X σ hSmooth ω)

local notation "H0" => ComplexFibreIntegratedH0 X σ hSmooth ω P A H

/-- A genuine bounded functional: continuity is DEDUCED from the
already-proved finite dimensionality of original holomorphic H0. -/
noncomputable def complexFibreOmegaH0EvalContinuous
    (i : ComplexFibreLineFrameChartIndex X σ ω) (z : ℂ) :
    H0 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    (complexFibreOmegaH0Eval C σ hSmooth P A H i z)

/-- The Riesz representing vector of ACTUAL original canonical-section
evaluation. It is constructed via the existing complex Hilbert dual
equivalence, not independently supplied. -/
noncomputable def complexFibreOmegaH0EvalRiesz
    (i : ComplexFibreLineFrameChartIndex X σ ω) (z : ℂ) : H0 :=
  (InnerProductSpace.toDual ℂ H0).symm
    (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z)

theorem complexFibreOmegaH0EvalRiesz_inner
    (i : ComplexFibreLineFrameChartIndex X σ ω) (z : ℂ)
    (v : H0) :
    ⟪complexFibreOmegaH0EvalRiesz C σ hSmooth P A H i z, v⟫_ℂ =
      complexFibreOmegaH0Eval C σ hSmooth P A H i z v := by
  exact InnerProductSpace.toDual_symm_apply

/-- An independent numerical description of the original geometric
evaluation operator's norm, with no chosen orthonormal frame. -/
theorem complexFibreOmegaH0Eval_parseval
    (g : ℕ) (b : OrthonormalBasis (Fin g) ℂ H0)
    (i : ComplexFibreLineFrameChartIndex X σ ω) (z : ℂ) :
    (∑ j : Fin g,
        Complex.normSq
          (complexFibreOmegaH0Eval C σ hSmooth P A H i z (b j))) =
      ‖complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z‖ ^ 2 := by
  let ℓ := complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z
  let u := complexFibreOmegaH0EvalRiesz C σ hSmooth P A H i z
  have hEval (v : H0) : ℓ v = ⟪u, v⟫_ℂ := by
    exact (complexFibreOmegaH0EvalRiesz_inner C σ hSmooth P A H i z v).symm
  have hNorm : ‖u‖ = ‖ℓ‖ := by
    exact (InnerProductSpace.toDual ℂ H0).symm.norm_map ℓ
  change (∑ j : Fin g, Complex.normSq (ℓ (b j))) = ‖ℓ‖ ^ 2
  calc
    (∑ j : Fin g, Complex.normSq (ℓ (b j))) =
        ∑ j : Fin g, ‖⟪u, b j⟫_ℂ‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Complex.normSq_eq_norm_sq, hEval (b j)]
    _ = ‖u‖ ^ 2 := b.sum_sq_norm_inner_left u
    _ = ‖ℓ‖ ^ 2 := by rw [hNorm]

/-- The true dualizing-sheaf Bergman diagonal is independent of the
choice of integrated-H0 orthonormal basis. This is the exact missing
basis-invariance premise for the canonical measure construction. -/
theorem complexFibreOmegaH0DiagonalDensity_basis_independent
    (g : ℕ) (b b' : OrthonormalBasis (Fin g) ℂ H0)
    (i : ComplexFibreLineFrameChartIndex X σ ω) (z : ℂ) :
    complexFibreOmegaH0DiagonalDensity C σ hSmooth P A H g b i z =
      complexFibreOmegaH0DiagonalDensity C σ hSmooth P A H g b' i z := by
  unfold complexFibreOmegaH0DiagonalDensity
  rw [complexFibreOmegaH0Eval_parseval C σ hSmooth P A H g b i z,
    complexFibreOmegaH0Eval_parseval C σ hSmooth P A H g b' i z]

/-- The density is the operator norm squared divided by g. Thus its
only possible vanishing is *failure of geometric point evaluation*,
not a spurious choice of orthonormal basis. -/
theorem complexFibreOmegaH0DiagonalDensity_eq_evalNorm
    (g : ℕ) (b : OrthonormalBasis (Fin g) ℂ H0)
    (i : ComplexFibreLineFrameChartIndex X σ ω) (z : ℂ) :
    complexFibreOmegaH0DiagonalDensity C σ hSmooth P A H g b i z =
      ‖complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z‖ ^ 2 /
        (g : ℝ) := by
  unfold complexFibreOmegaH0DiagonalDensity
  rw [complexFibreOmegaH0Eval_parseval C σ hSmooth P A H g b i z]

/-- Genuine nonzero evaluation and positive genus force positivity
of the original Bergman density. Geometric basepoint freeness is
the next producer, not an assumption that the density is positive. -/
theorem complexFibreOmegaH0DiagonalDensity_pos_of_eval_ne_zero
    (g : ℕ) (hg : 0 < g)
    (b : OrthonormalBasis (Fin g) ℂ H0)
    (i : ComplexFibreLineFrameChartIndex X σ ω) (z : ℂ)
    (hEval : complexFibreOmegaH0EvalContinuous
      C σ hSmooth P A H i z ≠ 0) :
    0 < complexFibreOmegaH0DiagonalDensity C σ hSmooth P A H g b i z := by
  rw [complexFibreOmegaH0DiagonalDensity_eq_evalNorm]
  have hNorm : 0 <
      ‖complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z‖ :=
    norm_pos_iff.mpr hEval
  have hG : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  exact div_pos (sq_pos_of_pos hNorm) hG

end ArithCoh.Archimedean

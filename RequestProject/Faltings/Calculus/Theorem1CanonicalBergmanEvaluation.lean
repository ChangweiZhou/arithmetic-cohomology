import RequestProject.Archimedean.ComplexFibreOmegaH0PointEvaluation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp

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
Focused compiler and recursive kernel-audit receipts record acceptance separately.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped BigOperators InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))


variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C))
  (H : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C))


include C σ hSmooth P A H

-- Pin the genuine integrated metric: the reducible H0 carrier erases P,A,H.
local instance bergmanH0AddCommGroup : AddCommGroup (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) :=
  complexFibreIntegratedH0AddCommGroup C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H
local instance bergmanH0Module : Module ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) :=
  complexFibreIntegratedH0Module C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H
local instance bergmanH0NormedAddCommGroup : NormedAddCommGroup (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) :=
  complexFibreIntegratedH0NormedAddCommGroup C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H
local instance bergmanH0InnerProductSpace : InnerProductSpace ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) :=
  complexFibreIntegratedH0InnerProductSpace C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H
local instance bergmanH0FiniteDimensional : FiniteDimensional ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) :=
  complexFibreLineDolbeaultH0_finiteDimensional C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H

local instance bergmanH0NormedSpace : NormedSpace ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) :=
  (complexFibreIntegratedH0InnerProductSpace C.toProjectiveFlatRelativeCurve σ hSmooth
    (omegaAdj C) P A H).toNormedSpace
local instance bergmanH0CompleteSpace : CompleteSpace (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) :=
  FiniteDimensional.complete ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)
local instance bergmanEvaluationNormedAddCommGroup : NormedAddCommGroup ((ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup


/-- A genuine bounded functional: continuity is DEDUCED from the
already-proved finite dimensionality of original holomorphic H0. -/
noncomputable def complexFibreOmegaH0EvalContinuous
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) (z : ℂ) :
    (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    (complexFibreOmegaH0Eval C σ hSmooth P A H i z)

/-- The Riesz representing vector of ACTUAL original canonical-section
evaluation. It is constructed via the existing complex Hilbert dual
equivalence, not independently supplied. -/
noncomputable def complexFibreOmegaH0EvalRiesz
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) (z : ℂ) : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) :=
  (InnerProductSpace.toDual ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)).symm
    ((complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ))

theorem complexFibreOmegaH0EvalRiesz_inner
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) (z : ℂ)
    (v : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)) :
    ⟪(complexFibreOmegaH0EvalRiesz C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)), v⟫_ℂ =
      complexFibreOmegaH0Eval C σ hSmooth P A H i z v := by
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
    (x := v) (y := (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ))

/-- An independent numerical description of the original geometric
evaluation operator's norm, with no chosen orthonormal frame. -/
theorem complexFibreOmegaH0Eval_parseval
    (g : ℕ) (b : OrthonormalBasis (Fin g) ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) (z : ℂ) :
    (∑ j : Fin g,
        Complex.normSq
          (complexFibreOmegaH0Eval C σ hSmooth P A H i z (b j))) =
      ‖(complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ)‖ ^ 2 := by
  let ℓ := (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ)
  let u := (complexFibreOmegaH0EvalRiesz C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
  have hEval (v : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)) : ℓ v = ⟪u, v⟫_ℂ := by
    exact (complexFibreOmegaH0EvalRiesz_inner C σ hSmooth P A H i z v).symm
  have hNorm : ‖u‖ = ‖ℓ‖ := by
    exact (InnerProductSpace.toDual ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)).symm.norm_map ℓ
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
    (g : ℕ) (b b' : OrthonormalBasis (Fin g) ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) (z : ℂ) :
    complexFibreOmegaH0DiagonalDensity C σ hSmooth P A H g b i z =
      complexFibreOmegaH0DiagonalDensity C σ hSmooth P A H g b' i z := by
  unfold complexFibreOmegaH0DiagonalDensity
  rw [complexFibreOmegaH0Eval_parseval C σ hSmooth P A H g b i z,
    complexFibreOmegaH0Eval_parseval C σ hSmooth P A H g b' i z]

/-- The density is the operator norm squared divided by g. Thus its
only possible vanishing is *failure of geometric point evaluation*,
not a spurious choice of orthonormal basis. -/
theorem complexFibreOmegaH0DiagonalDensity_eq_evalNorm
    (g : ℕ) (b : OrthonormalBasis (Fin g) ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) (z : ℂ) :
    complexFibreOmegaH0DiagonalDensity C σ hSmooth P A H g b i z =
      ‖(complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ)‖ ^ 2 /
        (g : ℝ) := by
  unfold complexFibreOmegaH0DiagonalDensity
  rw [complexFibreOmegaH0Eval_parseval C σ hSmooth P A H g b i z]

/-- Genuine nonzero evaluation and positive genus force positivity
of the original Bergman density. Geometric basepoint freeness is
the next producer, not an assumption that the density is positive. -/
theorem complexFibreOmegaH0DiagonalDensity_pos_of_eval_ne_zero
    (g : ℕ) (hg : 0 < g)
    (b : OrthonormalBasis (Fin g) ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) (z : ℂ)
    (hEval : (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ) ≠ 0) :
    0 < complexFibreOmegaH0DiagonalDensity C σ hSmooth P A H g b i z := by
  rw [complexFibreOmegaH0DiagonalDensity_eq_evalNorm]
  have hNorm : 0 <
      ‖(complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ)‖ :=
    (norm_pos_iff (a := (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ))).mpr hEval
  have hG : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  exact div_pos (sq_pos_of_pos hNorm) hG

/-!
## Minimal-norm point interpolation from the ORIGINAL cohomology metric

A point-evaluation exact sequence is not merely an abstract short exact
sequence: its quotient carries a norm determined by the original L2
geometry. For any nonzero Riesz vector u, the Cauchy-Schwarz equality
case constructs the least-norm preimage of an assigned point value.
Specializing u to the actual omega H0 evaluation above computes its
quotient norm from the genuine integrated H0 metric.

This is the first analytic evaluation input toward a Bergman/Green
insertion anomaly; it does NOT assume or prove a determinant
isometry, nor identify the quotient metric with Faltings's Green
residue metric. In general those norms are DIFFERENT without
the appropriate torsion/Faltings correction.
-/

section EvaluationInterpolation

omit C σ hSmooth P A H

variable {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- The explicit Riesz-minimal preimage of t under x |-> <u,x>. -/
noncomputable def rieszLeastNormLift (u : V) (t : ℂ) : V :=
  (t / ((‖u‖ : ℂ) ^ 2)) • u

theorem rieszLeastNormLift_evaluation
    (u : V) (hu : u ≠ 0) (t : ℂ) :
    ⟪u, rieszLeastNormLift u t⟫_ℂ = t := by
  have h : (‖u‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  unfold rieszLeastNormLift
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  exact div_mul_cancel₀ t (pow_ne_zero 2 h)

/-- The norm of the minimal lift is the reciprocal norm of evaluation.
This is a genuine Hilbert-space calculation, not a supplied quotient
norm or an assumed exact-sequence isometry. -/
theorem rieszLeastNormLift_norm
    (u : V) (hu : u ≠ 0) (t : ℂ) :
    ‖rieszLeastNormLift u t‖ = ‖t‖ / ‖u‖ := by
  have h : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hnorm : ‖((‖u‖ : ℂ) ^ 2)‖ = ‖u‖ ^ 2 := by
    rw [norm_pow, Complex.norm_of_nonneg (norm_nonneg u)]
  unfold rieszLeastNormLift
  calc
    ‖(t / ((‖u‖ : ℂ) ^ 2)) • u‖ =
        (‖t‖ / ‖((‖u‖ : ℂ) ^ 2)‖) * ‖u‖ := by
          rw [norm_smul, norm_div]
    _ = ‖t‖ / ‖u‖ := by
      rw [hnorm]
      field_simp [h]

/-- Among ALL vectors with prescribed point evaluation t, the explicit
lift has the least original L2 norm. Equality comes from the actual
Cauchy-Schwarz bound, not from a chosen determinant metric. -/
theorem rieszLeastNormLift_minimal
    (u : V) (hu : u ≠ 0) (t : ℂ)
    (v : V) (hv : ⟪u, v⟫_ℂ = t) :
    ‖rieszLeastNormLift u t‖ ≤ ‖v‖ := by
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hcs : ‖t‖ ≤ ‖u‖ * ‖v‖ := by
    simpa only [hv] using norm_inner_le_norm (𝕜 := ℂ) u v
  rw [rieszLeastNormLift_norm u hu t]
  exact (div_le_iff₀ hp).mpr (by simpa [mul_comm] using hcs)

end EvaluationInterpolation

/-- A point interpolation vector constructed from the original
Riesz representation of the actual canonical H0 evaluation. -/
noncomputable def complexFibreOmegaH0LeastNormLift
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) (z t : ℂ) : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) :=
  rieszLeastNormLift
    ((complexFibreOmegaH0EvalRiesz C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))) t

/-- Exact original cohomology evaluation and minimality. The sole
geometric input is NONZERO evaluation at the requested point; no
global basepoint-freeness or theta metric is assumed. -/
theorem complexFibreOmegaH0LeastNormLift_minimal
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) (z t : ℂ)
    (hEval : (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ) ≠ 0) :
    complexFibreOmegaH0Eval C σ hSmooth P A H i z
      ((complexFibreOmegaH0LeastNormLift C σ hSmooth P A H i z t : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))) = t
    ∧
    (∀ v : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H),
      complexFibreOmegaH0Eval C σ hSmooth P A H i z v = t →
      ‖(complexFibreOmegaH0LeastNormLift C σ hSmooth P A H i z t : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))‖ ≤ ‖v‖) := by
  let u := (complexFibreOmegaH0EvalRiesz C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
  let ℓ := (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ)
  have hNorm : ‖u‖ = ‖ℓ‖ :=
    (InnerProductSpace.toDual ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)).symm.norm_map ℓ
  have hu : u ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hNorm]
    exact (norm_pos_iff (a := (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ))).mpr hEval
  have hRiesz (v : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)) : ℓ v = ⟪u, v⟫_ℂ :=
    (complexFibreOmegaH0EvalRiesz_inner
      C σ hSmooth P A H i z v).symm
  constructor
  · change ℓ (rieszLeastNormLift u t) = t
    rw [hRiesz]
    exact rieszLeastNormLift_evaluation u hu t
  · intro v hv
    change ‖rieszLeastNormLift u t‖ ≤ ‖v‖
    exact rieszLeastNormLift_minimal u hu t v (by
      rw [← hRiesz]
      exact hv)

/-- The actual pointwise quotient norm is explicitly the reciprocal
of the evaluation operator norm. This is the rigorous Hilbert
source of the Bergman insertion factor, NOT a postulated metric. -/
theorem complexFibreOmegaH0LeastNormLift_norm
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) (z t : ℂ)
    (hEval : (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ) ≠ 0) :
    ‖(complexFibreOmegaH0LeastNormLift C σ hSmooth P A H i z t : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))‖ =
      ‖t‖ /
        ‖(complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ)‖ := by
  let u := (complexFibreOmegaH0EvalRiesz C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
  let ℓ := (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ)
  have hNorm : ‖u‖ = ‖ℓ‖ :=
    (InnerProductSpace.toDual ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)).symm.norm_map ℓ
  have hu : u ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hNorm]
    exact (norm_pos_iff (a := (complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ))).mpr hEval
  change ‖rieszLeastNormLift u t‖ = ‖t‖ / ‖ℓ‖
  rw [rieszLeastNormLift_norm u hu t, hNorm]

/-!
## Original two-point Bergman kernel

The canonical area and Abel-Jacobi curvature calculations require
not only a diagonal density but the TWO-POINT reproducing kernel.
Construct it using genuine omegaAdj section evaluation and show it
is the Riesz pairing independent of orthonormal frames. The
differential-geometric identification with the canonical (1,1)-form,
rather than arbitrary integrated A,H, remains open.
-/

/-- The genuine canonical-H0 two-point evaluation kernel, in the
existing chosen analytic sheaf frames and the true integrated H0
orthonormal basis. No postulated Green kernel appears here. -/
noncomputable def complexFibreOmegaH0BergmanKernel
    (g : ℕ) (b : OrthonormalBasis (Fin g) ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
    (i j : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
    (z w : ℂ) : ℂ :=
  ∑ k : Fin g,
    complexFibreOmegaH0Eval C σ hSmooth P A H i z (b k) *
      star (complexFibreOmegaH0Eval C σ hSmooth P A H j w (b k))

/-- The full two-point Bergman kernel is the intrinsic Riesz
inner product, hence independent of the orthonormal basis. -/
theorem complexFibreOmegaH0BergmanKernel_eq_riesz
    (g : ℕ) (b : OrthonormalBasis (Fin g) ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
    (i j : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
    (z w : ℂ) :
    complexFibreOmegaH0BergmanKernel C σ hSmooth P A H g b i j z w =
      ⟪(complexFibreOmegaH0EvalRiesz C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)),
        (complexFibreOmegaH0EvalRiesz C σ hSmooth P A H j w : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))⟫_ℂ := by
  let u := (complexFibreOmegaH0EvalRiesz C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
  let v := (complexFibreOmegaH0EvalRiesz C σ hSmooth P A H j w : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
  have hLeft (k : Fin g) :
      complexFibreOmegaH0Eval C σ hSmooth P A H i z (b k) =
        ⟪u, b k⟫_ℂ :=
    (complexFibreOmegaH0EvalRiesz_inner C σ hSmooth P A H i z (b k)).symm
  have hRight (k : Fin g) :
      star (complexFibreOmegaH0Eval C σ hSmooth P A H j w (b k)) =
        ⟪b k, v⟫_ℂ := by
    rw [← complexFibreOmegaH0EvalRiesz_inner
      C σ hSmooth P A H j w (b k)]
    exact inner_conj_symm (𝕜 := ℂ) (b k) v
  unfold complexFibreOmegaH0BergmanKernel
  calc
    (∑ k : Fin g,
      complexFibreOmegaH0Eval C σ hSmooth P A H i z (b k) *
        star (complexFibreOmegaH0Eval C σ hSmooth P A H j w (b k))) =
      ∑ k : Fin g, ⟪u, b k⟫_ℂ * ⟪b k, v⟫_ℂ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hLeft k, hRight k]
    _ = ⟪u, v⟫_ℂ := b.sum_inner_mul_inner u v

theorem complexFibreOmegaH0BergmanKernel_basis_independent
    (g : ℕ) (b b' : OrthonormalBasis (Fin g) ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
    (i j : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
    (z w : ℂ) :
    complexFibreOmegaH0BergmanKernel C σ hSmooth P A H g b i j z w =
      complexFibreOmegaH0BergmanKernel C σ hSmooth P A H g b' i j z w := by
  rw [complexFibreOmegaH0BergmanKernel_eq_riesz C σ hSmooth P A H,
    complexFibreOmegaH0BergmanKernel_eq_riesz C σ hSmooth P A H]

/-- Exact Hermitian symmetry at the level of the ACTUAL original
two-point omega section evaluation, for any chosen ON basis. -/
theorem complexFibreOmegaH0BergmanKernel_hermitian
    (g : ℕ) (b : OrthonormalBasis (Fin g) ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
    (i j : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
    (z w : ℂ) :
    complexFibreOmegaH0BergmanKernel C σ hSmooth P A H g b i j z w =
      star (complexFibreOmegaH0BergmanKernel C σ hSmooth P A H g b j i w z) := by
  rw [complexFibreOmegaH0BergmanKernel_eq_riesz C σ hSmooth P A H,
    complexFibreOmegaH0BergmanKernel_eq_riesz C σ hSmooth P A H]
  exact (inner_conj_symm _ _).symm

/-- In one actual local frame, the diagonal is precisely the
operator-norm square of section evaluation (not an arbitrary area). -/
theorem complexFibreOmegaH0BergmanKernel_diagonal
    (g : ℕ) (b : OrthonormalBasis (Fin g) ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H))
    (i : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
    (z : ℂ) :
    complexFibreOmegaH0BergmanKernel C σ hSmooth P A H g b i i z z =
      ((‖(complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ)‖ : ℂ) ^ 2) := by
  rw [complexFibreOmegaH0BergmanKernel_eq_riesz,
    inner_self_eq_norm_sq_to_K]
  congr 1
  exact congrArg (fun r : ℝ => (r : ℂ)) ((InnerProductSpace.toDual ℂ (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H)).symm.norm_map
    ((complexFibreOmegaH0EvalContinuous C σ hSmooth P A H i z : (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) P A H) →L[ℂ] ℂ)))

end ArithCoh.Archimedean

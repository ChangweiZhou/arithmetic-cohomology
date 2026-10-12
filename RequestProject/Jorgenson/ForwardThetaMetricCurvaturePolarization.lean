module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-!
# Intrinsic quadratic coefficient of the original theta metric

The theta metric contains the actual logarithmic Gaussian term
  -2*pi * (Im z)^T (Im Omega)^(-1) (Im z).
This source isolates its mixed polarization with arbitrary transverse
genus, without replacing the original potential by an assumed curvature.

The local real Hessian of this quadratic contribution fixes the curvature
factor. Identifying it with the Chern form of a canonical Quillen line,
including theta divisor frames, zero modes, and the Faltings normalization,
is a distinct geometric comparison that is NOT asserted here.

Lean compilation was forbidden for this round: unverified source-level draft.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardThetaCurvature

open scoped BigOperators

def thetaImagQuadratic (n : ℕ) (H : Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, H i j * y i * y j

def thetaMetricGaussianLog (n : ℕ) (H : Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  -2 * Real.pi * thetaImagQuadratic n H y

/-- The genuine quadratic mixed coefficient. No positive-definiteness or
metric-convention hypothesis is needed for this polynomial identity. -/
theorem thetaImagQuadratic_mixed_difference (n : ℕ)
    (H : Fin n → Fin n → ℝ)
    (y u v : Fin n → ℝ) :
    thetaImagQuadratic n H (y + u + v) -
        thetaImagQuadratic n H (y + u) -
        thetaImagQuadratic n H (y + v) +
        thetaImagQuadratic n H y =
      ∑ i : Fin n, ∑ j : Fin n,
        H i j * (u i * v j + v i * u j) := by
  unfold thetaImagQuadratic
  calc
    (∑ i : Fin n, ∑ j : Fin n,
          H i j * (y + u + v) i * (y + u + v) j) -
        (∑ i : Fin n, ∑ j : Fin n,
          H i j * (y + u) i * (y + u) j) -
        (∑ i : Fin n, ∑ j : Fin n,
          H i j * (y + v) i * (y + v) j) +
        (∑ i : Fin n, ∑ j : Fin n,
          H i j * y i * y j) =
      ∑ i : Fin n, ∑ j : Fin n,
        (H i j * (y + u + v) i * (y + u + v) j -
          H i j * (y + u) i * (y + u) j -
          H i j * (y + v) i * (y + v) j +
          H i j * y i * y j) := by
            simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Pi.add_apply]
      ring

/-- Mixed difference of the actual -2*pi Gaussian log-potential. This is
the real polarization underlying the theta-line Chern curvature; it is
not by itself a global Quillen curvature theorem. -/
theorem thetaMetricGaussianLog_mixed_difference (n : ℕ)
    (H : Fin n → Fin n → ℝ)
    (y u v : Fin n → ℝ) :
    thetaMetricGaussianLog n H (y + u + v) -
        thetaMetricGaussianLog n H (y + u) -
        thetaMetricGaussianLog n H (y + v) +
        thetaMetricGaussianLog n H y =
      -2 * Real.pi *
        (∑ i : Fin n, ∑ j : Fin n,
          H i j * (u i * v j + v i * u j)) := by
  unfold thetaMetricGaussianLog
  rw [← mul_add, ← mul_sub, ← mul_sub]
  rw [thetaImagQuadratic_mixed_difference]

end ArithCoh.Jorgenson.ForwardThetaCurvature

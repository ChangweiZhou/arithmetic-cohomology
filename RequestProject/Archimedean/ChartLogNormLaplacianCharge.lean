module

public import RequestProject.Archimedean.ChartLogNormWeakDerivative
public import RequestProject.Archimedean.ChartWirtingerLaplacian

/-!
# The actual logarithmic Laplacian charge and Faltings's flat normalization

The genuine locally integrable logarithm and its proved weak derivative give
an exact point charge for the Hessian-trace Euclidean Laplacian. For the positive
flat operator -Delta/(2 pi), the literal potential -log(norm z) has unit charge.
This is a compact-test identity on the original complex coordinate plane; it
does not assert a global Green kernel, a canonical area, or a regular part.
-/

@[expose] public noncomputable section

open Complex MeasureTheory
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

/-- The actual smooth test Hessian trace is four times its Wirtinger composition. -/
theorem chartTest_laplacian_eq_four_dpartial_dbar
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) (z : ℂ) :
    localEuclideanLaplacian φ z = 4 * localDpartial (localDbar φ) z := by
  have hφ : ContDiff ℝ 2 (φ : ℂ → ℂ) :=
    φ.contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  rw [localDpartial_localDbar_eq_quarter_laplacian (hφ.contDiffAt)]
  ring

/-- The literal logarithm times the actual test Laplacian is integrable. -/
theorem chartLogNorm_mul_laplacian_test_integrable
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    Integrable (fun z : ℂ => chartLogNorm z * localEuclideanLaplacian φ z) volume := by
  have hd : ContDiff ℝ 1 (localDbar φ) :=
    (chartDbar ⊤ φ).contDiff.of_le (by simp)
  have h := chartLogNorm_mul_localDpartial_integrable
    (localDbar_hasCompactSupport φ.hasCompactSupport) hd
  convert h.const_mul (4 : ℂ) using 1
  funext z
  rw [chartTest_laplacian_eq_four_dpartial_dbar]
  ring

/-- The exact two-dimensional point charge of the ordinary logarithmic norm. -/
theorem chartLogNorm_laplacian_test_integral
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (∫ z : ℂ, chartLogNorm z * localEuclideanLaplacian φ z) =
      (2 * (Real.pi : ℂ)) * φ 0 := by
  have heq : (fun z : ℂ => chartLogNorm z * localEuclideanLaplacian φ z) =
      (fun z : ℂ => 4 * (chartLogNorm z * localDpartial (localDbar φ) z)) := by
    funext z
    rw [chartTest_laplacian_eq_four_dpartial_dbar]
    ring
  rw [heq, integral_const_mul, chartLogNorm_dpartial_dbar_test_integral]
  ring

/-- Both signs and the reciprocal 2 pi factor are literal: the positive
flat scalar operator has fundamental potential minus the logarithmic norm. -/
theorem chartNegLogNorm_faltings_flat_unit_charge
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (∫ z : ℂ, (-chartLogNorm z) *
      (-(2 * (Real.pi : ℂ))⁻¹ * localEuclideanLaplacian φ z)) = φ 0 := by
  have heq : (fun z : ℂ => (-chartLogNorm z) *
      (-(2 * (Real.pi : ℂ))⁻¹ * localEuclideanLaplacian φ z)) =
      (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ *
        (chartLogNorm z * localEuclideanLaplacian φ z)) := by
    funext z
    ring
  rw [heq, integral_const_mul, chartLogNorm_laplacian_test_integral]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end ArithCoh.Archimedean

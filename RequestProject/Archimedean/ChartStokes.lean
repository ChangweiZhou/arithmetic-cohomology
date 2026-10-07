module

public import RequestProject.Archimedean.ChartForms
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Local compact-support integration by parts with the project sign

All functions are literal smooth chart test functions. Integrability is proved
from their actual compact support. The factor `2i` is the coefficient of the
actual wedge `dbarz ∧ dz` in the oriented real frame `(1,i)`.
This is a local theorem, not a global manifold Stokes theorem or a comparison
with S6's arithmetic residue trace.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory
open scoped Distributions ContDiff

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

theorem integrable_test_fderiv_mul (f g : 𝓓(Ω, ℂ)) (v : ℂ) :
    Integrable (fun z ↦ fderiv ℝ f z v * g z) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((contDiff_infty_iff_fderiv.mp f.contDiff).2.continuous.clm_apply
      continuous_const).mul g.contDiff.continuous
  · exact (f.hasCompactSupport.fderiv_apply ℝ v).mul_right

theorem integrable_test_mul_fderiv (f g : 𝓓(Ω, ℂ)) (v : ℂ) :
    Integrable (fun z ↦ f z * fderiv ℝ g z v) := by
  simpa only [mul_comm] using integrable_test_fderiv_mul g f v

theorem test_directional_integration_by_parts (f g : 𝓓(Ω, ℂ)) (v : ℂ) :
    (∫ z, f z * fderiv ℝ g z v) = -(∫ z, fderiv ℝ f z v * g z) := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_test_fderiv_mul f g v) (integrable_test_mul_fderiv f g v)
    ((f.contDiff.continuous.mul g.contDiff.continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right)
    (contDiff_infty_iff_fderiv.mp f.contDiff).1
    (contDiff_infty_iff_fderiv.mp g.contDiff).1

theorem integral_localDbar_mul (f g : 𝓓(Ω, ℂ)) :
    (∫ z, localDbar f z * g z) =
      (2 : ℂ)⁻¹ * (∫ z, fderiv ℝ f z 1 * g z) +
      ((2 : ℂ)⁻¹ * Complex.I) * (∫ z, fderiv ℝ f z Complex.I * g z) := by
  have hfun : (fun z ↦ localDbar f z * g z) =
      (fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 * g z) +
        ((2 : ℂ)⁻¹ * Complex.I) * (fderiv ℝ f z Complex.I * g z)) := by
    funext z
    simp only [localDbar, dbarCoefficient_apply]
    ring
  rw [hfun, integral_add
    ((integrable_test_fderiv_mul f g 1).const_mul _)
    ((integrable_test_fderiv_mul f g Complex.I).const_mul _)]
  simp only [integral_const_mul]

/-- The scalar local Stokes identity is proved from real integration by parts. -/
theorem test_localDbar_integration_by_parts (f g : 𝓓(Ω, ℂ)) :
    (∫ z, localDbar f z * g z) + (∫ z, f z * localDbar g z) = 0 := by
  have hswap : (∫ z, f z * localDbar g z) = ∫ z, localDbar g z * f z := by
    congr 1
    funext z
    ring
  rw [hswap, integral_localDbar_mul, integral_localDbar_mul]
  have h1 := test_directional_integration_by_parts f g 1
  have hi := test_directional_integration_by_parts f g Complex.I
  simp only [mul_comm (f _)] at h1 hi
  rw [h1, hi]
  ring

/-- Integration pairing of complementary coordinate forms with its derived orientation factor. -/
def chartIntegrationPair (a t : 𝓓(Ω, ℂ)) : ℂ :=
  2 * Complex.I * ∫ z, a z * t z

theorem chartIntegrationPair_eq_wedge (a t : 𝓓(Ω, ℂ)) :
    chartIntegrationPair a t =
      ∫ z, orientedCoefficient (wedgeOne (form01 (a z)) (form10 (t z))) := by
  simp only [complementary_wedge_coefficient, integral_const_mul, chartIntegrationPair]

/-- The literal local integration pairing has precisely the project's plus-sign Stokes law. -/
theorem chartIntegrationPair_stokes (f t : 𝓓(Ω, ℂ)) :
    chartIntegrationPair (chartDbar Ω f) t +
      chartIntegrationPair f (chartDbar Ω t) = 0 := by
  simp only [chartIntegrationPair, chartDbar_apply]
  rw [← mul_add, test_localDbar_integration_by_parts, mul_zero]

end ArithCoh.Archimedean
